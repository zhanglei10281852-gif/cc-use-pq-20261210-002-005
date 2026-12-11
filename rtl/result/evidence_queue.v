`include "fixture_fields.vh"

// Report delivery separates three ideas:
//   * outbound notification : read_valid / pending (the legacy ready/valid
//                             stream consumed by the original host)
//   * claim (retrieval)     : claim_* returns a latched reply carrying a
//                             record identity, held until the receiver accepts
//   * durable confirmation  : confirm_* ends the promise for one record
//
// A record identity is {generation[15:0], sequence[23:0]}.  Sequence numbers
// never repeat in a reset epoch, and a ticket generation is never reused for a
// work order, so an identity of an earlier ticket can never select evidence
// written by a later physical run.
//
// Each slot has three flags: present (stored and owned), confirmed (durably
// acknowledged), consumed (taken by the legacy stream).  A slot is freed once
// it is confirmed or consumed and no externally valid offer still points at
// it.  A record presented on a stalled ready/valid edge stays present and
// presentable; it keeps counting against the eight entries.  A held claim reply
// also pins its slot, so that promise counts against capacity too.  Legacy
// consumption implies confirmation, so an unmodified host retires records
// exactly as before.
module evidence_queue (
    input wire clk,
    input wire reset_n,

    input wire [2:0] requested_entries,
    output wire can_reserve,
    input wire reserve,
    input wire write_valid,
    output wire write_ready,
    input wire [`REPORT_BITS-1:0] write_data,
    input wire [15:0] write_generation,
    input wire close_reservation,
    output wire read_valid,
    input wire read_ready,
    output wire [`REPORT_BITS-1:0] read_data,
    output wire [3:0] pending,

    // True occupancy exposed so admission and reuse decisions are based on
    // real unused capacity rather than shadow counters.
    output wire [7:0] occupied_mask,
    output wire [7:0] open_mask,
    output wire [8*32-1:0] index_job,
    output wire [8*16-1:0] index_generation,

    // Report receiver session.  A new attach replaces the session; it never
    // alters stored records or a reply that is already externally valid.
    input wire attach_valid,
    input wire [15:0] attach_session,
    output reg attach_ack,
    output reg [15:0] attached_session,
    output reg session_active,

    input wire claim_valid,
    input wire [31:0] claim_job,
    input wire [15:0] claim_generation,
    input wire [15:0] claim_session,
    output wire claim_ready,
    output reg claim_stale,
    output reg claim_reply_valid,
    input wire claim_reply_accept,
    output reg claim_reply_hit,
    output reg [39:0] claim_reply_id,
    output reg [`REPORT_BITS-1:0] claim_reply_data,

    input wire confirm_valid,
    input wire [39:0] confirm_id,
    input wire [15:0] confirm_session,
    output reg confirm_hit,
    output reg confirm_stale
);
    reg [`REPORT_BITS-1:0] storage [0:7];
    reg [15:0] generation [0:7];
    reg [31:0] sequence [0:7];
    reg [7:0] present;
    reg [7:0] confirmed;
    reg [7:0] consumed;
    reg [2:0] reserved;
    reg [31:0] next_sequence;

    integer slot;
    reg [2:0] free_slot;
    reg have_free;

    reg [2:0] head_slot;
    reg head_found;
    reg [2:0] choose_slot;
    reg choose_found;
    reg [31:0] choose_sequence;
    reg [39:0] found_id;
    reg [2:0] confirm_slot;
    reg confirm_found;
    reg [2:0] held_slot;

    wire [15:0] current_session;
    wire session_ok;
    wire claim_ready_int;
    wire claim_take;
    wire claim_held;
    wire confirm_session_ok;
    wire confirm_release;

    reg [7:0] pin_mask;
    reg [7:0] next_present;
    reg [7:0] next_confirmed;
    reg [7:0] next_consumed;

    wire push;
    wire pop;

    // ---- slot searches --------------------------------------------------
    // The lowest free slot is the only safe write target: confirmation and
    // consumption leave holes, so a circular pointer could otherwise overwrite
    // a record still promised to a receiver.
    always @* begin
        free_slot = 3'd0;
        have_free = 1'b0;
        for (slot = 7; slot >= 0; slot = slot - 1) begin
            if (!present[slot]) begin
                free_slot = slot[2:0];
                have_free = 1'b1;
            end
        end
    end

    // Oldest undelivered record on the legacy stream.
    always @* begin
        head_slot = 3'd0;
        head_found = 1'b0;
        for (slot = 0; slot < 8; slot = slot + 1) begin
            if (present[slot] && !consumed[slot] &&
                (!head_found || sequence[slot] < sequence[head_slot])) begin
                head_found = 1'b1;
                head_slot = slot[2:0];
            end
        end
    end

    // Oldest undelivered, unconfirmed record of the requested ticket.
    always @* begin
        choose_found = 1'b0;
        choose_sequence = 32'd0;
        choose_slot = 3'd0;
        found_id = 40'd0;
        for (slot = 0; slot < 8; slot = slot + 1) begin
            if (present[slot] && !confirmed[slot] && !consumed[slot] &&
                storage[slot][`REPORT_JOB] == claim_job &&
                (claim_generation == 16'd0 ||
                 generation[slot] == claim_generation) &&
                (!choose_found || sequence[slot] < choose_sequence)) begin
                choose_found = 1'b1;
                choose_sequence = sequence[slot];
                choose_slot = slot[2:0];
                found_id = {generation[slot], sequence[slot][23:0]};
            end
        end
    end

    // ---- confirmation lookup -------------------------------------------
    always @* begin
        confirm_found = 1'b0;
        confirm_slot = 3'd0;
        for (slot = 0; slot < 8; slot = slot + 1) begin
            if (present[slot] && !confirmed[slot] &&
                generation[slot] == confirm_id[39:24] &&
                sequence[slot][23:0] == confirm_id[23:0]) begin
                confirm_found = 1'b1;
                confirm_slot = slot[2:0];
            end
        end
    end

    // ---- legacy stream --------------------------------------------------
    assign read_valid = reset_n && head_found;
    assign read_data = head_found ? storage[head_slot] : {`REPORT_BITS{1'b0}};
    assign pending = {1'b0, present};

    assign occupied_mask = present;
    assign open_mask = present & ~confirmed;
    genvar gi;
    generate
        for (gi = 0; gi < 8; gi = gi + 1) begin : expose_index
            assign index_job[gi*32 +: 32] = storage[gi][`REPORT_JOB];
            assign index_generation[gi*16 +: 16] = generation[gi];
        end
    endgenerate

    // ---- reservation accounting ----------------------------------------
    assign write_ready = reset_n && reserved != 3'd0 && have_free;
    assign push = write_valid && write_ready;
    assign pop = read_valid && read_ready;

    assign can_reserve = reset_n && reserved == 3'd0 &&
                         requested_entries != 3'd0 &&
                         ({1'b0, present} + {2'b0, requested_entries}) <= 8'd8;

    // ---- sessions -------------------------------------------------------
    // An attach on this edge already defines the new session, so a delayed
    // command carrying the previous identifier is stale.
    assign current_session = attach_valid ? attach_session : attached_session;
    assign session_ok = !session_active || claim_session == current_session;
    assign claim_ready_int = reset_n && session_ok &&
                             (!claim_reply_valid || claim_reply_accept);
    assign claim_ready = claim_ready_int;
    assign claim_take = claim_valid && claim_ready_int;
    assign claim_held = claim_reply_valid && !claim_reply_accept;
    assign confirm_session_ok = !session_active ||
                                confirm_session == current_session;
    assign confirm_release = confirm_valid && reset_n && confirm_session_ok &&
                             confirm_found;

    // ---- next state -----------------------------------------------------
    always @* begin
        // Offers that must survive a stalled edge.
        pin_mask = 8'h00;
        if (read_valid && !read_ready)
            pin_mask[head_slot] = 1'b1;
        if (claim_held)
            pin_mask[held_slot] = 1'b1;

        next_present = present;
        next_confirmed = confirmed;
        next_consumed = consumed;

        if (confirm_release)
            next_confirmed[confirm_slot] = 1'b1;
        // Legacy consumption also confirms, preserving old-host semantics.
        if (pop) begin
            next_confirmed[head_slot] = 1'b1;
            next_consumed[head_slot] = 1'b1;
        end

        for (slot = 0; slot < 8; slot = slot + 1) begin
            if (present[slot] &&
                (next_confirmed[slot] || next_consumed[slot]) &&
                !pin_mask[slot]) begin
                next_present[slot] = 1'b0;
                next_confirmed[slot] = 1'b0;
                next_consumed[slot] = 1'b0;
            end
        end
    end

    always @(posedge clk) begin
        if (!reset_n) begin
            present <= 8'd0;
            confirmed <= 8'd0;
            consumed <= 8'd0;
            reserved <= 3'd0;
            next_sequence <= 32'd0;
            claim_reply_valid <= 1'b0;
            claim_reply_hit <= 1'b0;
            claim_reply_id <= 40'd0;
            claim_reply_data <= {`REPORT_BITS{1'b0}};
            held_slot <= 3'd0;
            claim_stale <= 1'b0;
            confirm_hit <= 1'b0;
            confirm_stale <= 1'b0;
            attach_ack <= 1'b0;
            attached_session <= 16'd0;
            session_active <= 1'b0;
        end else begin
            attach_ack <= attach_valid;
            if (attach_valid) begin
                attached_session <= attach_session;
                session_active <= 1'b1;
            end

            if (claim_reply_accept)
                claim_reply_valid <= 1'b0;

            claim_stale <= claim_valid && !session_ok;
            if (claim_take) begin
                claim_reply_valid <= 1'b1;
                claim_reply_hit <= choose_found;
                claim_reply_id <= choose_found ? found_id : 40'd0;
                claim_reply_data <= choose_found ? storage[choose_slot] :
                                    {`REPORT_BITS{1'b0}};
                held_slot <= choose_slot;
            end

            confirm_hit <= confirm_release;
            confirm_stale <= confirm_valid && !confirm_session_ok;

            present <= next_present;
            confirmed <= next_confirmed;
            consumed <= next_consumed;

            if (push) begin
                storage[free_slot] <= write_data;
                generation[free_slot] <= write_generation;
                sequence[free_slot] <= next_sequence;
                confirmed[free_slot] <= 1'b0;
                consumed[free_slot] <= 1'b0;
                next_sequence <= next_sequence + 32'd1;
                if (close_reservation)
                    reserved <= 3'd0;
                else
                    reserved <= reserved - 3'd1;
            end
            if (reserve && can_reserve)
                reserved <= requested_entries;
        end
    end
endmodule
