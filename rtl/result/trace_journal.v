// Bounded diagnostic journal organised as two physical work-order banks.
//
//   * active   : the most recently published run (the legacy reader contract)
//   * working  : the run in progress, written into the other bank
//
// A bank stays promised while a ticketed work order has not released its
// diagnosis.  Publishing a newer run never overwrites a promised bank, so an
// earlier ticket keeps its own trace while a later ticket publishes.  When
// both banks are promised a new run waits for capacity; the later ticket may
// release first and its bank is then available for the next run even while the
// earlier promise remains.
//
// Three receive operations are independent:
//   * notification : the legacy read_valid stream and published outputs
//   * claim        : a latched, session-qualified reply held until accepted
//   * release      : retires the diagnosis promise
// A latched reply keeps its own copy of the entry, so reconnecting, confirming
// a report or releasing a bank never alters a reply already externally valid.
// A release that arrives while a reply for that bank is still stalled is
// deferred: the promise keeps counting as diagnosis capacity until the
// receiver collects the reply, then the bank is freed.
module trace_journal (
    input wire clk,
    input wire reset_n,
    input wire new_run,
    input wire [31:0] job,
    input wire [15:0] generation,
    input wire run_promised,
    input wire [1:0] step_index,
    input wire step_clear,
    input wire gate_open,
    input wire scaled_valid,
    input wire [15:0] scaled_sequence,
    input wire [15:0] scaled_a,
    input wire [15:0] scaled_b,
    input wire [1:0] scaled_fault,
    input wire observe_pair,
    input wire commit_step,
    input wire [15:0] discarded_a,
    input wire [15:0] discarded_b,
    input wire [7:0] peak_skew,
    input wire commit_summary,
    input wire [3:0] status,
    input wire [15:0] elapsed,

    output wire trace_available,
    output wire [31:0] trace_job,
    output wire [15:0] trace_generation,
    output wire [4:0] trace_count,
    output wire [15:0] trace_dropped,

    // Bank view for ticket admission and replay detection.
    output wire [1:0] bank_valid,
    output wire [1:0] bank_promised,
    output wire [31:0] bank_job_0,
    output wire [31:0] bank_job_1,
    output wire [15:0] bank_generation_0,
    output wire [15:0] bank_generation_1,
    output wire diag_room,

    // Diagnosis receiver session.
    input wire attach_valid,
    input wire [15:0] attach_session,
    output reg attach_ack,
    output reg [15:0] attached_session,
    output reg session_active,

    // Legacy notification/consumption path (no generation qualification).
    input wire read_valid,
    output wire read_ready,
    input wire [31:0] read_job,
    input wire [3:0] read_index,
    input wire [15:0] read_session,
    output reg reply_valid,
    input wire reply_ready,
    output reg [1:0] reply_status,
    output reg [79:0] reply_data,

    // Ticket claim: latched reply with record identity {generation, index}.
    input wire claim_valid,
    output wire claim_ready,
    input wire [31:0] claim_job,
    input wire [15:0] claim_generation,
    input wire [3:0] claim_index,
    input wire [15:0] claim_session,
    output reg claim_stale,
    output reg claim_reply_valid,
    input wire claim_reply_accept,
    output reg claim_reply_hit,
    output reg [1:0] claim_reply_status,
    output reg [79:0] claim_reply_data,
    output reg [39:0] claim_reply_id,

    // Diagnosis promise release, independent of report confirmation.
    input wire release_valid,
    input wire [15:0] release_generation,
    input wire [15:0] release_session,
    output reg release_hit,
    output reg release_stale
);
    localparam [2:0] STEP_START = 3'd0;
    localparam [2:0] GATE_OPEN = 3'd1;
    localparam [2:0] CANDIDATE = 3'd2;
    localparam [2:0] STEP_RESULT = 3'd3;
    localparam [2:0] FINAL_RESULT = 3'd4;

    localparam [1:0] TRACE_OK = 2'd0;
    localparam [1:0] TRACE_JOB = 2'd1;
    localparam [1:0] TRACE_INDEX = 2'd2;

    reg [79:0] entries [0:31];
    reg [1:0] bank_valid_r;
    reg [1:0] bank_promised_r;
    reg [1:0] release_pending;
    reg [31:0] bank_job_r [0:1];
    reg [15:0] bank_generation_r [0:1];
    reg [4:0] bank_count_r [0:1];
    reg [15:0] bank_dropped_r [0:1];
    reg [3:0] bank_tail_r [0:1];

    reg [1:0] active_bank;
    reg [1:0] working_bank;
    reg working_promised;
    reg [4:0] working_count;
    reg [3:0] working_tail;
    reg [15:0] working_dropped;
    reg previous_gate;

    reg legacy_valid;
    reg [31:0] legacy_job;
    reg [15:0] legacy_generation;
    reg [4:0] legacy_count;
    reg [15:0] legacy_dropped;

    reg note;
    reg [2:0] event_type;
    reg [3:0] event_status;
    reg [15:0] event_sequence;
    reg [15:0] event_a;
    reg [15:0] event_b;
    reg [15:0] event_elapsed;
    wire [3:0] write_slot;
    wire [3:0] next_tail;
    wire [4:0] next_count;
    wire [15:0] next_dropped;
    wire [5:0] write_address;

    reg [1:0] picked_bank;
    reg picked_found;
    integer bank;

    wire [4:0] read_offset;
    wire [3:0] read_slot;
    wire [4:0] claim_offset;
    wire [3:0] claim_slot;

    wire [15:0] current_session;
    wire read_session_ok;
    wire reply_accept;
    wire claim_session_ok;
    wire claim_free;
    wire claim_bank_match;
    wire [1:0] claim_select;
    wire claim_take;

    wire release_fire;
    wire release_session_ok;
    wire [1:0] release_select;
    wire release_match;
    wire release_held;

    reg [1:0] reply_bank;
    reg [1:0] claim_bank_r;

    assign write_slot = working_count == 5'd0 ? 4'd0 : working_tail;
    assign next_tail = write_slot == 4'd15 ? 4'd1 : write_slot + 4'd1;
    assign next_count = working_count == 5'd16 ? 5'd16 : working_count + 5'd1;
    assign next_dropped = (working_count == 5'd16 && working_dropped != 16'hffff) ?
                          working_dropped + 16'd1 : working_dropped;
    assign write_address = {working_bank, write_slot};

    assign trace_available = legacy_valid;
    assign trace_job = legacy_job;
    assign trace_generation = legacy_generation;
    assign trace_count = legacy_count;
    assign trace_dropped = legacy_dropped;

    assign bank_valid = bank_valid_r;
    assign bank_promised = bank_promised_r;
    assign bank_job_0 = bank_job_r[0];
    assign bank_job_1 = bank_job_r[1];
    assign bank_generation_0 = bank_generation_r[0];
    assign bank_generation_1 = bank_generation_r[1];

    // ---- working bank selection ----------------------------------------
    // Prefer a released bank that is not the legacy-visible one, so an old
    // host keeps its previous trace while the next run executes.  If the only
    // released bank is the visible one it may still be reused: a released
    // promise has no remaining data claim, and the legacy reader only sees the
    // most-recently published run by contract.
    always @* begin
        picked_bank = 2'd0;
        picked_found = 1'b0;
        for (bank = 1; bank >= 0; bank = bank - 1) begin
            if (!bank_promised_r[bank] && !release_pending[bank] &&
                bank[1:0] != active_bank) begin
                picked_bank = bank[1:0];
                picked_found = 1'b1;
            end
        end
        if (!picked_found) begin
            for (bank = 1; bank >= 0; bank = bank - 1) begin
                if (!bank_promised_r[bank] && !release_pending[bank]) begin
                    picked_bank = bank[1:0];
                    picked_found = 1'b1;
                end
            end
        end
    end

    assign diag_room = reset_n && picked_found;

    // ---- legacy read ----------------------------------------------------
    assign read_offset = {1'b0, bank_tail_r[active_bank]} +
                         {1'b0, read_index} - 5'd1;
    assign read_slot = read_index == 4'd0 ? 4'd0 :
                       read_offset > 5'd15 ? read_offset[3:0] + 4'd1 :
                                             read_offset[3:0];

    // ---- claim read -----------------------------------------------------
    assign claim_bank_match = claim_generation != 16'd0 &&
        ((bank_valid_r[0] && bank_generation_r[0] == claim_generation &&
          bank_job_r[0] == claim_job) ||
         (bank_valid_r[1] && bank_generation_r[1] == claim_generation &&
          bank_job_r[1] == claim_job));
    assign claim_select = bank_valid_r[1] &&
                          bank_generation_r[1] == claim_generation &&
                          bank_job_r[1] == claim_job ? 2'd1 : 2'd0;
    assign claim_offset = {1'b0, bank_tail_r[claim_select]} +
                          {1'b0, claim_index} - 5'd1;
    assign claim_slot = claim_index == 4'd0 ? 4'd0 :
                        claim_offset > 5'd15 ? claim_offset[3:0] + 4'd1 :
                                               claim_offset[3:0];
    assign claim_take = claim_valid && claim_ready_pre && claim_bank_match;

    // ---- sessions -------------------------------------------------------
    // An attach on this edge already defines the new session, so a delayed
    // command carrying the previous identifier is stale.
    assign current_session = attach_valid ? attach_session : attached_session;
    assign read_session_ok = !session_active || read_session == current_session;
    assign reply_accept = !reply_valid || reply_ready;
    assign read_ready = reset_n && read_session_ok && reply_accept;
    assign claim_session_ok = !session_active ||
                              claim_session == current_session;
    assign claim_free = !claim_reply_valid || claim_reply_accept;
    assign claim_ready_pre = reset_n && claim_session_ok && claim_free;
    assign claim_ready = claim_ready_pre;

    assign release_fire = release_valid && reset_n;
    assign release_session_ok = !session_active ||
                                release_session == current_session;
    assign release_select = (bank_valid_r[1] &&
                             bank_generation_r[1] == release_generation) ? 2'd1 : 2'd0;
    assign release_match = release_fire && release_session_ok &&
        ((bank_valid_r[0] && bank_generation_r[0] == release_generation) ||
         (bank_valid_r[1] && bank_generation_r[1] == release_generation));
    // A reply for that bank is still stalled on the wire, so the promise is
    // kept until it leaves.
    assign release_held = release_match &&
        ((reply_valid && !reply_ready && reply_bank == release_select) ||
         (claim_reply_valid && !claim_reply_accept &&
          claim_bank_r == release_select));

    // ---- event capture -------------------------------------------------
    always @* begin
        note = 1'b1;
        event_type = STEP_START;
        event_status = 4'd0;
        event_sequence = 16'd0;
        event_a = 16'd0;
        event_b = 16'd0;
        event_elapsed = elapsed;
        if (commit_summary) begin
            event_type = FINAL_RESULT;
            event_status = status;
            event_elapsed = 16'd0;
        end else if (commit_step) begin
            event_type = STEP_RESULT;
            event_status = status;
            event_sequence = {8'd0, peak_skew};
            event_a = discarded_a;
            event_b = discarded_b;
        end else if (scaled_valid && gate_open) begin
            event_type = CANDIDATE;
            event_status = {1'b0, observe_pair, scaled_fault};
            event_sequence = scaled_sequence;
            event_a = scaled_a;
            event_b = scaled_b;
        end else if (gate_open && !previous_gate) begin
            event_type = GATE_OPEN;
        end else if (step_clear) begin
            event_elapsed = 16'd0;
        end else begin
            note = 1'b0;
        end
    end

    always @(posedge clk) begin
        if (!reset_n) begin
            working_count <= 5'd0;
            working_tail <= 4'd1;
            working_dropped <= 16'd0;
            working_bank <= 2'd1;
            working_promised <= 1'b0;
            previous_gate <= 1'b0;
            active_bank <= 2'd0;
            bank_valid_r <= 2'b00;
            bank_promised_r <= 2'b00;
            release_pending <= 2'b00;
            bank_job_r[0] <= 32'd0;
            bank_job_r[1] <= 32'd0;
            bank_generation_r[0] <= 16'd0;
            bank_generation_r[1] <= 16'd0;
            bank_count_r[0] <= 5'd0;
            bank_count_r[1] <= 5'd0;
            bank_dropped_r[0] <= 16'd0;
            bank_dropped_r[1] <= 16'd0;
            bank_tail_r[0] <= 4'd1;
            bank_tail_r[1] <= 4'd1;
            legacy_valid <= 1'b0;
            legacy_job <= 32'd0;
            legacy_generation <= 16'd0;
            legacy_count <= 5'd0;
            legacy_dropped <= 16'd0;
        end else begin
            previous_gate <= gate_open;

            if (new_run) begin
                working_count <= 5'd0;
                working_tail <= 4'd1;
                working_dropped <= 16'd0;
                working_bank <= picked_bank;
                working_promised <= run_promised;
            end else if (note) begin
                entries[write_address] <=
                    {7'd0, event_type, step_index, event_status, event_elapsed,
                     event_sequence, event_a, event_b};
                working_count <= next_count;
                working_tail <= next_tail;
                working_dropped <= next_dropped;
            end

            if (commit_summary && note) begin
                bank_valid_r[working_bank] <= 1'b1;
                bank_promised_r[working_bank] <= working_promised;
                bank_job_r[working_bank] <= job;
                bank_generation_r[working_bank] <= generation;
                bank_count_r[working_bank] <= next_count;
                bank_dropped_r[working_bank] <= next_dropped;
                bank_tail_r[working_bank] <= next_dropped == 16'd0 ? 4'd1 : next_tail;
                active_bank <= working_bank;
                legacy_valid <= 1'b1;
                legacy_job <= job;
                legacy_generation <= generation;
                legacy_count <= next_count;
                legacy_dropped <= next_dropped;
            end

            // Release: retire the promise now, or defer while a stalled reply
            // still carries it.
            if (release_match) begin
                if (release_held)
                    release_pending[release_select] <= 1'b1;
                else begin
                    bank_promised_r[release_select] <= 1'b0;
                    release_pending[release_select] <= 1'b0;
                end
            end else begin
                for (bank = 0; bank < 2; bank = bank + 1) begin
                    if (release_pending[bank] &&
                        !(reply_valid && !reply_ready && reply_bank == bank[1:0]) &&
                        !(claim_reply_valid && !claim_reply_accept &&
                          claim_bank_r == bank[1:0]))
                        release_pending[bank] <= 1'b0;
                end
            end
            if (release_pending[0] && !release_held &&
                !(reply_valid && !reply_ready && reply_bank == 2'd0) &&
                !(claim_reply_valid && !claim_reply_accept && claim_bank_r == 2'd0))
                bank_promised_r[0] <= 1'b0;
            if (release_pending[1] && !release_held &&
                !(reply_valid && !reply_ready && reply_bank == 2'd1) &&
                !(claim_reply_valid && !claim_reply_accept && claim_bank_r == 2'd1))
                bank_promised_r[1] <= 1'b0;
        end
    end

    // ---- reply latches --------------------------------------------------
    always @(posedge clk) begin
        if (!reset_n) begin
            reply_valid <= 1'b0;
            reply_status <= TRACE_OK;
            reply_data <= 80'd0;
            reply_bank <= 2'd0;
            claim_reply_valid <= 1'b0;
            claim_reply_hit <= 1'b0;
            claim_reply_status <= TRACE_OK;
            claim_reply_data <= 80'd0;
            claim_reply_id <= 40'd0;
            claim_bank_r <= 2'd0;
            claim_stale <= 1'b0;
            attach_ack <= 1'b0;
            attached_session <= 16'd0;
            session_active <= 1'b0;
            release_hit <= 1'b0;
            release_stale <= 1'b0;
        end else begin
            attach_ack <= attach_valid;
            if (attach_valid) begin
                attached_session <= attach_session;
                session_active <= 1'b1;
            end

            release_hit <= release_match;
            release_stale <= release_fire && !release_session_ok;

            // The legacy reply is latched and held; a reconnect, a release or
            // a report confirmation never alters its contents.
            if (reply_accept) begin
                reply_valid <= read_valid && read_session_ok;
                if (read_valid && read_session_ok) begin
                    reply_bank <= active_bank;
                    if (!legacy_valid || read_job != legacy_job)
                        reply_status <= TRACE_JOB;
                    else if ({1'b0, read_index} >= legacy_count)
                        reply_status <= TRACE_INDEX;
                    else begin
                        reply_status <= TRACE_OK;
                        reply_data <= entries[{active_bank, read_slot}];
                    end
                end
            end

            if (claim_reply_accept)
                claim_reply_valid <= 1'b0;

            claim_stale <= claim_valid && !claim_session_ok;
            if (claim_valid && claim_ready_pre) begin
                claim_reply_valid <= 1'b1;
                claim_reply_hit <= claim_bank_match;
                claim_bank_r <= claim_select;
                claim_reply_id <= claim_bank_match ?
                    {claim_generation, 20'd0, claim_index} : 40'd0;
                if (!claim_bank_match) begin
                    claim_reply_status <= TRACE_JOB;
                    claim_reply_data <= 80'd0;
                end else if ({1'b0, claim_index} >= bank_count_r[claim_select]) begin
                    claim_reply_status <= TRACE_INDEX;
                    claim_reply_data <= 80'd0;
                end else begin
                    claim_reply_status <= TRACE_OK;
                    claim_reply_data <= entries[{claim_select, claim_slot}];
                end
            end
        end
    end
endmodule
