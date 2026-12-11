// Ticket ledger: generation allocation, resend detection and reuse gating.
//
// A ticket is the durable handle for one accepted physical run.  A resend for
// a work order whose previous ticket still owns unconfirmed report records or
// an unreleased diagnosis promise is answered from that original ticket and
// must not restart the fixture.  The work-order number becomes usable for new
// physical hardware only when both promises of the previous ticket have ended.
//
// Ticket mode is engaged by the first receiver registration on either ticket
// session.  Until that happens the bench behaves exactly as before: reusing a
// work order after it is no longer busy is permitted, and no diagnosis bank is
// retained.
module ticket_ledger (
    input wire clk,
    input wire reset_n,

    input wire accept,
    input wire [31:0] accept_job,
    input wire busy,
    input wire [15:0] proposal,

    // Report store view (true occupancy, open records separately).
    input wire [7:0] report_mask,
    input wire [7:0] report_open_mask,
    input wire [8*32-1:0] report_jobs,
    input wire [8*16-1:0] report_generations,

    // Diagnosis bank view.
    input wire [1:0] diag_promised,
    input wire [31:0] diag_job_0,
    input wire [31:0] diag_job_1,
    input wire [15:0] diag_generation_0,
    input wire [15:0] diag_generation_1,

    // Start-side probe.
    input wire [31:0] probe_job,
    output wire ticket_mode,
    output wire known,
    output wire [15:0] known_generation,
    output wire [39:0] known_id,

    // Handle handed to the plant and to the host.
    output wire [15:0] run_generation,
    output reg [15:0] active_generation,
    output reg [31:0] active_job,
    output reg active_live,
    output wire [15:0] next_generation
);
    reg [15:0] counter;

    integer index;
    reg [15:0] scan_generation;
    reg scan_found;
    reg promise_open;

    assign next_generation = counter;
    assign ticket_mode = active_live;

    // Each accepted run takes the next unused generation.  counter is never
    // decremented, so a generation cannot be issued twice in one reset epoch,
    // and no generation is zero.
    assign run_generation = accept ? counter :
                            active_live ? active_generation :
                            counter;

    always @* begin
        scan_generation = 16'd0;
        scan_found = 1'b0;
        promise_open = 1'b0;
        // Report promise: an unconfirmed record of this work order.
        for (index = 0; index < 8; index = index + 1) begin
            if ((report_mask[index] || report_open_mask[index]) &&
                report_jobs[index*32 +: 32] == probe_job &&
                !repay_open_generation_cleared) begin
                promise_open = 1'b1;
            end
        end
        for (index = 0; index < 8; index = index + 1) begin
            if (report_open_mask[index] &&
                report_jobs[index*32 +: 32] == probe_job &&
                (!scan_found ||
                 report_generations[index*16 +: 16] > scan_generation)) begin
                scan_found = 1'b1;
                scan_generation = report_generations[index*16 +: 16];
            end
        end
        if (diag_promised[0] && diag_job_0 == probe_job) begin
            promise_open = 1'b1;
            if (!scan_found || diag_generation_0 > scan_generation) begin
                scan_found = 1'b1;
                scan_generation = diag_generation_0;
            end
        end
        if (diag_promised[1] && diag_job_1 == probe_job) begin
            promise_open = 1'b1;
            if (!scan_found || diag_generation_1 > scan_generation) begin
                scan_found = 1'b1;
                scan_generation = diag_generation_1;
            end
        end
        // A run still in progress is the same ticket even before its first
        // record exists.
        if (active_live && active_job == probe_job) begin
            promise_open = 1'b1;
            if (!scan_found || active_generation > scan_generation) begin
                scan_found = 1'b1;
                scan_generation = active_generation;
            end
        end
    end

    assign known = probe_job != 32'd0 && promise_open;
    assign known_generation = scan_found ? scan_generation : 16'd0;
    assign known_id = {known_generation, 24'd0};

    always @(posedge clk) begin
        if (!reset_n) begin
            counter <= 16'd1;
            active_generation <= 16'd0;
            active_job <= 32'd0;
            active_live <= 1'b0;
        end else begin
            if (accept) begin
                active_live <= 1'b1;
                active_job <= accept_job;
                active_generation <= counter;
                counter <= counter + 16'd1;
            end
            if (active_live && !busy)
                active_live <= 1'b0;
        end
    end
endmodule
