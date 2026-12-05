// SPDX-FileCopyrightText: 2026 The fvlint Authors
// SPDX-License-Identifier: ISC
//
// Handshake fixtures: a request stays put until it is accepted.

// Clean: a stream source that holds valid and data until ready.
module hs_ok (input clk, input rst, input in_valid, input [7:0] in_data, input out_ready,
              output reg out_valid, output reg [7:0] out_data);
  always @(posedge clk)
    if (rst) out_valid <= 1'b0;
    else if (!out_valid || out_ready) begin
      out_valid <= in_valid;
      out_data <= in_data;
    end
endmodule

// Bug: gives up on a request after it has waited too long.
module hs_drop (input clk, input rst, input in_valid, input [7:0] in_data, input out_ready,
                output reg out_valid, output reg [7:0] out_data);
  reg [1:0] wait_q;
  always @(posedge clk)
    if (rst) begin
      out_valid <= 1'b0;
      wait_q <= 2'd0;
    end else if (!out_valid || out_ready || wait_q == 2'd3) begin
      out_valid <= in_valid;
      out_data <= in_data;
      wait_q <= 2'd0;
    end else
      wait_q <= wait_q + 2'd1;
endmodule

// Bug: takes new data while the old request waits.
module hs_change (input clk, input rst, input in_valid, input [7:0] in_data, input out_ready,
                  output reg out_valid, output reg [7:0] out_data);
  always @(posedge clk)
    if (rst) out_valid <= 1'b0;
    else begin
      if (!out_valid || out_ready) out_valid <= in_valid;
      if (in_valid) out_data <= in_data;
    end
endmodule

// Clean, OBI-style names: a request with an address and a write enable.
module obi_ok (input clk, input rst_n, input go, input [31:0] addr, input we,
               output reg data_req_o, input data_gnt_i, output reg [31:0] data_addr_o, output reg data_we_o);
  always @(posedge clk or negedge rst_n)
    if (!rst_n) data_req_o <= 1'b0;
    else if (!data_req_o || data_gnt_i) begin
      data_req_o <= go;
      data_addr_o <= addr;
      data_we_o <= we;
    end
endmodule

// A combinational pass-through: no register behind valid, nothing to check.
module hs_comb (input in_valid, input [7:0] in_data, input out_ready, output out_valid, output [7:0] out_data,
                output in_ready);
  assign out_valid = in_valid;
  assign out_data = in_data;
  assign in_ready = out_ready;
endmodule

// Names that give nothing away (--handshake push,accept,word): it drops push.
module hs_named (input clk, input rst, input go, input [7:0] value, input accept,
                 output reg push, output reg [7:0] word);
  always @(posedge clk)
    if (rst) push <= 1'b0;
    else begin
      push <= go;
      if (go) word <= value;
    end
endmodule

// Ibex-like: the request comes from registers on a gated clock (the core),
// the address from one on the free-running clock (a RAM), and the
// *_shadow_o outputs are a lockstep copy of the bus, a cycle late.  The
// check runs on clk and leaves the shadow outputs out.  BUG: the address
// register reloads while the core's clock is gated off.
module obi_gated #(parameter BUG = 0) (
  input clk, input rst_n, input en, input go, input [7:0] addr,
  output reg data_req_o, input data_gnt_i, output reg [7:0] data_addr_o,
  output reg data_req_shadow_o, output reg [7:0] data_addr_shadow_o);
  reg en_l;
  always @* if (!clk) en_l = en;
  wire gclk = clk & en_l;
  always @(posedge gclk or negedge rst_n)
    if (!rst_n) data_req_o <= 1'b0;
    else if (!data_req_o || data_gnt_i) data_req_o <= go;
  always @(posedge clk)
    if (!data_req_o || data_gnt_i || (BUG && !en_l)) data_addr_o <= addr;
  always @(posedge clk) begin
    data_req_shadow_o <= data_req_o;
    data_addr_shadow_o <= data_addr_o;
  end
endmodule
