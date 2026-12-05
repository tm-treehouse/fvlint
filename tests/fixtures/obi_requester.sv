// SPDX-FileCopyrightText: 2026 The fvlint Authors
// SPDX-License-Identifier: ISC
//
// A requester on an OBI-style bus that counts its outstanding requests: an
// answer (rvalid) nobody asked for underflows the count.  With
// fvl_assume_obi (obi_requester_assume.sv) the bus doesn't do that.
module obi_requester (input clk, input rst_n, input go, input [31:0] addr,
                      output reg req_o, output reg [31:0] addr_o, input gnt_i, input rvalid_i,
                      output reg [1:0] pending);
  always @(posedge clk or negedge rst_n)
    if (!rst_n) begin
      req_o <= 1'b0;
      pending <= 2'd0;
    end else begin
      if (!req_o || gnt_i) begin
        req_o <= go && pending < 2'd2;          // a waiting request may still be granted: at most 2 + 1
        addr_o <= addr;
      end
      if (req_o && gnt_i && !rvalid_i) pending <= pending + 2'd1;
      else if (rvalid_i && !(req_o && gnt_i)) pending <= pending - 2'd1;
    end
endmodule
