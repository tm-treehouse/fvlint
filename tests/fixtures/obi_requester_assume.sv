// SPDX-FileCopyrightText: 2026 The fvlint Authors
// SPDX-License-Identifier: ISC
//
// obi_requester's bus behaves (fvl_assume_obi from fvlint's library).
module fvlint_assumptions (input clk, input rst_n, input req_o, input gnt_i, input rvalid_i);
  fvl_assume_obi #(.W(3), .RST_ACTIVE(0)) u_bus (clk, rst_n, req_o, gnt_i, rvalid_i);
endmodule
