// SPDX-FileCopyrightText: 2026 The fvlint Authors
// SPDX-License-Identifier: ISC
//
// Clock-domain crossing fixtures (cdc_unsync, cdc_gray).

// Clean: a flag crosses through a two-register synchronizer.
module cdc_sync_ok (input clk_a, input clk_b, input rst, input d, output reg q);
  reg flag_a, s1, s2;
  always @(posedge clk_a) if (rst) flag_a <= 1'b0; else flag_a <= d;
  always @(posedge clk_b) begin s1 <= flag_a; s2 <= s1; end
  always @(posedge clk_b) q <= s2;
endmodule

// Bug: a register of clock B reads clock A's register through logic, unsynchronized.
module cdc_unsync (input clk_a, input clk_b, input rst, input d, input e, output reg q);
  reg flag_a;
  always @(posedge clk_a) if (rst) flag_a <= 1'b0; else flag_a <= d;
  always @(posedge clk_b) q <= flag_a & e;
endmodule

// Clean: a Gray-coded counter crosses bit by bit through synchronizers.
module cdc_gray_ok (input clk_a, input clk_b, input rst, input inc, output reg [2:0] g_b);
  reg [2:0] bin_a, g_a, s1;
  always @(posedge clk_a)
    if (rst) begin
      bin_a <= 3'd0;
      g_a <= 3'd0;
    end else if (inc) begin
      bin_a <= bin_a + 3'd1;
      g_a <= (bin_a + 3'd1) ^ ((bin_a + 3'd1) >> 1);
    end
  always @(posedge clk_b) begin s1 <= g_a; g_b <= s1; end
endmodule

// Bug: a binary counter crosses bit by bit through synchronizers.
module cdc_gray_bug (input clk_a, input clk_b, input rst, input inc, output reg [2:0] c_b);
  reg [2:0] c_a, s1;
  always @(posedge clk_a) if (rst) c_a <= 3'd0; else if (inc) c_a <= c_a + 3'd1;
  always @(posedge clk_b) begin s1 <= c_a; c_b <= s1; end
endmodule

// One clock, gated: the gated clock is the same domain, nothing crosses.
module cdc_gated (input clk, input rst, input en, input d, output reg q);
  reg en_l, a;
  always @* if (!clk) en_l = en;
  wire gclk = clk & en_l;
  always @(posedge clk) if (rst) a <= 1'b0; else a <= d;
  always @(posedge gclk) q <= a;
endmodule
