# Raw54 double-radix counter: rigorous nonhalting

For the one-hole table `1RB1LE_1RC0RB_0RD0RF_1LD0LE_1LA1RD_---0RD`, every compatible completion is nonhalting. This was the final cylinder not closed by the finite periodic/block witnesses in Agent43's 184-literal roster.

At the E section (left list includes the scanned bit), use two arbitrary Boolean words w,v and terminal flag e:
- left encoding L(w) concatenates 0b for each digit b;
- right encoding R(v) concatenates b11 for each digit b;
- right frame is (11)^k 011 R(v) followed by a single terminal 1 iff e.
- the blank run enters k=0,w=v=[],e=true at step 9.

A leading true digit on the left is stripped in two moves and contributes an 11 prefix to the right. A zero digit or blank begins a rightward scan; each leading 11 pair is transferred to 00 on the left in two moves. The terminating 0 is replaced by a 1 digit and the scanned right word undergoes a carry. A true digit on the right adds one 011 frame to a temporary left stack in seven moves; a false digit terminates the carry in ten moves. A terminal true bit is handled by a seven-step move and an eight-step blank branch, and a terminal blank by the ten-step extension. Each temporary 011 frame is drained back to the right in seven moves. The resulting configuration again belongs to the section for some finite words and flag. This is a total positive-time section return on arbitrary words, not an empirical orbit extrapolation.

[Raw54Agent43DoubleRadix.lean](Raw54Agent43DoubleRadix.lean) was compiled locally using Lean 4.36.0-rc2, original source dependency objects from artifact 15266719930 (CI 46154682785). The theorems `BB6.Agent43Raw54.DoubleRadix.total` and `.never` have only propext and Quot.sound; `.cover` additionally uses Classical.choice. The expected Git blob is ab9ada31cde4c5fa6def8c0f958f379060f015bc.

This closes all 25 physical assignments to F0; no complete Raw54 parent or global Canonical38 upper-bound claim follows until the surrounding source coverage proof is assembled.
