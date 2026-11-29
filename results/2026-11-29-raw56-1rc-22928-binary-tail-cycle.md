# Frozen Raw56 1RC leaf 22928: unbounded carry grammar and 22-tail cycle

**Complete local Lean kernel proof** of nonhalting for every completion of
`1RB0RF_1RC1LB_0RD1RA_1LD1LE_1RC0LE_---0RD`.
Only F0 is unspecified.

At a C-state epoch, the left zipper including the head is 111; the right is (111)^(n+1) followed by an arbitrary word of digit blocks and one of 22 fixed tails. D0(m) = 00000 (111)^(m+1), D1(m) = 01110 (111)^(m+1), for m >= 0. Entry is at transition 2935, n=13, D0(0) and tail 0.

Scan the leading triples into frame 1101 (101)^n 11, at cost 5(n+1). Consume a marked D1(m), pushing frame 1011 (011)^m 1111 after 1101, at cost 34+5m. Turn on D0(m) in 16 steps, emitting one extra triple and D1(m). Unwind a marked frame in 12+7m steps, emitting D0(m); extra triples merge into its arbitrary run parameter. Unwind the root in 20+7n steps.

Each of 22 fixed terminal tails returns to E with the arbitrary left frame untouched; exact costs 184, 16, 176, 16, 50, 54, 34, 24, 108, 16, 146, 20, 34, 24, 58, 16, 92, 58, 16, 114, 16, 50. Their destinations are cyclic, with five cases inserting a fresh D0(0). Structural induction on the word grammar proves the arbitrary-length carry and epoch return; positive duration gives unbounded live prefixes.

Source: im-results/agent1-raw56/le/Raw56LE22928.lean.gz.b64, decode using unpack_22928.py. Uncompressed SHA-256 a595cf1fee2a03087238a08a506e6afca62efb5bf33159c75a1de32a8f8bab70. Source commit 9c7be258fbb88c3f13c8fd1f01de82f6890d2409.

Lean 4.36.0-rc2, accepted dependency closure artifact 15297793101, run 46231209206, ZIP SHA-256 50e4def2cc0bcb763397837867972a683dec535a2cb6d3f83f4aeac5bd5218be. Theorems BB6.Agent11Raw56.LE22928.entry and tailReturn depend only on propext; wordReturn, epochStep and never depend on propext and Quot.sound. No sorryAx or native_decide. Hosted CI not yet rerun. Only 22925 remains among the four previously identified hard 1RC leaves; no global BB(6) upper bound claimed.
