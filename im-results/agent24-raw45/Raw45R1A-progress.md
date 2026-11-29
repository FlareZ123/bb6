# Raw45 B1=1RA/A1=0RC candidate closure, 2026-11-29

**Status:** mathematical/discovery checkpoint; the exact generated Cover is still awaiting a successful source/axiom gate. This is not a canonical decrement or a proven Cover.

Parent: `1RB0RC_1RC1RA_0RD---_1LD1RB_------_------`. This five-hole cylinder has `25^5 = 9,765,625` completions; it is a child of the six-hole B1=1RA parent, not the full seven-hole Raw45 root. A literal 24-branch first-hole traversal (100-step short scan, sparse ngram widths 1–6, 1500-step second scan, translated-cycle history 32) yielded 517 splits, 8833 translated cycles, 177 ngrams, 2856 last-hole leaves, and 26 open leaves. The maximum query found in this initial traversal was 134. The open leaves are 13 E/F-conjugate pairs. Eight representatives admit affine zipper sweeps (16 leaves), four admit a shared exponential binary-countdown induction (8 leaves), and the final pair reaches its sole remaining undefined instruction after 8966 steps. The last-hole certificate is still to be accepted by the source kernel; this is not a claim about any arbitrary completion's halting time without that certificate.

## Exponential return mechanism

For variants rd, alt, ra, rc in Raw45D2R1A0RCCounter.lean, the phase is state B, left word (11)^(3n+3) M, empty right word, with marker M=0 (rd/alt/ra), 00 (rc). Entry time 35 for rd/alt, 43 for ra/rc. Let m=3n+4. After 18 steps the left word is (11)^(m+1) M and the right word is 01 in state F. Drain transfers pairs of ones left-to-right in 2+2m+t steps, where t=2 for rd/alt or 6 for ra/rc.

The counter phase A(k,R) is state B with left (11)^(k+1) M and right tailCode(R), with tailCode([])=01 and tailCode(b::R)=b1 tailCode(R). Abstract digits are least significant first. Digit 0 advances k at cost 2. Digit 1 returns k to 0, rewriting the consumed prefix as k ones then a zero, at cost 6+2k+t. The ordinary framed binary-counter induction in Raw45CounterPump yields a full traversal from A(0,1^m) to A(m,[]). Its cost C(0)=0, C(k+1)=2C(k)+(8+t)+2k, hence C(m)=(10+t)(2^m-1)-2m. Two overflow steps restore phase n+1. Thus the exact epoch length is 12*2^(3n+4)+12 for rd/alt, 16*2^(3n+4)+12 for ra/rc. The first two return times agree with exact direct simulation: 35→239→1787 for rd/alt, 43→311→2371 for ra/rc.

The finite framed identities and unbounded sweep/counter induction are in [Raw45D2R1A0RCCounter.lean](Raw45D2R1A0RCCounter.lean); the final theorem is candidate `BB6.Agent24Raw45D2R1A0RCCounter.never`. No inference of nonhalting solely from finite simulation is used in the proposed proof.

## Reproduction

[generate_depth2_r1a.py](generate_depth2_r1a.py) records all eight affine representatives, all four counter representatives, exact conjugation and the late pair, then emits the entire parent tree via existing source checkers. Run the existing manual workflow agent24-raw45-depth3-full0.yml with target depth2-r1a0rc. Candidate bound 10000. The counter theorem also has a standalone shared-lean-source-closure.yml audit dispatched. Do not call this parent source accepted before success of the exact generated cover and strict axioms audit.
## Current source gate

The existing manual workflow `.github/workflows/agent24-raw45-depth3-full0.yml` is the only source gate used. The current rerun is **46311633594**, target `depth2-r1a0rc`, source revision `040bde1b259e1520bb3eeb392ea2b4c385482f2d`; it is queued. Earlier attempts exposed only the E/F rename bridge `Raw45LBSwapNever.swapNever`: the final repair (commit `d693173c94e6f94208412206317936c6dffa2d0d`) case-splits on `run m n blank` and normalizes both the `Option.map` hypothesis and `blank` with `simpa [he,blank]`. Do not promote this candidate until the full generated source closure, `Cover` theorem, and strict transitive axiom audit all pass.
