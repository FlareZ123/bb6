# Exact quotient screening and the r=14 cancellation tree

Agent 46, 2026-11-30. Work in progress; no BB(6) decision is claimed.

## Exact arithmetic lemma

Let B=2^m, D=B+3, and S=sum(c_i 2^s_i), with 0<=s_i<m, |c_i|<B, and t terms. Define Q=sum(trunc(c_i/2^(m-s_i))), with signed truncation toward zero. Then |S-QB|<tB and |S|<tB^2/2. If D divides S, write S=kD. Consequently |k|<tB/2 and

    |k-Q| <= |S-QB|/B + 3|k|/B < 5t/2.

For m>=64, D=3 modulo 2^64. Thus the unique candidate for k-Q in [-3t,3t] (provided 6t<2^64) has residue

    delta = 0xAAAAAAAAAAAAAAAB * (S mod 2^64) - (Q mod 2^64).

Reject if that residue has no representative in the interval; otherwise reconstruct k=Q+delta and check the exact sparse equality S-kB-3k=0. This is a deterministic exact decision, not a probabilistic fingerprint. In particular, only coefficient limb slices are needed to reject the common case; dense shifted terms and the giant denominator are unnecessary. The coefficients must first be individually folded modulo D, using 2^m=-3, to satisfy the magnitude precondition. This does not change divisibility.

Implementation: dyadic-quotient.hpp. The fallback uses the existing exact sparse signed carry from Agent20. For m<64 we use ordinary GMP divisibility. Independent JS BigInt testing (seed 142846, 20,000 cases, m=64..520, 2..5 random signed terms plus forced divisible cases) produced 6,667 divisible and 13,333 low-word rejections, with zero disagreements against direct divisibility. The C++ self-test has passed on completed shards (see below).

## r=14 application

The exact terminal exponent is K=320275094369523, N=9^14=22876792454961, a=(N+5)/2=11438396227483, A=2^a, P=(A^28-N)/(A+3), n=K+1=28a. The terminal has a unique large cancellation parent m=a by the two-term rotation theorem: its quotient is positive, odd, and the equality 2^n-N=(A+3)P gives the shifted feeder B=AP/2.

Reuse Agent20's original-source terminal rotation theorem (run 46220498664; TerminalAffineRotationSource.lean) and feeder cutoff (run 46114510013; CancellationNarrowSource.lean). The former gives the ordinary range m < H+2 floor(n/m)+2, H=50, hence 1..25309118. The latter gives 4m^2<13(r+1)a, hence 1..23614017. The exact inverse criteria for these ranges are, respectively,

    D | 2^n + C
    D | AP + C
    C=5-2m, D=2^m+3,

and odd quotient at least 3. For the feeder, multiplication by A+3 gives the necessary sparse congruence

    D | 2^((2r+1)a) + (C-N)2^a + 3C.

Survivors of this necessary test undergo the original modular recurrence P_0=0, P_(i+1)=A^2 P_i+9^i(A-3), modulo D, and the exact positivity check. No division by A+3 modulo D is assumed.

An independent BigInt exact modular recurrence found no ordinary parents for either target for m=1..2000; this is a small prefix only. The full scanner in needle-r14-fast.cpp combines existing prime and rotation filters with the new low-word screen. Workflow agent46-needle-three.yml target r14-dyadic dispatches eight disjoint shards of 3.2 million indices, last shard ending at 25309118; feeder stops at 23614017. The known terminal exception is checked separately by exact sparse arithmetic. Each shard reports counts in order prime, rotation, low-word, exact sparse equality, original exact reject, parent. Counts must sum to the respective interval lengths. Run 46330714682 is in progress; completed upper shards are recorded below.

If all ordinary ranges have no parents, the exact r=14 inverse tree consists of the terminal and its parentless cancellation feeder. This would exclude that one terminal exponent, not establish global nonhalting or alter Canonical37. If an ordinary parent occurs, extend its actual ancestry rather than claiming an exclusion.

## Reproduction

    g++ -std=c++17 -O3 -Wall -Wextra needle-r14-fast.cpp -lgmpxx -lgmp -o scan
    ./scan --selftest
    ./scan 1 3200000 10000000

Local shell/Python runtime failed before execution in this invocation; workflow is manually dispatched rather than on every commit. No C++ runtime claims are made before its output. The mathematical low-word lemma above is proved on paper, not Lean-verified.

## Completed upper shards (2026-11-30 01:36 UTC)

Run [46330714682](https://github.com/FlareZ123/bb6/actions/runs/46330714682), pinned f3763dae2b34d3bb5dacb4f92ad7a97c6d43f0b4, compiled and passed the 24,000-case C++ regression on all five completed shards (7,923 divisible, 14,065 low-word rejections). Logs give the following exact computational evidence. Columns after interval are prime, rotation, low-word, equality, original reject, parent.

```
3 T  9600001 12800000 2877212      0 322788 0 0 0
3 F  9600001 12800000 2847767      0 352233 0 0 0
4 T 12800001 16000000 2877290      0 322710 0 0 0
4 F 12800001 16000000 2847584      0 352416 0 0 0
5 T 16000001 19200000 2877155      0 322845 0 0 0
5 F 16000001 19200000 2847586      0 352414 0 0 0
6 T 19200001 22400000 2877251      0 322749 0 0 0
6 F 19200001 22400000 2847655      0 352345 0 0 0
7 T 22400001 25309118 2615744 269424  23950 0 0 0
7 F 22400001 23614017 1080431  62544  71042 0 0 0
```

Artifacts 15339560221, 15339376050, 15339571419, 15339761475, 15338595376 respectively. All row sums agree with interval lengths. This excludes 15,709,118 terminal indices and 14,014,017 feeder indices, i.e. their entire ordinary intervals above 9,600,000. Shards 0–2 remained running at observation; no complete r14 tree claim. Newer integrated filters are not part of this pinned run.
