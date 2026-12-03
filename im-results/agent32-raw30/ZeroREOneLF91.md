# 1LF row 91: twenty kernel-accepted nonhalting D1 branches, full weighted Cover accepted

Frozen discovery row 91: `1RB0LC1RC0LB0RD0RE1LB---1LF1RA1LB---`. The blank machine first queries D1 at 1452. The two holes D1/F1 cannot be treated as a one-hole late halter. Split D1 into 25 choices; immediate halt is bounded, D1=0LE,1LE reach F1 at 1454 and 0RF,1RF at 1453. The other 20 survive 2,000,000 primitive steps in the partial table (not evidence of nonhalting on its own).

- D1=1LC: exact 2-step cycle returning to D with L=1(0111)^10, R=11011 at seed 1452.
- D1=0RD: seed 1940 D(10T,empty), T=00111011101110111011101110111011101110111011101110111. Arbitrary suffix X gives D(10X,empty) -> D(1001X,empty) in 10 steps.
- D1=0LD or 0LF: shared sweep recurrence. Define D_n=D(1(0111)^(n+1),11011), M_n=A(0101111(0111)^n,11011). The blank seed at 1452 is D_9. D_n -> M_n in 34+16n and M_n -> D_(n+1) in 42+16n; total 76+32n. The two variable sweeps transfer 0111 blocks left-to-right as 0011 blocks (12 steps each with right 000 guard), and back right-to-left (4 steps each with left 010111 and right 011 guards). Every finite prefix/tail kernel is proved definitionally in the Lean module. Both variants use identical sweep costs because D0 and F0 agree. Thus all four exact subbranches avoid F1 indefinitely.

The four original-source proofs passed Lean in run 47103701246 (100 literal completions).

## Sixteen new kernel-accepted affine returns

Write D(N,R) for D with left/current word 1(0111)^N and right word R. In each following row, the witness gives D(N,R) -> D(N+d,R) in A*(N-1)+B primitive steps for every N>=1. The source generator LF91Sweep.js aligns the N=1 and N=2 trajectories and checks the arbitrary-tail kernels, then emits original-source Lean proofs using Agent46AutoPump. The return is kernel-checked for every exponent, not an extrapolation from two sample clocks.

| D1 | R | d | A | B | blank seed (time,N) |
|---|---|---:|---:|---:|---|
|0LA|11011|8|176|1172|1452,10|
|0LC|11011|8|176|1180|1452,10|
|0RA|11011|8|176|1186|1452,10|
|0RE|11011|8|176|1188|1452,10|
|1LB|11011|8|176|1178|1452,10|
|1RA|11011|8|176|1182|1452,10|
|1RB|11011|8|176|1176|1452,10|
|1RC|11011|8|176|1182|1452,10|
|1RD|11011|8|176|1172|1452,10|
|0RB|11011|6|112|722|1452,10|
|0RC|1011|4|48|266|1698,12|
|1LA|11011|7|144|874|1452,10|
|1RE|1011|5|80|396|2580,15|
|0LB|11011|17|352|3972|1452,10|
|1LD|11111|12|304|2558|7410,23|
|1LF|11111|12|304|2558|7410,23|

All sixteen original-source theorems passed Lean (standard axiom profiles, no sorryAx/native_decide). Runs: [A 47119206837](https://github.com/FlareZ123/bb6/actions/runs/47119206837), [B 47119216837](https://github.com/FlareZ123/bb6/actions/runs/47119216837), [C 47119231307](https://github.com/FlareZ123/bb6/actions/runs/47119231307), [D 47119240442](https://github.com/FlareZ123/bb6/actions/runs/47119240442), [E 47119436691](https://github.com/FlareZ123/bb6/actions/runs/47119436691). A-D source 60cf546ff15ef771e44454e2e7666ceb37dcc34f; E source aba0f5512693ee26bb29bf3edbb4d762e9aa6556. The last two share the exact return D(N,11111) -> D(N+12,11111) at cost 304N+2254, with seed N=23 after 7410 moves. Twenty checked nonhalting branches (500 disjoint literal completions) total.

## Exhaustive parent closure (accepted)

The immediate D1 halt is at raw ordinary count 1452. For D1=0LE or 1LE the first F1 query is at 1454, and for D1=0RF or 1RF it is at 1453. If F1 is nonhalting, those four refined tables have no halting transition anywhere. The original source `Raw30ZeroRELF91Cover.lean` at dc705cc128bbe5cbd9647b5c4b5a09abed9429b2 consumes all twenty nonhalting theorems and proves the finite halter bounds by common prefix transport. The full theorem `BB6.Agent32Raw30ZeroRELF91Cover.cover : Cover (WeightedBound 1460) parent` passed [47125182145](https://github.com/FlareZ123/bb6/actions/runs/47125182145), with standard axiom profile and no sorryAx/native_decide. Artifact `raw30-lf91-complete-cover` ID 15732186881, SHA256 d43480a294ab070fe135cc44c3782522eb10e5288ec1092e7dad20cb921e6a81 contains the imported olean/source closure (excluding the shared pinned base). All 625 literal completions are covered. No broader 1LF child or global decrement claimed.
