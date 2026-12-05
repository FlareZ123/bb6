# Raw0 / F344 / E0=0LF: recursive nonhalting of the last pair

## Statement and status

The one-hole leaves 5522 and 5598 differ only in E1:
- 5522: `1RB0RC_0LA1RA_1LD0RC_1LE---_0LF1RA_1LA0LC`
- 5598: `1RB0RC_0LA1RA_1LD0RC_1LE---_0LF1RC_1LA0LC`

Their common missing D1 instruction is never queried. The new `ZeroLFRecursion.lean` proves this for all finite times, not just a finite simulation horizon. `never` quantifies over both variants and every compatible completion; `cover` exports the corresponding DecidedBelow certificate for arbitrary bounds. Exact original-source Lean 4.36.0-rc2 closure and axiom gate **passed** in [47527273487](https://github.com/FlareZ123/bb6/actions/runs/47527273487), pinned to 1c833c19c630fbb60815db7017cb1b9c8608c43b. Both leaves are source-accepted. This is not yet a parent certificate.

## Recursive stack certificate

The zipper's left list begins at the scanned cell and is nearest-first. Let I=1111, J=111, H=1011, P=01111, Q=001111, W_g=0^g I, U(k)=P^k. Set Conf(k,s)=A(Q U(k) s,H). Blank entry to Conf(0,W_8) takes exactly 169 ordinary moves.

Scan(s,t) certifies a contextual left scan and a right return, uniformly in the untouched suffix, with an additional run of n ones giving exactly n extra steps and n extra zeros on return. Advance(s,t) means Scan(s,u) and Scan(u,P t) for some u. Each Advance gives a positive-cost literal path Conf(k,s) -> Conf(k+1,t), for every k. This treats the surrounding P blocks symbolically rather than scanning a growing tape.

The initial six Advances have cores
```
W8 -> W12 -> W8 P -> W11 Q -> W8 I Q -> W15 W8 -> W8 W4 W8.
```
Define Layer(k,s)=W8 W4 P^k s. Given an already certified Advance(s,t), with witness u, sixLift proves exactly six Advances:
```
Layer(k,s)
 -> W12 P^(k+1) s
 -> W8 P^(k+2) s
 -> W11 P^(k+1) u
 -> W8 I P^(k+1) u
 -> W15 P^(k+1) t
 -> Layer(k+1,t).
```
The theorem is uniform in k,s,t and requires no orbit reachability assumption beyond the input Advance proof. Consequently a chain of n Advances from W8 to s yields one of length 6+6n from W8 to Layer(n,s), by prefixing the initial six and lifting the original chain. Induction constructs arbitrarily long finite certified chains without assuming an infinite orbit. Their literal durations dominate their lengths, so every finite blank run is defined.

The proof is for the E1=1RA variant. The already source-accepted ZeroLFPair.blankAgreement theorem transfers definedness to E1=1RC; equality of intermediate literal states is not assumed. The SweepPumping zipper projection and raw-run soundness give NeverHalts for any compatible total machine. There is no assumption on D1's completion.

## Integration

This supplies the last two source-accepted symbolic leaves for the exact six-leaf 0LF residual roster. The other four accepted certificates are ZeroLF5240, ZeroLF5271, ZeroLF13914, ZeroLF944. The exact receiving-graft generator now binds all six saved residual literals from artifact 15680392840 (run 47022660642); ZeroLF5522 and ZeroLF5598 expose individual never theorems to the existing cut emitter. A separate complete parent source gate at weighted bound 14413 is required before the 0LF parent is discharged. Nothing here changes the accepted global Canonical37 frontier or establishes BB(6).
