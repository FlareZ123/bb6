# F368: exact AA-section clean acceleration and periodic-itinerary obstruction

Agent 45, 29 November 2026. **Paper proof and exact integer computation; not a Lean-accepted blank-root decision.** F368 is the representative of group 265 in the 29 November 515-group list (15 literal members), absent from the nine pending-community-decision overlay. No Cover or canonical roster decrement is claimed.

This advances the nonlocal polynomial route in [F368-nested-marker.md](F368-nested-marker.md), rather than rechecking the finite blank orbit or local-factor invariants. Let (X=1+z) over 𝔽_2. Polynomials are the monic binary prefix codes (the leading 1 is the sentinel). All identities below use ordinary polynomial arithmetic over this field; (v_X) is the exact multiplicity of X, with infinity for zero.

## 1. A periodic itinerary has at most one possible polynomial cycle

The actual source recurrence is [F368PolyDynamics.lean](F368PolyDynamics.lean), `polyStep`. A successful suffix rule at phase p appends a block word v of length m with code V=polyValue(0,v). Put δ=1-p (clean phase is p=0), e=m+δ, and C=δ z^m + X V. Then precisely

```
X P_next = z^e P + C.
```

Indeed the numerator before exact division by X is P in pending phase and zP+1 in clean phase. The shift and appended code give the displayed equation. In both phases the numerator is divisible by X by its phase definition.

Take any nonempty word of r **successful** suffix rules returning to its initial suffix s, with the phases and output words specified. Write E=sum e_i. Define B_0=0, B_(i+1)=z^(e_i) B_i + X^i C_i. By induction the composed equation is

```
X^r P' = z^E P + B_r.
D = X^r + z^E;   W(P) = D P + B_r.
X^r W(P') = z^E W(P).
```

The last equality follows by substitution and characteristic two. D(1)=1 for r>0, including E=0, so D is nonzero and coprime to X. If the itinerary repeats q complete times then, unless W(P)=0,

```
v_X(W(P)) >= rq,       q <= floor(deg(W(P))/r).
```

This is a finite repetition bound for an arbitrary specified suffix cycle, including cycles with negative or zero degree drift. An infinite repetition forces W(P)=0, hence P=B_r/D, exactly P'=P. Conversely this candidate gives an actual cycle if it is a nonzero polynomial and its r individual phase tests and suffix rules succeed. Thus a periodic phase-and-suffix itinerary cannot conceal unbounded polynomial growth. One can classify *a given* cycle by a single polynomial division and r phase tests, without unrolling its repetitions. This does **not** assert that every itinerary is periodic or that the actual root cannot be an exact translated cycle; the latter would require a separate root or tape-growth proof.

## 2. Exact maximal clean run at suffix AA

The clean AA suffix rule is v=[true], t=AA (23 primitive suffix ticks). Directly from the seven source macro rules, or `suffix_rule("0101",0)` in [f368_dyadic.py](f368_dyadic.py), it takes D(AA,r) to A(V AA,r) for arbitrary r. Consequently its polynomial update is

```
F(P) = (z^2 P + 1)/X,      allowed exactly when P(1)=1.
d = X+z^2 = 1+z+z^2.
w = d P + 1.
X w(F(P)) = z^2 w(P).
```

The polynomial w is never zero for polynomial P: d is nonconstant and cannot divide 1. Since d(1)=1, the phase is clean iff w(1)=0. Every clean step reduces v_X(w) by exactly one, preserving AA. Therefore **the maximal clean streak from any finite AA prefix is exactly v_X(d P+1)**; it is at most deg(P)+2. The next phase is pending, not an indefinite clean self-loop. This is a complete unbounded decision of that branch, not a sampling statement.

If j denotes this exact clean streak, the first pending prefix Q=F^j(P) obeys

```
d X^j Q = z^(2j) (d P+1) + X^j.
```

Thus an entire clean streak can be evaluated in one exact polynomial expression. For a known hazardous pending valuation k>0, its clean precursors are exactly the disjoint residue cylinders indexed by j>=0:

```
v_X(z^(2j) (d P+1) + X^j) = j+k.
```

There is no missing phase condition: the valuation being strictly greater than j forces v_X(dP+1)=j, so all preceding j clean steps really exist and the next pending run has exact valuation k. Equivalently the cylinder is the unique residue

```
P = d^(-1) [1 + z^(-2j) X^j (1+X^k)]   mod X^(j+k+1).
```

All inverses here exist in the indicated X-adic quotient. For k=4666, the existing `valuation_hazard` and generated `marker_witness` (see nested-marker dossier for local versus full-source status) imply that **every** prefix in one of these cylinders at AA halts at D1. These are prepared-state implications conditional only on that existing finite source path; no authentic AA cylinder hit is asserted.

## 3. Exact smallest degree in this union of known hazard cylinders

This is a finite extremum with an unbounded reduction, not a blank-root search. A target pending prefix Q=X^k H has H(1)=1. It has j clean polynomial predecessors iff

```
d Q + 1 = 0 mod z^(2j),   equivalently
H = X^(-k) d^(-1) mod z^(2j).
```

Necessity follows from the composed equation in section 2. For sufficiency, the inverse clean step is P=(XQ+1)/z^2. If dQ+1 is divisible by z^2, then d=X+z^2 gives the needed divisibility. The inverse is a polynomial with P(1)=1, and direct substitution gives F(P)=Q. Furthermore dP+1 = X(dQ+1)/z^2, so the congruence descends by two powers of z each inverse step. This constructs exactly j valid clean predecessors and no hidden phase choice. Each clean step increases degree by one (for nonzero polynomial input), hence deg(P)=k+deg(H)-j.

For a fixed j, let R_j be the degree <2j residue of the rational series X^(-k)d^(-1) in z. The minimum possible degree of odd-parity H is deg(R_j) if R_j has odd parity, and 2j otherwise (take R_j+z^(2j)). There is no smaller H in the latter case because every change of residue has degree at least 2j. This includes j=0, where H=1 minimizes.

Also j=v_X(dP+1)<=deg(P)+2. The direct hazard P=X^k has degree k, so no j>k+2 can improve the minimum. The exact finite problem for k=4666 therefore has only 4669 cases j=0,...,4668.

Independent exact BigInt calculations in two coordinate systems gave the same minimum:
- X-adic residue formula in section 2: unique minimizing j=3, degree 4665;
- z-adic minimum-odd-quotient formula above: unique minimizing j=3, H=1+z+z^2=d, degree 4665.

The minimizing prepared code is obtained by applying P=(XQ+1)/z^2 three times to Q=X^4666 d. The reverse degree sequence is 4668,4667,4666,4665; reverse X-valuations are 4666,0,0,0. A direct three-step clean evaluation recovered Q exactly. The attached [f368_aa_return.py](f368_aa_return.py) implements both finite calculations and direct witness check using Python integers. The equivalent calculations were executed in the available JavaScript BigInt runtime; the Python file itself was not executed because the local runtime returned ClientError.

**Scope:** degree 4665 is minimal only among AA-suffix prefixes whose *first pending run*, after zero or more clean AA self-loops, has the already known exact valuation 4666. Other failure paths, other hazardous valuations and smaller halting prepared states are not ruled out. The least halting blank-start time and even F368's verdict remain unknown.

## Next mathematical edge

At every authentic AA boundary, replace naive repeated clean steps by the exact valuation and composed polynomial identity in section 2. The next useful question is whether this root-specific sequence can hit the disjoint cylinder union above or any analogous cylinder for another independently established inner hazard. A proof of avoidance of these cylinders alone is not a complete nonhalting argument: other suffix failures must also be excluded. The periodic-itinerary theorem rules out any proof strategy that proposes a periodic phase/suffix word with a growing prefix and provides an exact check for candidate cycles. No more bounded local-factor search or larger arbitrary-prefix simulation is needed to establish these identities.

## Source acceptance and stronger follow-up

`F368AAClean.lean` and `F368AACleanHazard.lean` compiled in [CI 46291756030](https://github.com/FlareZ123/bb6/actions/runs/46291756030); the arbitrary-source trace perturbation theorem `F368.TraceChecker.check_sound_perturb` passed [CI 46292813276](https://github.com/FlareZ123/bb6/actions/runs/46292813276). The subsequent [328-phase hazard](F368-short-hazard.md) is a much shorter prepared-state fatal cylinder than the valuation-4666 example and now has a complete source proof (CI 46293633752). The [weighted reset theorem](F368-weighted-reset.md) uses it to prove density-one halting among large finite prepared prefixes; no claim about the genuine blank orbit follows.
