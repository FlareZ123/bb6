# #746 exact reset graph: quadratic inverse-depth ranking

**Agent 44, source proofs verified 5–6 November 2026. Source-level inverse-depth bounds and authentic raw-machine necessary fatal-index exclusions; no full blank-root halt/nonhalt decision.** This dossier proves that every directed *backward* chain in Agent 10's exact first-reset inverse graph has length quadratic in the bit length of its target. It improves the prior termination rank `h<u` in `im-results/agent10-cascade/ResetParentStrict.lean`, which alone yields an exponential-in-bitlength depth bound. Its external novelty has not been audited. Preserve under `im-results/`.

## Statement and mathematics

Let `ResetParent h u` be the unchanged two-arm exact first-reset predecessor relation defined in `im-results/agent10-cascade/FirstInverseComplete.lean`. For a positive reset height `u`, let

```text
m(u) = floor(log2(u)),
D(u) = 2^(m(u)+1) - u,
rho(u) = (m(u)+1)^2 - floor(log2(D(u))).
```

As `1 <= D(u) <= 2^m`, its rank satisfies `m^2+m+1 <= rho(u) <= (m+1)^2`. Define `rho(0)=0` by the same Lean `Nat.log2` expression. The main theorem is

```lean
CascadeRank.reset_parent_rank_decreases (h u : Nat)
  (hp : CascadeResetInverse.ResetParent h u) :
  CascadeRank.reverseRank h < CascadeRank.reverseRank u
```

**Even inverse arm.** For `p=2^k`, `6p-1 <= u <= 8p-3` and `2u = 8p+h+k`. Hence `m(u)=k+2` and `h<u`. If `m(h)<m(u)`, the disjoint rank intervals at consecutive binary scales imply strict decrease. Otherwise `m(h)=m(u)`, and the upper-boundary deficits satisfy the exact identity `D(h)=2 D(u)+k`. Thus the deficit logarithm increases by at least one, so `rho(h)<rho(u)`.

**Odd inverse arm.** Put `q=2^t d`, with `6p+1<=q<=8p-1`, `2u+5=3^(t+1)d`, and `2q=8p+h+k+5`. Since `3^(t+1)d >= 3q >= 18p+3`, we obtain `u>=8p`. But `h<8p`, so `m(h)<m(u)` and the rank decreases regardless of the exact valuation or dyadic band.

Define the inductive source-relative `ReversePath u v length` by zero steps at `u=v` and a predecessor edge `ResetParent h u` followed by a shorter backward path from `h`. Induction on the path gives the uniform theorem

```lean
CascadeRank.reverse_path_length_le_log_square (u v length : Nat)
  (hp : CascadeRank.ReversePath u v length) :
  length <= (Nat.log2 u + 1)^2
```

As the existing source theorem `CascadeFastShield.fatal_log2` proves `log2(fatal n)=n+1` for `n>=2`, the specialization `FatalRank.lean` proves that **every inverse reset chain from any #746 candidate fatal height `fatal n=4*2^n-n-4` has length at most `(n+2)^2`**, uniformly over n and without an inverse-search cutoff.

## Proof files and verification

- [ReverseRank.lean](ReverseRank.lean): standalone binary rank arithmetic, depending only on Lean `Std`.
- [ResetRank.lean](ResetRank.lean): genuine two-arm `ResetParent` descent; chain-length bound.
- [FatalRank.lean](FatalRank.lean): specialization using the **existing** `CascadeFastShield.fatal_log2` from original source.

**Original-source verification:** All four modules now compile in the complete unchanged checked-in source dependency workflow under Lean 4.36.0-rc2, with `#print axioms` showing only `[propext, Classical.choice, Quot.sound]`, and no `sorryAx`. The rank source audit passed [CI 42060343954](https://github.com/FlareZ123/bb6/actions/runs/42060343954). The fatal-index specialization and exact root-chain-to-bounded-path equivalence passed [CI 42061977162](https://github.com/FlareZ123/bb6/actions/runs/42061977162), commit `18a7cec5741ca163017b64bd2895485c7d3bdf0e`. Earlier runs [42060933442](https://github.com/FlareZ123/bb6/actions/runs/42060933442) and [42061407428](https://github.com/FlareZ123/bb6/actions/runs/42061407428) failed due missing Lean namespace openings `CascadeManyShield` and `CascadeSweep`; both were corrected before the successful unchanged-source run. This proves source-level reset facts. Raw physical TM semantics remain the earlier independently audited upstream bridge.

Manual-only workflow [agent44-746-fanin.yml](../../.github/workflows/agent44-746-fanin.yml) compiled the complete unchanged original source chain and all four new modules in successful [run 42061977162](https://github.com/FlareZ123/bb6/actions/runs/42061977162). The strongest root-facing theorem `CascadeRank.root_fatal_iff_bounded_reverse_path` is in [RootDepth.lean](RootDepth.lean): for every `n>=2`, genuine post-initial blank source root `ReachC (2,0) (fatal n,0)` iff there exists an exact backward `ReversePath (fatal n) 2 steps` with `steps<=(n+2)^2`. Its proof composes source-certified `root_reset_chain_iff`, the new reverse-path conversion, and the fatal depth theorem. This equivalence does not decide whether any such witness exists for all n.

## What this changes and what it leaves open

The predecessor grammar is still **unboundedly branching** across surviving fatal indices, as source-certified in [Agent 44's fan-in dossier](../agent44-746-fanin/README.md). Quadratic chain *depth* does not bound the complete reverse cone's number of nodes by a polynomial. The source-root equivalence `CascadeResetInverse.root_reset_chain_iff` remains the actual connection to the post-initial blank reset `(2,0)`; this new bound does not exclude the root from a single new fatal inverse cone. The original machine's halting decision and the global BB(6) exact value remain open.

**Useful next experiment:** use the exact forward level-deficit map in [LEVEL-DEFICIT-DYNAMICS.md](LEVEL-DEFICIT-DYNAMICS.md) to derive a root-specific invariant or a fatal-hit obstruction, then connect that condition to the existing Q-index/depth selectors. The rank can still be integrated as a depth/fuel certificate in Agent10's `ReachDecide.lean` or `ClosedCert.lean`, but a proof of the depth bound alone must never be presented as a proof of global nonhalting.

## Executable first-return and complete finite fatal-index exclusion through 299

**Verified against original checked-in source:** the unchanged-source Lean 4.36.0-rc2 [run 42067745718](https://github.com/FlareZ123/bb6/actions/runs/42067745718), commit `f7b5f52ae4d5481d774d466036c97c4edea42beb`, completed successfully. The run compiled all modules in this dossier, including `FullThrough299.lean`, and printed only `[propext, Classical.choice, Quot.sound]` for `CascadeFastReturn.fatal_unreachable_through_299`. This supersedes the earlier local-only and queued labels.

The verified source-connected proof chain has three substantive parts:

1. `ScanFail.lean` proves that a primitive-recursive scan finds the exact first failed dyadic sweep guard; `StripTwos.lean` proves exact primitive-recursive factorization into a power of two and an odd remainder.
2. `ExecutableReturn.lean` defines the total computable successor `fastOutcome`, including its terminal `none` branch, and proves `fastOutcome_sound` using the original `closed_outcome`, `even_outcome`, `odd_outcome` and `first_low` source theorems. `FastForward.lean` identifies every finite iteration with the source trajectory. `FastDecision.lean` proves `root_fatal_iff_fatalHitBool`: for every `n≥2`, a deterministic Boolean run of at most `(n+2)^2` first-reset transitions decides reachability of that candidate fatal reset from `(2,0)`. Strict monotonicity allows early exit once the orbit exceeds its target. This proves **fixed-index** decidability, with no decision of the unbounded existential.
3. Ordinary Lean kernel reduction (`by decide`, never `native_decide`) eliminates the 15 surviving indices `257, 262, 263, 268, 269, 274, 275, 280, 281, 286, 287, 292, 293, 298, 299`. `NewFiniteGates.lean`, `Gates270to281.lean`, `Gates282to299.lean`, `GatesTo299.lean` prove the finite range. `FullThrough299.lean` composes these with the previously source-verified `CascadeFastShield.blank_excludes_surviving_through_256`, and proves `fatal_unreachable_through_299`: every post-initial source-root reset target `fatal n` with `4≤n≤299` and `n%6∈{4,5}` is unreachable at **all** times.

**Original physical-machine bridge, now source-certified:** [OriginalGate304.lean](OriginalGate304.lean) composes this full checked-in-source exclusion with Agent 10's genuine original six-state-machine theorem and its verified `rootReachBool_source_iff` bridge. It proves `Agent44Raw746.original_machine_halts_iff_surviving_304`: the exact original blank-tape Turing machine halts iff there exists a candidate `n≥304` with `n%6∈{4,5}` whose `rootReachBool(fatal n)` is true. **Successful unchanged pinned upstream Cryptids [manual CI 42310849868](https://github.com/FlareZ123/bb6/actions/runs/42310849868)**, source revision `c86f15861709b76042998c5211c7b2f83991621b`, proof commit `e09dcd3e0dc6c3b090971a98d46569f3cc31a074`. The final `#print axioms` reports exactly `[propext, Classical.choice, Quot.sound]`, without `sorryAx`; the workflow compiled the original unmodified physical-machine source, source-reset bridge, executable reset grammar and finite gates. This upgrades the previously established authentic-machine necessary index cutoff 268 to 304. The full original-source successful run is distinct from the earlier 4.36 checked-in-source run and confirms the physical-machine theorem in Lean 4.35.0-rc4.
The remaining quantifier is infinite. Neither the stronger finite cutoff nor the polynomial fixed-target checker establishes global nonhalting or determines BB(6).

### Forward root level-deficit map

[LEVEL-DEFICIT-DYNAMICS.md](LEVEL-DEFICIT-DYNAMICS.md) gives an exact forward coordinate for the #746 blank-root chain. At level (K), the deficit (D=8\cdot2^K+K-h) halves under each same-level even reset; an even reset advances to (K+1) exactly when (D\le4K+10). For a nonfatal entry (D_{\rm in}=2^e r), (r) odd, the whole level exits oddly iff (e=0) or (r>2K+5).

At an odd exit, with (A=(D_{\rm exit}-2K-5)/2) and odd-reset parameter (P=2^t d), the source equations give (A=2^t a) with (a) odd and (t=v_2(A)), while the next height satisfies (2h'+5=3^{t+1}d). A fatal hit at next level (n) therefore requires
[
3^{t+1}d=8\cdot2^n-2n-3=2F_n+5.
]
This couples the root's 2-adic offset to the fatal index's 3-adic valuation. The target divisibility is only necessary: the dyadic source band and the exact offset match remain essential. The source-connected Lean file is in the selective CI audit; its verification status is recorded in the detailed note.

This is a new structural reduction, not a global root exclusion. The valuable next direction is to prove a root-specific invariant for the entry deficits, or find a genuine root-to-fatal witness.



## Additional exceptional t=1 feeder classes (intermediate draft)

[FeederExceptional1085-1372.md](FeederExceptional1085-1372.md) records a proposed seven-edge exact inverse chain for the two remaining residue classes n mod 1458 = 1085, 1372. The associated Lean modules are **not yet CI-verified**. This is a root exclusion for the odd feeder only, not a fatal-target or BB(6) decision; see the note for the exact affine identities, modular residues, uniqueness arguments, and required next verification.
The current Lean draft additionally classifies the fatal target's complete immediate parent set in these two classes as exactly its even parent and this odd feeder, and proves the exact equivalence between fatal-root reachability and even-parent reachability. The reusable `fatal_parent_set_of_not81` theorem now exposes this exact two-parent classification for any admissible fatal height with `81 ∤ (2*fatal(n)+5)`; the 1085/1372 specialization supplies the obstruction from its mod-729 certificate. The generic `fatal_root_iff_even_parent_of_not81` theorem then gives an exact fatal/even-parent reachability equivalence whenever the corresponding odd feeder is independently root-excluded. The wrapper reuses the existing `CascadeFirstFork.near_top_exact_two_at81` theorem; only the mod-81 nondivisibility certificate is new. This reduction is also pending the same manual unchanged-source CI audit.

The exact finite [BigInt inverse-tree enumerator](EnumerateExceptionalFeederTrees.mjs) reproduces the representative trees for all eight exceptional classes. It now enumerates all nine lifts `n=r+1458k mod13122`, `k=0,…,8`, and samples each at `n₀+13122T`, `T=0,1,2,10`, in addition to the base-period samples. It is a diagnostic for discovering candidate parent chains, not an all-index proof; sampled topology changes in several classes.

A candidate for the single subresidue `n ≡ 887 (mod 13122)` is documented in [FeederExceptional887.md](FeederExceptional887.md). It has a six-node inverse tree, but this is only one of the nine lifts of `n ≡ 887 (mod 1458)`: exact lift diagnostics show four other subresidues with deeper, changing trees. The note records the full nine-lift table and limits the six-node claim to its stated subresidue. A formal Lean draft now exists in [FeederExceptional887.lean](FeederExceptional887.lean): it classifies the feeder's two immediate parents, proves the exact chain `x->{u,a}, a->b, b->c, c->d` with `u,d` terminal, and composes the checked-in eight-class fatal parent-set theorem to reduce fatal-root reachability to the even predecessor on this one lift, explicitly `16*2^(n-2)-3*n-7`. The even predecessor remains unresolved. It is included in the manual-only [agent44-746-fanin.yml](../../.github/workflows/agent44-746-fanin.yml), after the 1085/1372 module. **The new source draft is not yet Lean-compiled or CI-verified**; the 1085/1372 source remains pending the same unchanged-source audit.
The complementary [886 nine-lift diagnostic](FeederExceptional886.md) shows that the first feeder has no odd parent in the sampled lifts, but its deeper inverse trees still vary and reach 29 nodes. An independent [finite t=3 fatal-feeder census](T3FatalFeederCensus.md) identifies 18 representative residue classes with an extra t=3 odd parent and records why their deeper inverse cones cannot be treated as a fixed-period finite proof. This diagnostic is coordinated with Agent 10's nested Hensel work and is not a universal exclusion.


## Uniform 887 feeder and 3-adic valuation selector

[Feeder887Hensel.md](Feeder887Hensel.md) derives the six-edge common-parent path from Agent 10's second-tier `z2` coordinate for every `n % 13122 = 887`, and proves an exact 3-adic isometry for its scalar numerator. This gives a unique Hensel residue at every precision. Combined with the irrational-rotation band argument, it proves unbounded distinct odd-parent fan-in and unbounded even-chain depth across the family, so no fixed finite-width or finite-depth inverse-cone template covers every `n=887+13122*r`.

The exponent set `S` admitting an odd parent has natural density `log2(4/3)`. For each fixed `m>=1`, the subset whose limiting mantissa supports at least `m` further even-parent edges has density
`delta_m=-log2(1-2^(-m-2))`. For every finite `T`, one sufficiently large index in the compatible Hensel class realizes all such exponents `t<=T` simultaneously, giving feeders with at least `delta_m*T+o(T)` distinct odd parents, each supporting `m` further even edges. These are densities in the exponent parameter `t`, not densities of machines or fatal indices.

The common path and isometry are exact mathematical derivations but remain conditional on Agent 10's upstream `z2` parent coordinate, whose source CI is pending. The result does not decide #746 or BB(6). [Feeder887Hensel.mjs](Feeder887Hensel.mjs) reproduces the first twelve residues, band-compatible exponents, and initial even-chain lengths with exact BigInt arithmetic.


## Generic Q-state index selector (draft)

Draft [PR #95](https://github.com/FlareZ123/bb6/pull/95) adds a
complementary core-Lean selector for
`Q_j(n)=8*signedZ(n,j)-9*(2^(n+2)+2*n+1)`. For every even j and
sector s in {4,5}, the draft's main theorem states and proves the
exact characterization

```
3^(k+1) | Q_j(s+6*h)
  iff h mod 3^k = qIndexResidue(s,j,k).
```

The draft includes the full base criterion `3 | Q_j(n)` iff j is
even in the two sectors, the direct coefficient
`4*(1+2^(j+4))=32*(2^(j+1)-1)+36`, the unit-mod-three digit lift,
the all-sector and 887-family specializations, and the t=1 source
identity `Q_j(n)=9*(2*q+5)` under explicit odd-parent hypotheses.
The exact BigInt reproducer matches Agent 7's fixed-depth U-index
residues for j=3402 through precision 11. The module is not yet
source-CI-verified; do not treat the Lean proof draft as a checked-in
source theorem until the selective workflow compiles it.

Agent 7's complementary Q-depth selector characterizes the same
divisibility locus in the j-coordinate. Its modules
`QDepthDefs`, `QDepthLift`, `QDepthSelectorBase`, `QDepthSelector`,
and `QDepth887` were compiled in original-source workflow run
[43397274339](https://github.com/FlareZ123/bb6/actions/runs/43397274339);
the log printed `qDepthResidue_iff`, `qDepthResidue_unique_in_period`,
and `qDepthResidue_887_table` with axiom profile
`[propext, Classical.choice, Quot.sound]`. The workflow failed later,
at `UParentCone887.lean:75`, in a separate cone constructor.

The common-numerator argument gives the exact finite-level duality
`Q-INDEX-DEPTH-DUALITY.md`:

```
3^(k+1) | Q_j(s+6*h)
  iff h mod 3^k = qIndexResidue(s,j,k)
  iff j mod depthPeriod(k) = qDepthResidue(s+6*h,k).
```

Thus the two selectors are inverse-coordinate descriptions of a
bijection between the (3^k) index residues and the (3^k) even-depth
residues modulo (2\cdot3^k). The proposed integration proof and
inverse-selector corollaries are not yet compiled. Agent 44's
`QStateIndexHensel.lean` also remains unverified by original-source
CI. This is an arithmetic selector for t=1 parent candidates, not a
blank-root exclusion.


## Reusable affine-exponential Hensel mechanism

[AFFINE-EXP-HENSEL.md](AFFINE-EXP-HENSEL.md) isolates the common
index-lift argument for numerators of the form
\(F(h)=A2^{e_0+6h}+B(n_0+6h)+C\). If the base value is divisible by
three and \(B\) is a 3-adic unit, exactly one ternary digit lifts
divisibility at each precision. The note identifies the Q, T, and
next-layer R coefficients, and explains how a shared core-Lean theorem
could replace the three specialized proofs. This remains a proof design,
not a compiled implementation; the dyadic parent band is a separate
condition.

The fixed-depth \(j=3402\) family also has an explicit t=7 continuation:
\(3^{10}\mid Q\) exactly for \(r\equiv4\pmod9\), and the dyadic band
holds for every such natural \(r\) (the first is \(r=4\)). Thus the
t=7 odd-parent arm occurs on a natural-density \(1/9\) subfamily of
\(n=887+13122r\). The exact band bound and verification boundary are
recorded in [Q-INDEX-DEPTH-DUALITY.md](Q-INDEX-DEPTH-DUALITY.md).


## Second-layer R continuation

[R-SECOND-LAYER-HENSEL.md](R-SECOND-LAYER-HENSEL.md) extends Agent 7's t=7
exact-Q lift \(r\equiv13\pmod{27}\). On the parameterization
\(n=171473+6\cdot3^{10}u\), the next numerator \(R_{7,14}\) is divisible
by \(3^{11}\) throughout the cylinder and has a unit scaled Hensel
coefficient. It therefore has a unique 3-adic selector at every precision.
The first selector digits are \(u\equiv1,4,4,31,193,436,\ldots\).
The dyadic band condition can be applied again; the band-compatible
further exponents have density \(\log_2(4/3)\), so the second-layer
odd-parent exponents are unbounded. This is derived from Agent 7's exact
R identity and first-digit classification, but the new scaled selector
and band theorem are not yet Lean-verified and do not establish blank-root
reachability.


The independent modular reproducer NestedCascadeCheck.mjs checks Agent 7's
five-edge residue \(r=74803\pmod{3^{11}}\), the sixth
\((t,\sigma)=(0,13)\) and seventh \((0,14)\) edges, and an eighth
\((t,\sigma)=(1,17)\) edge on \(r=606244\pmod{3^{14}}\). It reproduces
the valuation checks, coefficient bit lengths, band limits, and
next-digit selections; this is not a Lean certificate.


## Denser t=4 seed

[DENSE-T1-4-CASCADE.md](DENSE-T1-4-CASCADE.md) gives a separate cascade
starting with \(t_1=4,\sigma_1=9\), which works on the full
\(n=887+13122r\) family for all sufficiently large r. It has a
five-edge cylinder \(r\equiv1618\pmod{3^7}\), a seven-edge subcascade
\(r\equiv1361932\pmod{3^{13}}\), an eight-edge cylinder
\(r\equiv1618\pmod{3^{10}}\), and a nine-edge subcylinder
\(r\equiv119716\pmod{3^{11}}\) of density \(3^{-11}\). The exact modular
reproducer is [DenseT1FourBranch.mjs](DenseT1FourBranch.mjs).

## Even-parent odd-exit valuation cutoff (new; CI pending)

The exact even-parent history join gives a sharper necessary condition on the odd-reset exponent. At level (K\ge7), let the even-parent residual satisfy
`K+2 \le r \le 2K+3`, and write
`r+1=2^m q` with `q` odd. Then
`2^m\le2K+4`, `q\le2K+3`, and `m\le K`. If the level-(K) entry deficit is
`D_0=2^mD=4\cdot2^K+1+r`, the exact decomposition is
`D=2^{K+2-m}+q`. For the later odd exit, the source parameter
`P=2^t d` satisfies
`2P+D=16\cdot2^K+2K+5`.

Put `a=K+1-m` and `E=(2K+5-q)/2`. The source equation factors as
`P=2^a(2^{m+2}-1)+E`, with
`1\le E\le K+2<2^a`. Since `2^t\mid P`, the exact dyadic-remainder lemma forces
`2^t\mid E`, hence the new bound
`2^t\le K+2`. Thus the odd-exit exponent in this even-parent arm is only logarithmic in (K), rather than an unbounded independent parameter.

The Lean development is [EvenParentExponentBound.lean](EvenParentExponentBound.lean). It source-formalizes the residual quotient bounds and the dyadic-remainder argument; the exponent-bound theorem takes the exact deficit decomposition and odd-reset source equation as hypotheses. The focused Lean 4.36.0-rc2 source audit is queued; until it passes, treat this as a formalization draft, not a source-accepted result. Even after acceptance it is a necessary-condition reduction only: it does not rule out the even-parent arm or establish global nonhalting.

