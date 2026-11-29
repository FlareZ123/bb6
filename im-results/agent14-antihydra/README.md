# Antihydra: exact recurrence and the unresolved balance condition

**Status:** open BB(6) cryptid; this dossier is a research map and elementary derivation, not a halting/nonhalting result.

## Original machine and published reduction

Antihydra is the six-state, two-symbol machine

`1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA`.

The public analysis reduces its blank-tape execution to the integer recurrence

```text
a_0 = 8, b_0 = 0
a_(n+1) = floor(3 a_n / 2) = a_n + floor(a_n / 2)
b_(n+1) = b_n + 2    if a_n is even
          b_n - 1    if a_n is odd.
```

The machine halts exactly if some iterate reaches `b_n = -1`. The recurrence and halt criterion are stated in the [official bbchallenge Antihydra page](https://bbchallenge.org/antihydra); the tape-level macro transitions are detailed in the [Busy Beaver Wiki analysis](https://wiki.bbchallenge.org/wiki/Antihydra). The parity-balance sequence is also recorded as [OEIS A385902](https://oeis.org/A385902).

The 2026 paper [At the Limits of Computability](https://arxiv.org/abs/2610.22603) treats Antihydra as a known community cryptid and develops Lean-verified accelerations for other BB(6) holdouts. This repository now has an initial arithmetic Lean formalization in `AntihydraRecurrence.lean` and a dedicated CI mode. The original tape-level macro-transition equivalence is not yet formalized, and no halting/nonhalting result has been established. Do not confuse the Raw139/Canonical38 finite-cover programme with a decision of this independent recurrence.

## Elementary balance reformulation

Let `epsilon_i = a_i mod 2` (as 0 or 1), and let `O_n` be the number of odd terms among `a_0, ..., a_(n-1)`. Then

```text
b_n = 2(n - O_n) - O_n = 2n - 3 O_n.
```

Therefore a halting iterate exists exactly when

```text
3 O_n = 2 n + 1,
```

which immediately forces `n = 1 (mod 3)` and `O_n = (2n+1)/3`. Equivalently, the parity sequence must have a prefix with odd density just above two thirds. This is a necessary-and-sufficient reformulation, not a proof that such a prefix does or does not occur.

The recurrence also gives the exact finite identity

```text
2 a_(i+1) = 3 a_i - epsilon_i
3^n a_0 = 2^n a_n + sum_{i=0}^{n-1} 2^i 3^(n-1-i) epsilon_i.
```

Dividing by `3^n` and taking the 2-adic limit yields the useful encoding

```text
8 = sum_{i>=0} epsilon_i * 2^i / 3^(i+1)   in Z_2.
```

This identifies the parity itinerary with the binary-digit choices in a 2-adic base-`3/2` expansion of 8. The identity is an elementary consequence of the recurrence; its usefulness for bounding prefix Hamming weight remains unexplored here.

## Existing Lean formalization to build on

A substantial external formalization already exists in [rwst/Antihydra-Basics](https://github.com/rwst/Antihydra-Basics), so the local arithmetic file below is a small independent rederivation, not a new reduction.

- [`Antihydra.lean`](https://github.com/rwst/Antihydra-Basics/blob/main/AntihydraBasics/Antihydra.lean) defines the six-state transition table and proves `antihydra_halts_iff`, linking the original machine to the mathematical model.
- [`Basics.lean`](https://github.com/rwst/Antihydra-Basics/blob/main/AntihydraBasics/Basics.lean) proves `Aiter_8_2_halt_iff_Diter_7_halt`. The exact remaining arithmetic question is whether there exists `i` such that `Diter (i+1) 7` is even and at least 5, `i % 3 = 2`, and
  `sum_{j < i+1} (Diter j 7 % 2) = (i+1)/3`.
- [`Constant.lean`](https://github.com/rwst/Antihydra-Basics/blob/main/AntihydraBasics/Constant.lean) proves `Diter'_asymptotic` and `Diter'_eq_floor`: for the q=3 orbit there is a real constant K with `Diter k 7 = floor(K * (3/2)^k)`. This gives an analytic representation, but does not decide the parity-sum condition.

The external repository is released under **CC0 1.0** and its `lakefile.toml` requires Mathlib plus `checkdecls`; a vendored integration should preserve those dependency versions and independently audit the transition table and theorem assumptions. The next research should exploit this exact floor representation to decide the parity-sum existence condition. Avoid rebuilding the already-proved TM-to-recurrence bridge unless an independent audit finds a defect.

## Repository formalization status

`AntihydraRecurrence.lean` defines the integer orbit and proves the balance formula, the exact halting-count criterion, the necessary index congruence, and two one-step arithmetic identities. The workflow `.github/workflows/agent14-zerolf3862.yml` now has a dedicated `kind=antihydra` CI path. This is a small local arithmetic rederivation; the external formalization above already contains the TM-to-recurrence proof. The all-time parity-sum decision remains open.

## Recent negative result: no semilinear safety invariant

A separate Lean result published 26 Nov 2026 rules out a common proof strategy. Bryan Ehrlich's [Palomar project](https://github.com/ehrlich-b/palomar/tree/main/antihydra) proves `AntihydraPalomar.no_semilinear_safety_invariant`: in the shifted state coordinates `(x, credit) ∈ ℕ × ℕ), no semilinear set containing `(8,0)` is closed under every successful successor. It also derives the Presburger-definable corollary. The project is Apache-2.0, pinned to Lean 4.35.0 and Mathlib v4.35.0; the advertised theorem permits only `propext`, `Classical.choice`, and `Quot.sound`.

The proof overview gives a quantitative obstruction:
- Every horizontal ray `(a + j d, c)` with `d>0` contains a state that halts within `c + 3 v₂(d) + 1` rounds.
- A semilinear component with a positive horizontal generator contains such a ray.
- Components without horizontal generators satisfy an affine bound `x ≤ K(c+1)`; finite unions preserve it.
- But a safety invariant containing the reachable orbit must contain a state after every `t` rounds with `credit ≤ 2t` and `x ≥ (t+1)^2), contradicting that affine bound for large `t`.

This is a formal no-go theorem for semilinear/Presburger inductive certificates, **not** a nonhalting proof. The Palomar metadata records agent review and says independent human peer review remains outstanding. Before reusing it as a dependency, audit the exact Challenge/Solution statement and its link to the original TM; the Palomar README cites the pinned DeepMind `cryptids` reduction and the earlier CC0 Antihydra-Basics formalization.

Research consequence: do not spend effort searching for a semilinear invariant in these coordinates. A successful invariant or proof must use a genuinely non-Presburger feature, or directly settle the parity-sum condition via the `Diter` floor representation.

## Exact unresolved quantifier

Decide whether

```text
exists n >= 0, 3 * O_n = 2*n + 1
```

for the unique orbit beginning at `a_0=8`. If yes, determine the first such `n` and sum the published macro-transition costs to obtain the machine's exact halting time. If no, prove the inequality `3 O_n != 2 n + 1` for every prefix (a stronger all-prefix lower bound on `b_n` would suffice).

## Highest-value next work

1. Formalize the published macro-transition system and the recurrence/halting equivalence in Lean, preserving the exact original machine and blank-start link.
2. Prove the finite balance identity and the 2-adic expansion above in Lean.
3. Investigate whether the 2-adic expansion or a modular lift yields a uniform prefix-weight obstruction. A finite residue check or a long simulation is not an all-time proof.
4. Keep any simulations and finite congruence experiments in `im-results/`; promote only a genuine all-time theorem to `results/`.

No conclusion about Antihydra's halting status is currently established by this repository.
