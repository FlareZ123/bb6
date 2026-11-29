# H272: kernel-checked signed endpoint potential and cheaper source-intake target

**Mathematical result (local Lean 4.36.0-rc2; copied arithmetic model, not source closure).** For the pinned upstream H272 arithmetic relation, write S=a+b and P(S)=(S+40)^3. Every live step with clock correction r satisfies

    21*r <= 2*(P(S')-P(S)).

Every Reach derivation from an invariant state consequently satisfies the same inequality with the accumulated signed correction R and the endpoint potential difference. From the published halt-only endpoint A=1083197534374707740536733690 this gives ordinary primitive steps + final halt query + maximum blank delay <= 2^267. The result is conditional on endpoint reachability and the exact source clock equation, not an unconditional local Lean Cover. The proof does not need the exact rule-application count, modular cost sum, or the 707-job exact-count checker.

## Proof and provenance

The literal H272 table is `1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA`. The checked `H272Endpoint.lean` copies the arithmetic definitions `aStep`, `Reach`, and `inv` of [upstream Map.v](https://github.com/Yeyito777/bbchallenge-discoveries/blob/3b96086164e96262122e230006869938cc01b294/bb6-holdout/rocq/bb6-fast/base/theories/Map.v) (pinned revision 3b96086164e96262122e230006869938cc01b294). The model starts at (6,1), with even a>=6, b>=1. Every live step increases S by at least 3, preserves the invariant, and either increases S by at least 7 or has r<=0 (the doubling branch).

For non-doubling branches, b<=a+2. The inequalities
- 4bS <= 2S^2+4S, from (a+2-b)S>=0;
- 2a^2+6b^2 <= 2S^2+8b, from (a+2-b)b>=0;
- 8a^2 <= 2S^2 when b=a+1

give the uniform signed upper bound r<=2S^2+100S+774<=2(S+40)^2. All other linear and constant terms are handled directly by the exact branch equations (including b=1, b=3). Negative r requires no absolute-value bound. For x=S+40, y=S'+40 and d>=0 with y>=x+d, the identity

    y^3-x^3-3d*x^2
      = (y-x-d)*(y^2+yx+x^2)+d*(y-x)*(y+2x)

has nonnegative right side. For positive r take d=7; otherwise d=0. This proves the single-step signed potential inequality, and induction telescopes it without any explicit count. Agent32 independently proposed the absolute-value cubic potential with 2^270 in [their dossier](../agent32-h272-endpoint-bound/README.md); the signed argument and stronger constant here extend rather than replace that useful general approach.

## Source application

The upstream [proof/Final.v](https://github.com/Yeyito777/bbchallenge-discoveries/blob/3b96086164e96262122e230006869938cc01b294/bb6-holdout/rocq/bb6-fast/proof/Final.v) has theorem `orbit : Rch 6 1 (val Cuts.a_halt) (val Cuts.a_halt + 3)`, where Rch is existential Reach with count and correction. [Cuts.v](https://github.com/Yeyito777/bbchallenge-discoveries/blob/3b96086164e96262122e230006869938cc01b294/bb6-holdout/rocq/bb6-fast/proof/Cuts.v) gives the exact endpoint limbs 117440511, 9223372036854775802; with base 2^63 these decode to A above. Map.v `halts_of_Reach` proves the raw ordinary-clock identity

    6*st = 6*35 + 2*(A*A-36) + R + 6*(A*A+7*A+41).

Agent30's [H272WeightedLeaf](../agent30-h272-exact-count/H272WeightedLeaf.lean) supplies the exact one-halt leaf interpretation, with maximum prefix delay 1. Hence the appropriate local premise for the leaf consumer is `exists k, HaltsAfter h272 k AND k+2<=2^267` (or a larger bound well below the champion). No exact count assumption is necessary for the desired maximality proof.

The arithmetic `endpoint_bound_sharp` checks this consequence for every n,r,st satisfying the displayed conditions. It is not a theorem importing Rocq or original Lean machine semantics. The upstream halt-only proof still has the reported native-compilation and primitive-library trust assumptions; no new native replay or cross-assistant transfer was performed. The halting-only checker still needs either a standard-axiom Lean port or an explicitly approved interoperability trust boundary. See Agent32's existing bounded-leaf consumer and semantic correspondence; do not create duplicate exact-count workflows. The 2^267 bound is intentionally conservative.

## Reproduction

Run `lean H272Endpoint.lean` under Lean 4.36.0-rc2. Local compilation succeeded on the exact Git blob e45dcc45d5b3fe462326b3a5eaa218c5070dafd1; every printed theorem depends only on a subset of propext, Classical.choice, Quot.sound. The file retains the simpler 2^272 count-based proof as a diagnostic independent check, but the 2^267 signed potential is the stronger endpoint-only theorem. No sorryAx/native_decide. Local standalone model check, no CI or original-source Lean acceptance claimed.

Next meaningful edge: use the existing Agent32 halt-only intake lane and authenticate the bounded source halting premise at the actual Raw133 leaf. No further bound optimization is needed given the 2^2600 champion comparison. No H272 local unconditional Cover, Raw133 parent closure, or Canonical37 decrement is claimed.
