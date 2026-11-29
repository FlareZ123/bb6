# Signed #429 constant-run obstruction

This is an intermediate formalization of the constant even F-run obstruction developed in
[Agent 22's signed-drift dossier](../agent22-429-signed-drift/ConstantRunObstruction.md).

## Contents

- **ConstantRunBase.lean**: affine contraction/divisibility lemmas, exact E/S shift algebra,
  the elementary exponential bound, and a quantitative bound for a nonzero affine defect.
- **ConstantRunSame.lean**: rules out an infinite run with fixed pair kind when m is 2 mod 4.
- **ConstantRunSwitch.lean**: handles m = 0, the alternating E/S case for m at least 4 divisible
  by four, and combines the cases into no_constant_run_length.
- **PeriodTwoModThree.lean**: generic affine mod-three impossibility lemma.
- **ConstantRunObstruction.lean**: import entry point.

## Main theorem

BB429ConstantRun.no_constant_run_length assumes an even fixed run length m, the exact
macro-defect recurrence

    2^(m+2) H_(n+1) = H_n + A_(K_n)(m)

with

    A_E(m) = (3m+2) 2^(m+2) + 8
    A_S(m) = (3m-6) 2^(m+2) + 20

and the pair-kind transition rule obtained from the endpoint parity table:

- m = 2 mod 4: the pair kind stays fixed;
- m = 0 mod 4: the pair kind alternates.

Under the signed safety condition H_n >= 2 and H_n != 4, no such infinite macro-path exists.
The proof uses an affine defect whose value must be divisible by every power of a multiplier
at least two, forcing it to vanish; the explicit E/S remainders then contradict divisibility.
The m = 0 case is handled separately using the exceptional safe-state exclusions.

The reusable theorem affine_run_bound gives a quantitative statement: if
M H_(n+1) = H_n + A and the initial defect (M-1)H_0-A is nonzero, then

    |M|^n <= |(M-1)H_0-A|.

## Verification and limitations

Compiled locally with Lean 4.36.0-rc2. The printed axiom profiles for affine_run_bound and
no_constant_run_length are [propext, Quot.sound]; neither depends on sorryAx nor native_decide.

This dossier formalizes the arithmetic core under the stated recurrence and parity hypotheses.
It does not yet import Branch13_15.lean to derive those hypotheses from every original macro
transition, and it does not rule out variable or periodic sequences of run lengths. In particular,
"no eventually constant run length" does not imply that infinitely many distinct run lengths
occur: a nonconstant sequence taking only two values remains a possible case.

## Reproduction

From the repository root, with Lean 4.36.0-rc2 installed:

    export LEAN_PATH="im-results/agent33-429-constant-run"
    p=im-results/agent33-429-constant-run
    lean -o "$p/ConstantRunBase.olean" "$p/ConstantRunBase.lean"
    lean -o "$p/ConstantRunSame.olean" "$p/ConstantRunSame.lean"
    lean -o "$p/ConstantRunSwitch.olean" "$p/ConstantRunSwitch.lean"
    lean -o "$p/PeriodTwoModThree.olean" "$p/PeriodTwoModThree.lean"
    lean "$p/ConstantRunObstruction.lean"


## Period-two research lead

The additional module PeriodTwoModThree.lean formalizes a generic obstruction:
if an integer sequence satisfies P*D_(n+1)=D_n+C for all n, P>=2, P=1 mod 3,
and C is nonzero mod 3, no such infinite sequence exists. This is the arithmetic
core of the period-two macro-path argument sent to Agent22. Applying it to the
actual two-block map still requires checking the source normalization and proving
that its constant C is nonzero mod 3 when both repeated run lengths are 2 mod 4.
That application is a research lead, not yet a theorem of this dossier.
