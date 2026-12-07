import H013ShadowMacro
import H013StairRoute
import H013SaturatedRank

namespace H013Separator
open H013Dyadic

/-- The delimiter-retaining control route is independent of the shadow. -/
theorem shadowFinish_control_independent (v : ExactControl) (ts : List ExtendedToken)
    (y z : Int) : (shadowFinish v ts y).1=(shadowFinish v ts z).1 := by
  cases ts with
  | nil => simp [shadowFinish_nil]
  | cons t ts =>
    rw [shadowFinish_step,shadowFinish_step]
    exact shadowFinish_control_independent _ _ _ _
termination_by v.project.embed.workFuel ts
decreasing_by exact exactStep_fuel v t ts

theorem shadowFinish_dormant_measure (q : RecoveryMode) (ts : List ExtendedToken)
    (v : NetView) (d : ActivationKind) (odd : Bool) (y : Int)
    (h : (shadowFinish (.stable q) ts y).1=.dormant v d odd) :
    v.tokens.length<ts.length ∧ tokenWidth v.tokens≤tokenWidth ts ∧
      0<v.size ∧ v.size≤2^(tokenWidth ts+1) := by
  have H := shadowFinish_project (.stable q) ts y
  rw [h] at H
  exact controlFinish_stable_dormant_bound q ts v odd H.symm

/-- A symbolic mixed-prefix summary. `carry` is the exact sum of
dormant local sizes added to the binary suffix; `stair` acts on the
signed main credit; `mode` is the stable mode after all such replays. -/
structure PrefixSummary where
  mode : RecoveryMode
  carry : Nat
  stair : Stair

/-- Compute the summary without inspecting the binary suffix, and
without knowing its length or any numerical main-register value.
Each dormant replay strictly shortens the mixed prefix. -/
def prefixSummary (q : RecoveryMode) (ts : List ExtendedToken) : PrefixSummary :=
  let f := needStair (.stable q) ts
  match h : (shadowFinish (.stable q) ts 0).1 with
  | .stable r => ⟨r,0,f⟩
  | .dormant v d odd =>
    let p := prefixSummary (if odd then .e else .c0) v.tokens.reverse
    ⟨p.mode,v.size+p.carry,f.comp ((dormantActivationStair v d odd).comp p.stair)⟩
termination_by ts.length
decreasing_by
  have H := shadowFinish_dormant_measure q ts v d odd 0 h
  simpa using H.1

theorem prefixSummary_stable {q : RecoveryMode} {ts : List ExtendedToken} {r : RecoveryMode}
    (h : (shadowFinish (.stable q) ts 0).1=.stable r) :
    prefixSummary q ts=⟨r,0,needStair (.stable q) ts⟩ := by
  rw [prefixSummary]
  split <;> simp_all

theorem prefixSummary_dormant {q : RecoveryMode} {ts : List ExtendedToken}
    {v : NetView} {d : ActivationKind} {odd : Bool}
    (h : (shadowFinish (.stable q) ts 0).1=.dormant v d odd) :
    prefixSummary q ts=
      let p := prefixSummary (if odd then .e else .c0) v.tokens.reverse
      ⟨p.mode,v.size+p.carry,(needStair (.stable q) ts).comp
        ((dormantActivationStair v d odd).comp p.stair)⟩ := by
  rw [prefixSummary]
  split <;> simp_all

theorem prefixSummary_exact (q : RecoveryMode) (ts : List ExtendedToken)
    (s n : Nat) (y : Int) (h : s+(prefixSummary q ts).carry<2^n) :
    shadowFinish (.stable q) (ts++aExceptionBits s n) y =
    shadowFinish (.stable (prefixSummary q ts).mode)
      (aExceptionBits (s+(prefixSummary q ts).carry) n)
      ((prefixSummary q ts).stair.maxInput y) := by
  rw [shadowFinish_append]
  have hc := shadowFinish_control_independent (.stable q) ts y 0
  have hy := shadowFinish_value (.stable q) ts y
  rw [hc,hy]
  cases he : (shadowFinish (.stable q) ts 0).1 with
  | stable r =>
    simp [prefixSummary_stable he]
  | dormant v d odd =>
    simp only [prefixSummary_dormant he] at h ⊢
    have H := shadowFinish_dormant_measure q ts v d odd 0 he
    rw [shadowFinish_dormant_add v d odd s n H.2.2.1 (by omega)]
    rw [prefixSummary_exact (if odd then .e else .c0) v.tokens.reverse (v.size+s) n _
      (by omega)]
    rw [Stair.maxInput_comp,Stair.maxInput_comp]
    congr 2 <;> omega
termination_by ts.length
decreasing_by
  have H := shadowFinish_dormant_measure q ts v d odd 0 he
  simpa using H.1

/-- A priori carry bound. Unlike this bound, the computed carry is
exact and independent of suffix length. -/
theorem prefixSummary_carry_bound (q : RecoveryMode) (ts : List ExtendedToken) :
    (prefixSummary q ts).carry≤ts.length*2^(tokenWidth ts+1) := by
  cases he : (shadowFinish (.stable q) ts 0).1 with
  | stable r => simp [prefixSummary_stable he]
  | dormant v d odd =>
    simp only [prefixSummary_dormant he]
    have H := shadowFinish_dormant_measure q ts v d odd 0 he
    have K := prefixSummary_carry_bound (if odd then .e else .c0) v.tokens.reverse
    rw [List.length_reverse,tokenWidth_reverse] at K
    have hpow : 2^(tokenWidth v.tokens+1)≤2^(tokenWidth ts+1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have H1 := Nat.mul_le_mul_left v.tokens.length hpow
    have H2 : (v.tokens.length+1)*2^(tokenWidth ts+1)≤ts.length*2^(tokenWidth ts+1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,Nat.one_mul] at H2
    omega
termination_by ts.length
decreasing_by
  have H := shadowFinish_dormant_measure q ts v d odd 0 he
  simpa using H.1

#print axioms prefixSummary_exact
#print axioms prefixSummary_carry_bound
end H013Separator
