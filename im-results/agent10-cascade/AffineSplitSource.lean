import AffineSplitCore
import PeriodicReset
import SweepBitOutcome
import FirstInverseComplete

namespace BB6.Agent10.AffineSplit

def gate (k : Nat) : Nat := 8*2^k-(2*k+3)
def seam (k : Nat) : Nat := 16*2^k+2*k+5

private theorem gate_bound (k : Nat) : 2*k+3≤8*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem pow3_odd (a : Nat) : 3^a%2=1 := by
  induction a with
  | zero => decide
  | succ a ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem unified_bitOutcome (h u k a : Nat)
    (hlo : gate k<2*h+5) (hhi : 2*h+5<gate (k+1))
    (he : 2^(a+1)*(2*u+5)=3^a*(2*h+5+seam k)) :
    CascadeFastReturn.bitOutcome h=some u := by
  have hg := gate_bound k
  have hg' := gate_bound (k+1)
  unfold gate at hlo hhi
  rw [Nat.pow_succ] at hhi
  have hv : CascadePeriodic.Valid h k := by
    unfold CascadePeriodic.Valid
    omega
  have he' : CascadePeriodic.Unified h u k a := by
    refine ⟨hv,?_⟩
    unfold seam at he
    change 2^(a+1)*(2*u+5)=3^a*((2*h+5)+16*2^k+2*k+5)
    rw [show (2*h+5)+16*2^k+2*k+5=2*h+5+(16*2^k+2*k+5) by omega]
    exact he
  have hgram := (CascadePeriodic.grammar_iff_unified h u).mpr ⟨k,a,he'⟩
  have ho := CascadeResetInverse.reset_parent_sufficient h u hgram
  exact CascadeResetInverse.outcome_unique (CascadeFastReturn.bitOutcome_sound h) ho

theorem low_leaf_sound (h k xl m H : Nat)
    (hlo : gate k<2*h+5) (hhi : 2*h+5<gate (k+1))
    (hres : xl%2^m=(2*h+5)%2^m)
    (hH : 0<H) (hm : H<m)
    (hval : ((xl+seam k)%2^m)%2^(H+1)=2^H) :
    ∃ u, CascadeFastReturn.bitOutcome h=some u ∧
      2^H*(2*u+5)=3^(H-1)*(2*h+5+seam k) := by
  have hr : (xl+seam k)%2^m=(2*h+5+seam k)%2^m := by
    rw [Nat.add_mod xl,hres,←Nat.add_mod]
  rw [hr] at hval
  obtain ⟨d,hd,he⟩ := valuation_from_low (2*h+5) (seam k) H m hm hval
  have hp : 1≤2^k := Nat.one_le_pow _ _ (by decide)
  have hx : 26≤2*h+5+seam k := by unfold seam; omega
  let a := H-1
  let y := 3^a*d
  have hyodd : y%2=1 := by
    dsimp [y]
    rw [Nat.mul_mod,pow3_odd,hd]
  have h5 : 5≤y := by
    by_cases hsmall : H≤2
    · have hh : H=1 ∨ H=2 := by omega
      rcases hh with hh|hh
      · simp [hh] at he
        dsimp [y,a]
        simp [hh]
        omega
      · rw [hh] at he
        change 2*h+5+seam k=4*d at he
        dsimp [y,a]
        simp [hh]
        omega
    · have ha : 2≤a := by dsimp [a]; omega
      have hp : 9≤3^a := by
        have hh := Nat.pow_le_pow_right (by decide : 0<3) ha
        simpa using hh
      have hdpos : 1≤d := by omega
      dsimp [y]
      exact Nat.le_trans (by decide : 5≤9) (by simpa using Nat.mul_le_mul hp hdpos)
  let u := (y-5)/2
  have hu : 2*u+5=y := by dsimp [u]; omega
  have hpow : a+1=H := by dsimp [a]; omega
  have hrel : 2^H*(2*u+5)=3^a*(2*h+5+seam k) := by
    rw [hu,he]
    dsimp [y]
    ac_rfl
  refine ⟨u,?_,hrel⟩
  apply unified_bitOutcome h u k a hlo hhi
  rw [hpow]
  exact hrel

theorem interval_low_leaf (h k xl m H P l u : Nat)
    (hP : 0<P) (hx : Encl P k l u (2*h+5))
    (hlo : P*gate k<l*2^k) (hhi : u*2^k<P*gate (k+1))
    (hres : xl%2^m=(2*h+5)%2^m)
    (hH : 0<H) (hm : H<m)
    (hval : ((xl+seam k)%2^m)%2^(H+1)=2^H) :
    ∃ z, CascadeFastReturn.bitOutcome h=some z ∧
      2^H*(2*z+5)=3^(H-1)*(2*h+5+seam k) := by
  have hlow := gate_nonfatal P k l u (2*h+5) (gate k) hx hlo
  have hweak : P*gate k≤l*2^k := Nat.le_of_lt hlo
  have hband := gate_band P k l u (2*h+5) (gate k) (gate (k+1)) hP hx hweak hhi
  exact low_leaf_sound h k xl m H hlow hband.2 hres hH hm hval

#print axioms unified_bitOutcome
#print axioms low_leaf_sound
#print axioms interval_low_leaf
end BB6.Agent10.AffineSplit
