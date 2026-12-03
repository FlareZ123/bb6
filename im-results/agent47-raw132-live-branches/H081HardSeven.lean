import H081HardFifteen

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- Unary words are the initial absorbed-flag family. -/
theorem absorb_unary_flags (h : Nat) : AbsorbFlags (List.replicate h false) := by
  let k := h/2
  by_cases he : h%2=0
  · rw [show h=2*k by omega,← List.append_nil (List.replicate (2*k) false)]
    exact absorb_prepend_even k [] .nil
  · rw [show h=2*k+1 by omega,List.replicate_succ']
    exact absorb_prepend_even k [false] .one

/-- Odd-three exit works in every carrier kind, not only the stable kind.
The quantitative mass floor controls the same original balanced cone. -/
theorem carrier_absorb_odd_three (C : Nat) (K : CarrierKind) (F : List Bool)
    (hc : C%4=3) (hf : AbsorbFlags F)
    (hmass : 100≤4*C+K.d+K.e+2*F.length) :
    ∃ t A B, 0<t ∧ BalancedPair A B ∧
      LiveAt t (carrierState C K F) (sect [] 1 [A,B]) := by
  let q := C/4
  let m := 3*C+K.d-1
  have hC : C=4*q+3 := by omega
  have hm : m+1=3*C+K.d := by unfold m; omega
  have h1 := sect_odd_burst_three q m (F.map flagDigit) [K.e]
  rw [← hC,hm] at h1
  have h1' : LiveAt ((12*q+12+5*m)+pairCost m q+(9+6*(m+q)))
      (carrierState C K F) (sect ((m+q+2)::F.map flagDigit) 3 [K.e+3*(q+1)]) := by
    simpa only [carrierState,boostRuns] using h1
  obtain ⟨A,B,hR,hlo,hhi,hB⟩ := absorb_fold_shape F hf (m+q+2) (K.e+3*(q+1))
  obtain ⟨ht,h2⟩ := positiveFold_live (m+q+2) [K.e+3*(q+1)] F (by omega)
  rw [hR] at h2
  have hb : BalancedPair A B := by
    unfold BalancedPair
    cases K <;> simp only [CarrierKind.d,CarrierKind.e] at * <;> unfold m at * <;> omega
  exact ⟨_,A,B,by omega,hb,live_join h1' h2⟩

/-- Exact first contracting carrier reduction for every bottom-seven pair. -/
theorem bottom_seven_carrier (h q : Nat) (hq : 0<q) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 [2*h+2,16*q+7])
      (carrierState (3*q+2) .middle
        (List.replicate (2*q-1) false ++ true::List.replicate h false)) := by
  let F := List.replicate h false
  obtain ⟨t,ht,h1⟩ := pair_bottom_three_prefix h (4*q)
  rw [List.replicate_succ] at h1
  have h1' : LiveAt t (sect [] 1 [2*h+2,16*q+7])
      (carrierState (2*(2*q+1)) .small F) := by
    simpa only [carrierState,CarrierKind.d,CarrierKind.e,F,flags_unary,
      show 4*(4*q)=16*q by omega,show 4*q+2=2*(2*q+1) by omega] using h1
  obtain ⟨u,hu,h2⟩ := carrier_contract (2*q+1) .small F (by omega)
    (by simp only [CarrierKind.d]; omega)
  have he : (3*(2*q+1)+CarrierKind.small.d/2)/2=3*q+2 := by simp only [CarrierKind.d]; omega
  rw [he,show 2*q+1-2=2*q-1 by omega] at h2
  exact ⟨t+u,by omega,live_join h1' h2⟩

/-- The bottom 55 mod 64 sector reaches an odd-three middle carrier
with absorbed marks, giving a uniform balanced return. -/
theorem balanced_bottom_seven_absorb (n m : Nat) (hb : BalancedPair n m)
    (hn : n%2=0) (hm : m%64=55) : Affine.PairReturn n m := by
  let h := n/2-1
  let q := m/16
  let F := List.replicate (2*q-1) false ++ true::List.replicate h false
  have hq : q%4=3 := by omega
  have hn' : 2*h+2=n := by unfold BalancedPair at hb; omega
  have hm' : 16*q+7=m := by omega
  obtain ⟨t,ht,h1⟩ := bottom_seven_carrier h q (by omega)
  rw [hn',hm'] at h1
  have hf : AbsorbFlags F := by
    unfold F
    have h := absorb_insert_stable (2*q+1) (List.replicate h false)
      (by omega) (by omega) (absorb_unary_flags h)
    simpa only [show 2*q+1-2=2*q-1 by omega] using h
  have hc : (3*q+2)%4=3 := by omega
  have hmass : 100≤4*(3*q+2)+CarrierKind.middle.d+CarrierKind.middle.e+2*F.length := by
    simp only [CarrierKind.d,CarrierKind.e,F,List.length_append,List.length_cons,List.length_replicate]
    unfold BalancedPair at hb
    omega
  obtain ⟨u,A,B,hu,hb',h2⟩ := carrier_absorb_odd_three (3*q+2) .middle F hc hf hmass
  exact ⟨t+u,A,B,by omega,hb',live_join h1 h2⟩

#print axioms carrier_absorb_odd_three
#print axioms bottom_seven_carrier
#print axioms balanced_bottom_seven_absorb
end BB6Coverage.Agent47H081
