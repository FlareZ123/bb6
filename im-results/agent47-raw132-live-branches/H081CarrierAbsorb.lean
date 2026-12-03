import H081CarrierDescent

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- All marked digits occur in the absorbed slots of the two-digit
reset contraction, rather than in slots that emit extra right runs. -/
inductive AbsorbFlags : List Bool → Prop
  | nil : AbsorbFlags []
  | one : AbsorbFlags [false]
  | pair (b : Bool) {F : List Bool} : AbsorbFlags F → AbsorbFlags (false::b::F)

theorem absorb_prepend_even (k : Nat) (F : List Bool) (hf : AbsorbFlags F) :
    AbsorbFlags (List.replicate (2*k) false ++ F) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,List.replicate_succ,List.replicate_succ]
    exact .pair false ih

theorem absorb_insert_stable (s : Nat) (F : List Bool) (hs : 2≤s) (ho : s%2=1)
    (hf : AbsorbFlags F) :
    AbsorbFlags (List.replicate (s-2) false ++ true::F) := by
  let k := (s-3)/2
  have he : s-2=2*k+1 := by omega
  rw [he,List.replicate_succ',List.append_assoc,List.singleton_append]
  exact absorb_prepend_even k (false::true::F) (.pair true hf)

/-- An all-absorbed positive word produces exactly two runs.
The bounds retain the number of paired contractions and possible
last unary digit, without needing to enumerate any marked word. -/
theorem absorb_fold_shape (F : List Bool) (hf : AbsorbFlags F) (a b : Nat) :
    ∃ A B, (positiveFold a [b] F).2=[A,B] ∧
      a+F.length/2≤A ∧ A≤a+2*(F.length/2) ∧
      B=b+3*(F.length/2+1+F.length%2) := by
  induction hf generalizing a b with
  | nil =>
    exact ⟨a,b+3,by simp [positiveFold,boostRuns],by simp,by simp,by simp⟩
  | one =>
    exact ⟨a,b+6,by simp [positiveFold,boostRuns],by simp,by simp,by simp⟩
  | @pair c F h ih =>
    obtain ⟨A,B,hR,hlo,hhi,hb⟩ := ih (a+flagDigit c) (b+3)
    have hc : 1≤flagDigit c ∧ flagDigit c≤2 := by cases c <;> decide
    refine ⟨A,B,?_,?_,?_,?_⟩
    · simpa only [positiveFold,boostRuns,Nat.mul_one] using hR
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega

/-- An arithmetic description of the stable carrier's contracting
subfamily whose eventual odd leading run is 3 modulo 4. -/
inductive StableAbsorbExit : Nat → Prop
  | done (C : Nat) : C%4=3 → StableAbsorbExit C
  | step (C : Nat) : 6<C → C%4=2 →
      StableAbsorbExit ((3*C+6)/4) → StableAbsorbExit C

/-- Entire arbitrarily deep families with C=6+4^k*u are captured
by one arithmetic criterion rather than by a bounded residue tree. -/
theorem stable_exit_power (k u : Nat) (hu : 0<u) (hmod : (3^k*u)%4=1) :
    StableAbsorbExit (6+4^k*u) := by
  induction k generalizing u with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at *
    exact .done _ (by omega)
  | succ k ih =>
    have hC : 6+4^(k+1)*u=6+4*(4^k*u) := by
      rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm (4^k) 4]
    have hU : 0<4^k*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
    apply StableAbsorbExit.step
    · rw [hC]; omega
    · rw [hC]; omega
    have hh : (3*(6+4^(k+1)*u)+6)/4=6+4^k*(3*u) := by
      rw [hC,Nat.mul_left_comm (4^k) 3]
      omega
    rw [hh]
    apply ih (3*u) (by omega)
    simpa only [Nat.pow_succ,Nat.mul_assoc] using hmod

/-- A stable carrier with absorbed marks and the specified scalar exit
returns to the full balanced-pair cone. This is an unbounded
non-enumerative closure of one family of hard marked-word branches. -/
theorem stable_absorb_balanced (C : Nat) (F : List Bool)
    (hx : StableAbsorbExit C) (hf : AbsorbFlags F) (hC : 4≤C)
    (hmass : 100≤4*C+12+2*F.length) :
    ∃ t A B, 0<t ∧ BalancedPair A B ∧
      LiveAt t (carrierState C .stable F) (sect [] 1 [A,B]) := by
  induction hx generalizing F with
  | done C hc =>
    let q := C/4
    let m := 3*C+5
    have hC' : C=4*q+3 := by omega
    have hm : m+1=3*C+6 := by omega
    have h1 := sect_odd_burst_three q m (F.map flagDigit) [6]
    rw [← hC',hm] at h1
    have h1' : LiveAt ((12*q+12+5*m)+pairCost m q+(9+6*(m+q)))
        (carrierState C .stable F) (sect ((m+q+2)::F.map flagDigit) 3 [6+3*(q+1)]) := by
      simpa only [carrierState,CarrierKind.d,CarrierKind.e,boostRuns] using h1
    obtain ⟨A,B,hR,hlo,hhi,hB⟩ := absorb_fold_shape F hf (m+q+2) (6+3*(q+1))
    obtain ⟨ht,h2⟩ := positiveFold_live (m+q+2) [6+3*(q+1)] F (by omega)
    rw [hR] at h2
    have hb : BalancedPair A B := by unfold BalancedPair; omega
    exact ⟨_,A,B,by omega,hb,live_join h1' h2⟩
  | step C h6 hc hx ih =>
    let s := C/2
    let G := List.replicate (s-2) false ++ true::F
    have hs : 2≤s := by omega
    have hs' : s%2=1 := by omega
    have hc' : C=2*s := by omega
    have he : (3*s+CarrierKind.stable.d/2)%2=0 := by simp [CarrierKind.d]; omega
    obtain ⟨t,ht,h1⟩ := carrier_contract s .stable F hs he
    have hh : (3*s+CarrierKind.stable.d/2)/2=(3*C+6)/4 := by simp [CarrierKind.d]; omega
    rw [← hc',hh] at h1
    have hG : AbsorbFlags G := absorb_insert_stable s F hs hs' hf
    have hmass' : 100≤4*((3*C+6)/4)+12+2*G.length := by
      simp only [G,List.length_append,List.length_replicate,List.length_cons]
      omega
    obtain ⟨u,A,B,hu,hbal,h2⟩ := ih G hG (by omega) hmass'
    exact ⟨t+u,A,B,by omega,hbal,live_join h1 h2⟩

#print axioms absorb_fold_shape
#print axioms stable_exit_power
#print axioms stable_absorb_balanced
end BB6Coverage.Agent47H081
