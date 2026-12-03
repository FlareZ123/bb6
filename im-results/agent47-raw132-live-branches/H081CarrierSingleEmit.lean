import H081CarrierAbsorb
import H081HardSixEven

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- Absorbed pairs modify only the head of the existing right stack. -/
theorem absorb_fold_tail (F : List Bool) (hf : AbsorbFlags F) (a b : Nat) (R : List Nat) :
    ∃ A B, (positiveFold a (b::R) F).2=A::B::R ∧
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

/-- Exactly one nonterminal emitted mark, after p absorbed pairs and
before q absorbed pairs and an optional final unary digit r. -/
inductive SingleEmit : List Bool → Nat → Nat → Nat → Prop
  | emit (c : Bool) {F : List Bool} (hf : AbsorbFlags F) :
      SingleEmit (true::c::F) 0 (F.length/2) (F.length%2)
  | pair (c : Bool) {F : List Bool} {p q r : Nat} :
      SingleEmit F p q r → SingleEmit (false::c::F) (p+1) q r

theorem single_emit_shape (F : List Bool) (p q r : Nat) (hf : SingleEmit F p q r)
    (a b : Nat) :
    ∃ A B D, (positiveFold a [b] F).2=[A,B,D] ∧
      1+q≤A ∧ A≤2+2*q ∧
      a+p+3*(q+1+r)≤B ∧ B≤a+2*p+3*(q+1+r) ∧
      D=b+3*(p+1) ∧ F.length=2*(p+q+1)+r ∧ r≤1 := by
  induction hf generalizing a b with
  | @emit c F hf =>
    obtain ⟨A,B,hR,hlo,hhi,hB⟩ := absorb_fold_tail F hf (flagDigit c) a [b+3]
    have hc : 1≤flagDigit c ∧ flagDigit c≤2 := by cases c <;> decide
    refine ⟨A,B,b+3,?_,by omega,by omega,by omega,by omega,by omega,?_,by omega⟩
    · simpa only [positiveFold,boostRuns,Nat.mul_one] using hR
    · simp only [List.length_cons]; omega
  | @pair c F p q r hf ih =>
    obtain ⟨A,B,D,hR,hlo,hhi,hBlo,hBhi,hD,hL,hr⟩ := ih (a+flagDigit c) (b+3)
    have hc : 1≤flagDigit c ∧ flagDigit c≤2 := by cases c <;> decide
    refine ⟨A,B,D,?_,hlo,hhi,by omega,by omega,by omega,?_,hr⟩
    · simpa only [positiveFold,boostRuns,Nat.mul_one] using hR
    · simp only [List.length_cons]; omega

theorem single_emit_prepend_even (k : Nat) (F : List Bool) (p q r : Nat)
    (hf : SingleEmit F p q r) :
    SingleEmit (List.replicate (2*k) false ++ F) (p+k) q r := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,List.replicate_succ,List.replicate_succ]
    exact .pair false ih

theorem single_emit_insert_stable (s : Nat) (F : List Bool) (p q r : Nat)
    (hs : 2≤s) (ho : s%2=1) (hf : SingleEmit F p q r) :
    SingleEmit (List.replicate (s-2) false ++ true::F) (p+(s-1)/2) q r := by
  let k := (s-3)/2
  have he : s-2=2*k+1 := by omega
  rw [he,List.replicate_succ',List.append_assoc,List.singleton_append]
  have h := single_emit_prepend_even k (false::true::F) (p+1) q r (.pair true hf)
  simpa only [show p+1+k=p+(s-1)/2 by omega] using h

/-- The difficult single-emission exit may be reduced by the generic
triple rules. Both candidate outputs preserve the balanced cone. -/
theorem stable_single_emit_exit (C : Nat) (F : List Bool) (p q r : Nat)
    (hf : SingleEmit F p q r) (hc : C%4=3) (hC : 4≤C)
    (hmass : 100≤4*C+12+2*F.length) :
    ∃ t A B D, 0<t ∧ LiveAt t (carrierState C .stable F) (sect [] 1 [A,B,D]) ∧
      ((A%2=1 ∨ B%4=1) →
        ∃ u a b, 0<u ∧ BalancedPair a b ∧ LiveAt u (sect [] 1 [A,B,D]) (sect [] 1 [a,b])) := by
  let k := C/4
  let m := 3*C+5
  have hC' : C=4*k+3 := by omega
  have hm : m+1=3*C+6 := by omega
  have h1 := sect_odd_burst_three k m (F.map flagDigit) [6]
  rw [← hC',hm] at h1
  have h1' : LiveAt ((12*k+12+5*m)+pairCost m k+(9+6*(m+k)))
      (carrierState C .stable F) (sect ((m+k+2)::F.map flagDigit) 3 [6+3*(k+1)]) := by
    simpa only [carrierState,CarrierKind.d,CarrierKind.e,boostRuns] using h1
  obtain ⟨A,B,D,hR,hlo,hhi,hBlo,hBhi,hD,hL,hr⟩ :=
    single_emit_shape F p q r hf (m+k+2) (6+3*(k+1))
  obtain ⟨ht,h2⟩ := positiveFold_live (m+k+2) [6+3*(k+1)] F (by omega)
  rw [hR] at h2
  refine ⟨_,A,B,D,by omega,live_join h1' h2,?_⟩
  intro h
  by_cases hA : A%2=1
  · obtain ⟨u,hu,hl⟩ := triple_odd_return_general A B D hA (by omega)
    have hb : BalancedPair (B-1+A/4+(if A%4=3 then 1 else 0)) (D+3*(A/4+2)) := by
      unfold BalancedPair
      split <;> omega
    exact ⟨u,_,_,hu,hb,hl⟩
  · have hB : B%4=1 := h.resolve_left hA
    obtain ⟨u,hu,hl⟩ := triple_even_one_return A B D (by omega) (by omega) hB (by omega)
    have hb : BalancedPair (D-1+B/4+A/4) (3*(B/4+A/4+2+A%4/2)) := by
      unfold BalancedPair
      omega
    exact ⟨u,_,_,hu,hb,hl⟩

#print axioms single_emit_shape
#print axioms single_emit_insert_stable
#print axioms stable_single_emit_exit
end BB6Coverage.Agent47H081
