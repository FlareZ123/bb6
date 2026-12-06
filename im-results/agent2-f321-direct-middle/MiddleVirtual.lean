import FrontierWindow
import VirtualPeriod
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0
namespace BB6.Agent2F321DirectMiddleVirtual
open BB6.Agent2F321DirectMiddleCompressed
open BB6.Agent2F321DirectMiddleEntry
open BB6.Agent31F321Density

/-- Arbitrary Middle producer: choose the second low coordinate modulo a
    common dyadic power. No hypothesis on the offset from Far is needed. -/
theorem middle_virtual_window {s : Small} {A a d n : Nat}
    (hr : Rep s A) (hA : A=4*(a+2)) (hroot : Root a d)
    (hp : n+4≤s.p) (ha : 2^(n+3)≤a+2) (had : a<d) :
    accepts n (s.low/4) (2^(n+2)-7*(d+3)%2^(n+2)) := by
  obtain ⟨X,Y,hX,hY⟩ := farSmall_virtual_seed hr (by omega)
    (Or.inl rfl : 1=1∨1=2) hA
  have he : 2^(s.p-2)=2^(n+2)*2^(s.p-2-(n+2)) := by
    rw [←Nat.pow_add]
    congr 1 <;> omega
  rw [he,Nat.mul_assoc] at hX
  have hy : 7*(d+3)+(2^(n+2)-7*(d+3)%2^(n+2))=
      2^(n+2)*(7*(d+3)/2^(n+2)+1) := by
    rw [Nat.mul_add (2^(n+2)) _ 1,Nat.mul_one]
    have hm := Nat.mod_add_div (7*(d+3)) (2^(n+2))
    have hr := Nat.mod_lt (7*(d+3)) (Nat.two_pow_pos (n+2))
    omega
  exact root_virtual_window hroot ⟨_,_,hX,hy⟩ (by omega) ha (by omega)

/-- A large small-second source state must have one of exactly the three
    types of producers; High cannot output second counter 1 or 2. -/
theorem small_output_producers {A c : Nat} (hr : Root A c)
    (ha : 1<A) (hc : c=1∨c=2) :
    (∃ a, Root a a ∧ A=2*a+4 ∧ c=1) ∨
    (∃ a, Root a (3*a+c) ∧ A=4*a+6) ∨
    (∃ a d, Root a d ∧ A=4*a+6 ∧ a<d ∧ d<3*a+1 ∧ (d-a)%2=2-c) := by
  cases hr with
  | seed => omega
  | @step a d _ _ hr hm =>
    cases hm with
    | high hg => omega
    | equal => exact Or.inl ⟨_,hr,rfl,rfl⟩
    | far h1 h2 =>
      right; left
      have hh : 3*a+(d-3*a)=d := by omega
      exact ⟨a,by rw [hh]; exact hr,rfl⟩
    | middleEven h1 h2 hp =>
      exact Or.inr (Or.inr ⟨_,_,hr,rfl,by omega,by omega,by omega⟩)
    | middleOdd h1 h2 hp =>
      exact Or.inr (Or.inr ⟨_,_,hr,rfl,by omega,by omega,by omega⟩)

#print axioms middle_virtual_window
#print axioms small_output_producers
end BB6.Agent2F321DirectMiddleVirtual
