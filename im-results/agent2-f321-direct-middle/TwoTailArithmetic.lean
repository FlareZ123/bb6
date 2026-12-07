import AlternatingPhase
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 150000
namespace BB6.Agent2F321AlternatingBudget
open BB6.Agent2F321Monotone

theorem two_tail_mod8 {k A c T e h r : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r 2) :
    (3*A+3*(c+3+h)+42*k+44+14+42*r)%8=0 := by
  obtain ⟨Q,hQ⟩ := denominator_balance ht hs
  have hr : 0<r := hs.2.2.1
  have hd : denom r 2%8=5 := by
    unfold denom
    have hpos : 1≤4^r := Nat.pow_pos (by decide)
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1≤r by omega)
    rw [hj,Nat.pow_add,show (4:Nat)^1=4 by decide ]
    have hp : 1≤4^j := Nat.pow_pos (by decide)
    omega
  have hm : 2^M k%8=0 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 3≤M k by unfold M; omega)
    rw [hj,Nat.pow_add,show (2:Nat)^3=8 by decide]
    omega
  have hd7 : (7*denom r 2)%8=3 := by omega
  have ha : (7*denom r 2*A)%8=(3*A)%8 := by
    rw [Nat.mul_mod,hd7]
    omega
  have hh : (7*denom r 2*(c+3+h))%8=(3*(c+3+h))%8 := by
    rw [Nat.mul_mod,hd7]
    omega
  have hP : (2^M k*Q)%8=0 := by
    rw [Nat.mul_mod,hm,Nat.zero_mul]
  unfold congrLow at hQ
  rw [show (2:Nat)^2=4 by decide] at hQ
  omega

#print axioms two_tail_mod8
end BB6.Agent2F321AlternatingBudget
