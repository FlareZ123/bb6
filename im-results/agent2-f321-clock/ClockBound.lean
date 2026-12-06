import ClockHigh
import Lean.Elab.Tactic.Omega

namespace BB6.Agent2F321Clock
set_option maxHeartbeats 0

def rank (a d : Nat) := a+d+5
def cube (x : Nat) := x*x*x

theorem cube_mono {x y : Nat} (h : x≤y) : cube x≤cube y :=
  Nat.mul_le_mul (Nat.mul_le_mul h h) h

theorem cube_succ (x : Nat) : cube (x+1)=cube x+3*x*x+3*x+1 := by
  unfold cube
  grind

theorem cube_add (x k : Nat) :
    cube (x+k)=cube x+3*k*x*x+3*k*k*x+k*k*k := by
  unfold cube
  grind

theorem high_budget (r d : Nat) :
    cube (rank (r+d+2) d)+2*highCost d ≤ cube (rank r (2*d+3)) := by
  have hr : rank r (2*d+3)=rank (r+d+2) d+1 := by unfold rank; omega
  rw [hr,cube_succ]
  let x := rank (r+d+2) d
  change cube x+2*highCost d≤cube x+3*x*x+3*x+1
  have hx : 2*d+7≤x := by unfold x rank; omega
  have hsq := Nat.mul_le_mul hx hx
  have he : (2*d+7)*(2*d+7)=4*(d*d)+28*d+49 := by grind
  rw [he] at hsq
  unfold highCost
  have he2 : 3*x*x=3*(x*x) := by grind
  have he3 : 6*d*d=6*(d*d) := by grind
  rw [he2,he3] at *
  omega

theorem halt_budget (d : Nat) :
    cube (rank (d+1) d)+2*(haltCost d+1)≤cube (rank (d+1) d+1) := by
  rw [cube_succ]
  let x := rank (d+1) d
  change cube x+2*(haltCost d+1)≤cube x+3*x*x+3*x+1
  have hx : x=2*d+6 := by unfold x rank; omega
  rw [hx]
  unfold haltCost
  grind

theorem equal_budget (a : Nat) :
    cube (rank a a)+2*equalCost a≤cube (rank (2*a+4) 1) := by
  have hr : rank (2*a+4) 1=rank a a+5 := by unfold rank; omega
  rw [hr,cube_add]
  unfold rank equalCost
  grind

theorem far_budget (a d : Nat) (hd : 3*a+1≤d) :
    cube (rank a d)+2*farCost a d≤cube (rank (4*a+6) (d-3*a)) := by
  have hr : rank (4*a+6) (d-3*a)=rank a d+6 := by unfold rank; omega
  rw [hr,cube_add]
  let x := rank a d
  change cube x+2*farCost a d≤cube x+3*6*x*x+3*6*6*x+6*6*6
  have hx : 4*a+6≤x := by unfold x rank; omega
  have hy : a+d+5=x := rfl
  have hs := Nat.mul_le_mul hx hx
  have he : (4*a+6)*(4*a+6)=16*a*a+48*a+36 := by grind
  rw [he] at hs
  unfold farCost
  have h1 : 16*a*a=16*(a*a) := by grind
  have h2 : 30*a*a=30*(a*a) := by grind
  have h3 : 3*6*x*x=18*(x*x) := by grind
  rw [h1] at hs
  rw [h2,h3]
  omega

theorem middle_budget (a d : Nat) (ha : a<d) (hd : d<3*a+1) :
    cube (rank a d)+2*middleCost a d≤
    cube (rank (4*a+6) (if (d-a)%2=0 then 2 else 1)) := by
  let x := rank a d
  let r := 3*a+1-d
  have hx : 2*a+6≤x := by unfold x rank; omega
  have hr : r≤2*a := by unfold r; omega
  have hh : x+7≤rank (4*a+6) (if (d-a)%2=0 then 2 else 1) := by
    unfold x rank
    split <;> omega
  apply Nat.le_trans _ (cube_mono hh)
  rw [cube_add]
  change cube x+2*(30*a*a+126*a+6*d+198+2*(r/2)+8*(r%2))≤cube x+3*7*x*x+3*7*7*x+7*7*7
  have hs := Nat.mul_le_mul hx hx
  have he : (2*a+6)*(2*a+6)=4*a*a+24*a+36 := by grind
  rw [he] at hs
  have h1 : 4*a*a=4*(a*a) := by grind
  have h2 : 30*a*a=30*(a*a) := by grind
  have h3 : 3*7*x*x=21*(x*x) := by grind
  rw [h1] at hs
  rw [h2,h3]
  omega

#print axioms high_budget
#print axioms halt_budget
#print axioms equal_budget
#print axioms far_budget
#print axioms middle_budget
end BB6.Agent2F321Clock
