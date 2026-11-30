import MovingTargetVirtualExact
import Lean.Elab.Tactic.Omega

namespace BB6.Agent2VirtualRay
open BB6.Agent31F321MovingTarget

/-- Exact affine parameter rays for symbolic virtual inverse enumeration. -/
structure Ray where
  r : Nat
  stride : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
deriving Repr

def param (R : Ray) (t : Nat) := R.r+R.stride*t
def x (R : Ray) (t : Nat) := R.a+R.b*t
def y (R : Ray) (t : Nat) := R.c+R.d*t

def initial (lo : Nat) : Ray := ⟨lo,1,42*lo+44,42,126*lo+146,126⟩

def hmod (p : Nat) := if p%2=0 then 2 else 4
def fmod (p : Nat) := if p%2=0 then 8 else 4

/-- Including the output phase in the H guard is exact under sum parity. -/
theorem high_guard {p u v : Nat} (hs : (u+v)%2=p%2) :
    (v%2=0 ∧ VPhase (u+v/2+7) (v/2)) ↔ v%hmod p=0 := by
  unfold VPhase hmod
  split <;> omega

theorem far_guard {p u v : Nat} (hs : (u+v)%2=p%2) :
    (u%4=0 ∧ VPhase (u/4) (v+3*(u/4)+42)) ↔ u%fmod p=0 := by
  unfold VPhase fmod
  split <;> omega

theorem high_parity {p u v : Nat} (hs : (u+v)%2=p%2) (hv : v%2=0) :
    (u+v/2+7+v/2)%2=(p+1)%2 := by omega

theorem far_parity {p u v : Nat} (hs : (u+v)%2=p%2) (hu : u%4=0) :
    (u/4+(v+3*(u/4)+42))%2=(p+2)%2 := by omega

/-- A period of a linear congruence modulo 2, 4 or 8. -/
def period (b m : Nat) : Nat :=
  if b%m=0 then 1 else if (b*2)%m=0 then 2 else if (b*4)%m=0 then 4 else 8

theorem period_pos (b m : Nat) : 0<period b m := by
  unfold period
  split
  · decide
  · split
    · decide
    · split <;> decide

theorem period_mod (b m : Nat) (hm : m=2 ∨ m=4 ∨ m=8) :
    (b*period b m)%m=0 := by
  unfold period
  split
  · simpa
  · split
    · assumption
    · split
      · assumption
      · rcases hm with h | h | h <;> subst m <;> omega

theorem hmod_cases (p : Nat) : hmod p=2 ∨ hmod p=4 ∨ hmod p=8 := by
  unfold hmod
  split <;> decide
theorem fmod_cases (p : Nat) : fmod p=2 ∨ fmod p=4 ∨ fmod p=8 := by
  unfold fmod
  split <;> decide

theorem split_value (a b t q : Nat) :
    a+b*t=a+b*(t%q)+b*q*(t/q) := by
  calc
    a+b*t = a+b*(t%q+q*(t/q)) := by rw [Nat.mod_add_div]
    _ = a+b*(t%q)+b*q*(t/q) := by
      rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem split_residue (a b t q m : Nat) (h : (b*q)%m=0) :
    (a+b*t)%m=(a+b*(t%q))%m := by
  rw [split_value a b t q, Nat.add_mod]
  have h' : (b*q*(t/q))%m=0 := by
    rw [Nat.mul_mod, h]
    simp
  rw [h', Nat.add_zero, Nat.mod_mod]

theorem split_div2 (a b t q : Nat) (h : (b*q)%2=0) :
    (a+b*t)/2=(a+b*(t%q))/2+(b*q/2)*(t/q) := by
  have he : b*q=2*(b*q/2) := by omega
  have hm : b*q*(t/q)=2*((b*q/2)*(t/q)) := by
    calc
      b*q*(t/q) = (2*(b*q/2))*(t/q) := congrArg (fun z => z*(t/q)) he
      _ = _ := Nat.mul_assoc _ _ _
  rw [split_value a b t q, hm]
  omega

theorem split_div4 (a b t q : Nat) (h : (b*q)%4=0) :
    (a+b*t)/4=(a+b*(t%q))/4+(b*q/4)*(t/q) := by
  have he : b*q=4*(b*q/4) := by omega
  have hm : b*q*(t/q)=4*((b*q/4)*(t/q)) := by
    calc
      b*q*(t/q) = (4*(b*q/4))*(t/q) := congrArg (fun z => z*(t/q)) he
      _ = _ := Nat.mul_assoc _ _ _
  rw [split_value a b t q, hm]
  omega

def highRay (R : Ray) (j q : Nat) : Ray :=
  ⟨R.r+R.stride*j,R.stride*q,
   R.a+R.b*j+(R.c+R.d*j)/2+7,R.b*q+R.d*q/2,
   (R.c+R.d*j)/2,R.d*q/2⟩

def farRay (R : Ray) (j q : Nat) : Ray :=
  ⟨R.r+R.stride*j,R.stride*q,
   (R.a+R.b*j)/4,R.b*q/4,
   R.c+R.d*j+3*((R.a+R.b*j)/4)+42,R.d*q+3*(R.b*q/4)⟩

theorem high_at (R : Ray) (t q : Nat) (h : (R.d*q)%2=0) :
    param (highRay R (t%q) q) (t/q)=param R t ∧
    x (highRay R (t%q) q) (t/q)=x R t+y R t/2+7 ∧
    y (highRay R (t%q) q) (t/q)=y R t/2 := by
  constructor
  · exact (split_value R.r R.stride t q).symm
  constructor
  · have hx := split_value R.a R.b t q
    have hy := split_div2 R.c R.d t q h
    simp only [x,y,highRay,Nat.add_mul]
    omega
  · exact (split_div2 R.c R.d t q h).symm

theorem far_at (R : Ray) (t q : Nat) (h : (R.b*q)%4=0) :
    param (farRay R (t%q) q) (t/q)=param R t ∧
    x (farRay R (t%q) q) (t/q)=x R t/4 ∧
    y (farRay R (t%q) q) (t/q)=y R t+3*(x R t/4)+42 := by
  constructor
  · exact (split_value R.r R.stride t q).symm
  constructor
  · exact (split_div4 R.a R.b t q h).symm
  · have hx := split_div4 R.a R.b t q h
    have hy := split_value R.c R.d t q
    simp only [x,y,farRay,Nat.add_mul]
    rw [show 3*(R.b*q/4)*(t/q)=3*((R.b*q/4)*(t/q)) by rw [Nat.mul_assoc]]
    omega

#print axioms high_guard
#print axioms far_guard
#print axioms period_mod
#print axioms split_residue
#print axioms high_at
#print axioms far_at

end BB6.Agent2VirtualRay
