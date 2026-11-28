import F067Phase2Closed

namespace BB6.Agent3F067Phase3Affine
open F067Cost
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

structure Form where
  g : Nat
  h : Nat
  d : Nat
  e : Nat
  c : Nat
  deriving Repr, DecidableEq

def Form.eval (f : Form) (a : Summary) : Nat :=
  f.g*a.g+f.h*a.h+f.d*a.d+f.e*a.e+f.c

def prependSummary (k : Nat) (a : Summary) : Summary :=
  ⟨28*k+390+4*a.g+6*a.d,5*k+136+a.g+a.h+a.e,
    56+16*a.d,10+4*a.d+4*a.e⟩

def prependMany : List Nat → Summary → Summary
  | [],a => a
  | k::ks,a => prependSummary k (prependMany ks a)

def tickSummary (a : Summary) : Summary := ⟨a.g+a.d,a.h+a.e,a.d,a.e⟩

def pullPrepend (k : Nat) (f : Form) : Form :=
  ⟨4*f.g+f.h,f.h,6*f.g+16*f.d+4*f.e,f.h+4*f.e,
    f.c+(28*k+390)*f.g+(5*k+136)*f.h+56*f.d+10*f.e⟩

def pullMany : List Nat → Form → Form
  | [], f => f
  | k::ks,f => pullMany ks (pullPrepend k f)

def pullTickStep (c : Nat) (f : Form) : Form :=
  ⟨f.g+1,f.h,f.d+f.g,f.e+f.h,f.c+c⟩

def haltForm (c : Nat) : Form := ⟨0,1,0,0,c⟩

theorem pullPrepend_correct (k : Nat) (f : Form) (a : Summary) :
    (pullPrepend k f).eval a = f.eval (prependSummary k a) := by
  simp only [pullPrepend,Form.eval,prependSummary,Nat.add_mul,Nat.mul_add]
  simp only [Nat.mul_comm, Nat.mul_left_comm]
  omega

theorem pullMany_correct (ks : List Nat) (f : Form) (a : Summary) :
    (pullMany ks f).eval a = f.eval (prependMany ks a) := by
  induction ks generalizing f with
  | nil => rfl
  | cons k ks ih =>
    simp only [pullMany,prependMany,ih,pullPrepend_correct]

theorem pullTickStep_correct (c : Nat) (f : Form) (a : Summary) :
    (pullTickStep c f).eval a = c+a.g+f.eval (tickSummary a) := by
  simp only [pullTickStep,Form.eval,tickSummary,Nat.add_mul,Nat.mul_add,Nat.one_mul]
  omega

theorem haltForm_correct (c : Nat) (a : Summary) :
    (haltForm c).eval a = c+a.h := by
  simp [haltForm,Form.eval,Nat.add_comm]

#print axioms pullMany_correct
#print axioms pullTickStep_correct
end BB6.Agent3F067Phase3Affine
