import SweepPumping
import Lean.Elab.Tactic.Omega

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent40Raw34RecursiveCarry
open BB6Coverage BB6Coverage.Agent31Pump

/-- e selects E (true) or F (false); c is C1's write bit and w is D1's.
The four remaining table slots are holes. -/
def target (e : Bool) : Fin 6 := if e then 4 else 5

def p (e c w : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true  => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true  => some (some ⟨c,true,2⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true  => some (some ⟨w,false,target e⟩)
  | 4,false => if e then some (some ⟨false,false,1⟩) else none
  | 5,false => if e then none else some (some ⟨false,false,1⟩)
  | _,_ => none

/-- Carry to the first zero, then rewrite the traversed ones with c. -/
def bump (c : Bool) : List Bool → List Bool
  | [] => [true]
  | false::xs => true::xs
  | true::xs => c::bump c xs

def carryCost : List Bool → Nat
  | [] => 1
  | false::_ => 1
  | true::xs => 1 + carryCost xs + 1

def initialOnes : List Bool → Nat
  | [] => 0
  | false::_ => 0
  | true::xs => initialOnes xs + 1

theorem carryCost_exact (xs : List Bool) : carryCost xs = 2*initialOnes xs+1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp only [carryCost,initialOnes,ih] <;> omega

/-- Arbitrary untouched right tail and arbitrary finite left word. Recursive
    descent consumes a 1 using B1 and returns using C1. -/
theorem carry (e c w : Bool) (xs R : List Bool) :
    run0 (p e c w) (carryCost xs) ⟨1,xs,R⟩ =
      some ⟨2,R.headD false::bump c xs,R.tail⟩ := by
  induction xs generalizing R with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => rfl
    | true =>
      have h1 : run0 (p e c w) 1 ⟨1,true::xs,R⟩ = some ⟨1,xs,true::R⟩ := by rfl
      have h2 : run0 (p e c w) (carryCost xs) ⟨1,xs,true::R⟩ =
          some ⟨2,true::bump c xs,R⟩ := ih (true::R)
      have h3 : run0 (p e c w) 1 ⟨2,true::bump c xs,R⟩ =
          some ⟨2,R.headD false::c::bump c xs,R.tail⟩ := by rfl
      exact join0 (join0 h1 h2) h3

def word (e w : Bool) (xs : List Bool) : Z0 := ⟨target e,false::xs,[w]⟩
def resetCost (w : Bool) : Nat := if w then 2 else 4

theorem first (e c w : Bool) :
    run0 (p e c w) 6 ⟨0,[],[]⟩ = some (word e w [true,true]) := by
  cases e <;> cases c <;> cases w <;> decide

theorem toB (e c w : Bool) (xs : List Bool) :
    run0 (p e c w) 1 (word e w xs) = some ⟨1,xs,[false,w]⟩ := by
  cases e <;> rfl

theorem reset (e c w : Bool) (xs : List Bool) :
    run0 (p e c w) (resetCost w) ⟨2,false::xs,[w]⟩ = some (word e w xs) := by
  cases e <;> cases w <;> rfl

def cost (w : Bool) (xs : List Bool) : Nat := 1+carryCost xs+resetCost w

theorem sectionStep (e c w : Bool) (xs : List Bool) :
    run0 (p e c w) (cost w xs) (word e w xs) = some (word e w (bump c xs)) := by
  exact join0 (join0 (toB e c w xs) (carry e c w xs [false,w])) (reset e c w (bump c xs))

theorem cost_exact (w : Bool) (xs : List Bool) :
    cost w xs = 2*initialOnes xs+2+resetCost w := by
  unfold cost
  rw [carryCost_exact]
  omega

def bits (c : Bool) : Nat → List Bool
  | 0 => [true,true]
  | n+1 => bump c (bits c n)

def family (e c w : Bool) (n : Nat) : Z0 := word e w (bits c n)

theorem familyFirst (e c w : Bool) : run0 (p e c w) 6 ⟨0,[],[]⟩ = some (family e c w 0) := first e c w

theorem familyGrowth (e c w : Bool) (n : Nat) :
    run0 (p e c w) (cost w (bits c n)) (family e c w n) = some (family e c w (n+1)) :=
  sectionStep e c w (bits c n)

def value : List Bool → Nat
  | [] => 0
  | b::xs => (if b then 1 else 0) + 2*value xs

theorem bump_binary_value (xs : List Bool) : value (bump false xs) = value xs + 1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp only [bump,value,ite_true,ite_false,ih,Bool.false_eq_true] <;> omega

theorem binary_value (n : Nat) : value (bits false n) = n+3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bits,bump_binary_value,ih]

theorem bump_unary (n : Nat) : bump true (List.replicate n true) = List.replicate (n+1) true := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,bump,ih]

theorem unary_bits (n : Nat) : bits true n = List.replicate (n+2) true := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bits,ih,bump_unary]

def ones : List Bool → Nat
  | [] => 0
  | b::xs => (if b then 1 else 0) + ones xs

theorem bump_binary_ones (xs : List Bool) :
    ones (bump false xs) + initialOnes xs = ones xs + 1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp only [bump,ones,initialOnes,ite_true,ite_false,Bool.false_eq_true] <;> omega

def elapsed (c w : Bool) : Nat → Nat
  | 0 => 6
  | n+1 => elapsed c w n + cost w (bits c n)

theorem root_at (e c w : Bool) (n : Nat) :
    run0 (p e c w) (elapsed c w n) ⟨0,[],[]⟩ = some (family e c w n) := by
  induction n with
  | zero => exact familyFirst e c w
  | succ n ih => exact join0 ih (familyGrowth e c w n)

theorem binary_clock (w : Bool) (n : Nat) :
    elapsed false w n + 2*ones (bits false n) = 10+(4+resetCost w)*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := bump_binary_ones (bits false n)
    simp only [elapsed,bits,cost_exact,Nat.mul_succ]
    omega

theorem initialOnes_replicate (n : Nat) : initialOnes (List.replicate n true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,initialOnes,ih]

theorem unary_clock (w : Bool) (n : Nat) :
    elapsed true w n = 6+n*n+(5+resetCost w)*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [elapsed,ih,cost_exact,unary_bits,initialOnes_replicate,Nat.mul_succ,Nat.succ_mul]
    omega

/-- Universal nonhalting of every completion of all eight four-hole cylinders. -/
theorem never (e c w : Bool) (m : Machine) (hm : compatible (p e c w) m) : NeverHalts m :=
  never_of_growth (p e c w) (family e c w) 6 (fun k => cost w (bits c k))
    (familyFirst e c w) (by intro k; unfold cost; omega) (familyGrowth e c w) m hm

#print axioms binary_clock
#print axioms unary_clock
#print axioms root_at
#print axioms carry
#print axioms sectionStep
#print axioms familyGrowth
#print axioms binary_value
#print axioms unary_bits
#print axioms never
end BB6.Agent40Raw34RecursiveCarry
