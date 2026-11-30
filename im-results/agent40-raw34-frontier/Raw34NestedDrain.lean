import SweepPumping
import Lean.Elab.Tactic.Omega
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent40Raw34NestedDrain
open BB6Coverage BB6Coverage.Agent31Pump

def helper (s : Bool) : Fin 6 := if s then 5 else 4
def extender (s : Bool) : Fin 6 := if s then 4 else 5

/-- s swaps the physical E/F labels, b is D1's write bit, e the
    helper's write bit on b. The other four slots remain unspecified. -/
def p (s b e : Bool) : PartialMachine := fun slot =>
  match slot.1.val,slot.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,helper s⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨b,true,extender s⟩)
  | 4,x => if s then (if x then none else some (some ⟨true,true,3⟩))
                 else (if x == b then some (some ⟨e,false,2⟩) else none)
  | 5,x => if s then (if x == b then some (some ⟨e,false,2⟩) else none)
                 else (if x then none else some (some ⟨true,true,3⟩))
  | _,_ => none

def block (b : Bool) : Nat → List Bool → List Bool
  | 0,L => false::L
  | n+1,L => true::b::block b n L

def drainCost (e : Bool) : Nat → Nat
  | 0 => 1
  | n+1 => if e then 4+drainCost e n else 5+2*drainCost e n

theorem descend (s b e : Bool) (L R : List Bool) :
    run0 (p s b e) 2 ⟨2,true::b::L,R⟩ = some ⟨2,L,e::false::R⟩ := by
  cases s <;> cases b <;> rfl

theorem moveBlank (s b e : Bool) (L R : List Bool) :
    run0 (p s b e) 1 ⟨3,false::L,R⟩ = some ⟨2,L,true::R⟩ := by rfl

theorem restorePair (s b e : Bool) (L R : List Bool) :
    run0 (p s b e) 2 ⟨3,true::L,false::R⟩ =
      some ⟨3,R.headD false::true::b::L,R.tail⟩ := by
  cases s <;> rfl

/-- Exact recursively nested drain, with arbitrary left and right tails.
    The erased block is restored by a second recursive call iff e=false. -/
theorem drain (s b e : Bool) (n : Nat) (L R : List Bool) :
    run0 (p s b e) (drainCost e n) ⟨2,block b n L,R⟩ =
      some ⟨3,R.headD false::block b n L,R.tail⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    cases e with
    | true =>
      have a := descend s b true (block b n L) R
      have d := ih (true::false::R)
      have z := restorePair s b true (block b n L) R
      have H := join0 (join0 a d) z
      rw [show drainCost true (n+1)=2+drainCost true n+2 by simp [drainCost]; omega]
      exact H
    | false =>
      have a := descend s b false (block b n L) R
      have d := ih (false::false::R)
      have f := moveBlank s b false (block b n L) (false::R)
      have g := ih (true::false::R)
      have z := restorePair s b false (block b n L) R
      have H := join0 (join0 (join0 (join0 a d) f) g) z
      rw [show drainCost false (n+1)=2+drainCost false n+1+drainCost false n+2 by simp [drainCost]; omega]
      exact H

theorem extend (s b e : Bool) (L : List Bool) :
    run0 (p s b e) 2 ⟨3,true::L,[]⟩ = some ⟨3,false::true::b::L,[]⟩ := by
  cases s <;> rfl

def family (b : Bool) (n : Nat) : Z0 := ⟨3,false::block b (n+1) [true,true],[]⟩
def cost (e : Bool) (n : Nat) : Nat := 1+drainCost e (n+1)+2

theorem first (s b e : Bool) : run0 (p s b e) 7 ⟨0,[],[]⟩ = some (family b 0) := by
  cases s <;> cases b <;> cases e <;> decide

theorem sectionStep (s b e : Bool) (n : Nat) :
    run0 (p s b e) (cost e n) (family b n) = some (family b (n+1)) := by
  have a := moveBlank s b e (block b (n+1) [true,true]) []
  have d := drain s b e (n+1) [true,true] [true]
  have z := extend s b e (block b (n+1) [true,true])
  exact join0 (join0 a d) z

theorem drain_linear (n : Nat) : drainCost true n = 1+4*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [drainCost,ite_true,ih,Nat.mul_succ]; omega

theorem drain_exponential (n : Nat) : drainCost false n+5 = 6*2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [drainCost,Bool.false_eq_true,ite_false,Nat.pow_succ]; omega

theorem never (s b e : Bool) (m : Machine) (hm : compatible (p s b e) m) : NeverHalts m :=
  never_of_growth (p s b e) (family b) 7 (cost e) (first s b e)
    (by intro k; unfold cost; omega) (sectionStep s b e) m hm

#print axioms drain
#print axioms drain_linear
#print axioms drain_exponential
#print axioms never
end BB6.Agent40Raw34NestedDrain
