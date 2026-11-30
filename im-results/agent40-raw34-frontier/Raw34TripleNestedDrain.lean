import SweepPumping
import Lean.Elab.Tactic.Omega
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent40Raw34TripleNestedDrain
open BB6Coverage BB6Coverage.Agent31Pump

def ext1 (s : Bool) : Fin 6 := if s then 4 else 5
def ext2 (s : Bool) : Fin 6 := if s then 5 else 4

def p (s : Bool) : PartialMachine := fun slot =>
  match slot.1.val,slot.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,2⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,true,ext1 s⟩)
  | 4,false => some (some ⟨true,true,if s then ext2 s else 3⟩)
  | 5,false => some (some ⟨true,true,if s then 3 else ext2 s⟩)
  | _,_ => none

def block : Nat → List Bool → List Bool
  | 0,L => false::L
  | n+1,L => true::true::true::block n L

def drainCost : Nat → Nat
  | 0 => 1
  | n+1 => 7+2*drainCost n

theorem descend (s : Bool) (L R : List Bool) :
    run0 (p s) 3 ⟨2,true::true::true::L,R⟩ = some ⟨2,L,false::false::false::R⟩ := by rfl

theorem moveBlank (s : Bool) (L R : List Bool) :
    run0 (p s) 1 ⟨3,false::L,R⟩ = some ⟨2,L,true::R⟩ := by rfl

theorem restoreTriple (s : Bool) (L R : List Bool) :
    run0 (p s) 3 ⟨3,true::L,false::false::R⟩ = some ⟨3,R.headD false::true::true::true::L,R.tail⟩ := by
  cases s <;> rfl

theorem drain (s : Bool) (n : Nat) (L R : List Bool) :
    run0 (p s) (drainCost n) ⟨2,block n L,R⟩ = some ⟨3,R.headD false::block n L,R.tail⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have a := descend s (block n L) R
    have b := ih (false::false::false::R)
    have c := moveBlank s (block n L) (false::false::R)
    have d := ih (true::false::false::R)
    have e := restoreTriple s (block n L) R
    have H := join0 (join0 (join0 (join0 a b) c) d) e
    rw [show drainCost (n+1)=3+drainCost n+1+drainCost n+3 by simp [drainCost]; omega]
    exact H

theorem extend (s : Bool) (L : List Bool) :
    run0 (p s) 3 ⟨3,true::L,[]⟩ = some ⟨3,false::true::true::true::L,[]⟩ := by cases s <;> rfl

def family (n : Nat) : Z0 := ⟨3,false::block (n+1) [true,true],[]⟩
def cost (n : Nat) : Nat := 1+drainCost (n+1)+3

theorem first (s : Bool) : run0 (p s) 8 ⟨0,[],[]⟩ = some (family 0) := by cases s <;> decide

theorem sectionStep (s : Bool) (n : Nat) :
    run0 (p s) (cost n) (family n) = some (family (n+1)) := by
  exact join0 (join0 (moveBlank s (block (n+1) [true,true]) []) (drain s (n+1) [true,true] [true])) (extend s (block (n+1) [true,true]))

theorem drain_exponential (n : Nat) : drainCost n+7 = 8*2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [drainCost,Nat.pow_succ]; omega

theorem never (s : Bool) (m : Machine) (hm : compatible (p s) m) : NeverHalts m :=
  never_of_growth (p s) family 8 cost (first s) (by intro k; unfold cost; omega) (sectionStep s) m hm

#print axioms drain
#print axioms drain_exponential
#print axioms never
end BB6.Agent40Raw34TripleNestedDrain
