import SweepPumping
import Lean.Elab.Tactic.Omega

namespace BB6.Agent36Raw41Child013BlockTransfer
open BB6Coverage BB6Coverage.Agent31Pump
set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- The three variants have exactly the same five-hole parent and
differ solely at F1. B1 is unassigned and is never read. -/
inductive Variant where
  | lc | ld | lf

def table (v : Variant) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨false,false,4⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true => some (some (match v with
      | .lc => ⟨false,false,2⟩
      | .ld => ⟨true,false,3⟩
      | .lf => ⟨true,false,5⟩))
  | _,_ => none

def T : List Bool := [true,true,true,false]
def Q : List Bool := [false,false,false,true]
def Tail : List Bool := [true,true,false]
def S : List Bool := false::Tail

def leftState : Variant → Fin 6
  | .ld => 3
  | _ => 2

def frame : Variant → List Bool
  | .ld => [true]
  | _ => [false]

def firstCost : Variant → Nat
  | .lc => 10
  | .ld => 10
  | .lf => 12

def transferCost : Variant → Nat
  | .lc => 10
  | .ld => 8
  | .lf => 12

def finishCost : Variant → Nat
  | .ld => 10
  | _ => 12

/-- All finite transfer identities are uniform over the uninspected
tails. The shifted frame 0(1110)^k is essential for F1=1LF. -/
theorem first (v : Variant) (L : List Bool) :
    run0 (table v) (firstCost v) ⟨2,[false]++T++L,[]⟩ =
      some ⟨leftState v,[false]++L,frame v++Q⟩ := by
  cases v <;> rfl

theorem left_one (v : Variant) (L R : List Bool) :
    run0 (table v) (transferCost v)
      ⟨leftState v,[false]++T++L,frame v++R⟩ =
      some ⟨leftState v,[false]++L,frame v++Q++R⟩ := by
  cases v <;> rfl

theorem finish (v : Variant) (R : List Bool) :
    run0 (table v) (finishCost v) ⟨leftState v,S,frame v++Q++R⟩ =
      some ⟨2,S,[true]++Q++R⟩ := by
  cases v <;> rfl

theorem right_one (v : Variant) (L R : List Bool) :
    run0 (table v) 4 ⟨2,[false]++L,[true]++Q++R⟩ =
      some ⟨2,[false]++T++L,[true]++R⟩ := by
  cases v <;> rfl

theorem right_last (v : Variant) (L : List Bool) :
    run0 (table v) 4 ⟨2,[false]++L,[true]⟩ =
      some ⟨2,[false]++T++L,[]⟩ := by
  cases v <;> rfl

def family (n : Nat) : Z0 := ⟨2,[false]++rep T (n+1)++Tail,[]⟩
def cost (v : Variant) (n : Nat) : Nat :=
  firstCost v + transferCost v*n + finishCost v + 4*(n+1) + 4

theorem growth (v : Variant) (n : Nat) :
    run0 (table v) (cost v n) (family n) = some (family (n+1)) := by
  have h0 : run0 (table v) (firstCost v) (family n) =
      some ⟨leftState v,[false]++rep T n++Tail,frame v++Q⟩ := by
    simpa only [family,rep,List.append_assoc] using first v (rep T n ++ Tail)
  have h1 := sweepL (table v) (leftState v) [false] (frame v) T Q
      (transferCost v) (left_one v) n Tail Q
  have h1' : run0 (table v) (transferCost v*n)
      ⟨leftState v,[false]++rep T n++Tail,frame v++Q⟩ =
      some ⟨leftState v,S,frame v++Q++rep Q n⟩ := by
    rw [rep_snoc Q n] at h1
    simpa only [S,List.append_assoc] using h1
  have h2 := finish v (rep Q n)
  have h3 := sweepR (table v) 2 [false] [true] Q T 4
      (right_one v) (n+1) Tail []
  have h3' : run0 (table v) (4*(n+1)) ⟨2,S,[true]++Q++rep Q n⟩ =
      some ⟨2,[false]++rep T (n+1)++Tail,[true]⟩ := by
    simpa only [S,rep,List.append_nil,List.append_assoc] using h3
  have h4 : run0 (table v) 4 ⟨2,[false]++rep T (n+1)++Tail,[true]⟩ =
      some (family (n+1)) := by
    simpa only [family,rep,List.append_assoc] using right_last v (rep T (n+1) ++ Tail)
  exact join0 (join0 (join0 (join0 h0 h1') h2) h3') h4

theorem never (v : Variant) (m : Machine) (hm : compatible (table v) m) :
    NeverHalts m := by
  apply never_of_growth (table v) family 18 (cost v) _ _ (growth v) m hm
  · cases v <;> rfl
  · intro n; unfold cost; omega

#print axioms first
#print axioms left_one
#print axioms finish
#print axioms right_one
#print axioms growth
#print axioms never
end BB6.Agent36Raw41Child013BlockTransfer
