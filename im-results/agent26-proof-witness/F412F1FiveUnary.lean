import F412Partition
import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent26F412F1FiveUnary
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump

/-- The five previously open F1-tree cylinders, with E1 absent in all five
    and A1 also absent in variant b. -/
inductive V where
  | a | b | c | d | e
  deriving DecidableEq

def fast : V → Bool
  | .a | .b | .c => true
  | .d | .e => false

def short : V → Bool
  | .a | .b | .d => true
  | .c | .e => false

def a1 : V → Option Move
  | .a => some ⟨true,false,1⟩
  | .b => none
  | _ => some ⟨true,true,2⟩

def f0 : V → Move
  | .a => ⟨false,false,0⟩
  | .b | .d => ⟨false,false,3⟩
  | .c | .e => ⟨true,false,0⟩

def p (v : V) : PartialMachine :=
  let base := refine (refine (fChild (5 : Fin 9) (if fast v then ⟨true,true,5⟩ else ⟨false,false,0⟩))
    (1,true) (some ⟨true,false,3⟩)) (5,false) (some (f0 v))
  match a1 v with
  | none => base
  | some mv => refine base (0,true) (some mv)

def U (n : Nat) := List.replicate n true

theorem uadd (m n : Nat) : U m ++ U n = U (m+n) := List.replicate_append_replicate

theorem pair_rep (n : Nat) : rep [true,true] n = U (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,ih,show 2*(n+1)=2+2*n by omega,← uadd]; rfl

def C (n : Nat) : Z0 := ⟨5,false :: U (2*n+3),[]⟩
def entryCost (v : V) : Nat := if fast v then 11 else 15
def enterCost (v : V) : Nat := if short v then 2 else 4
def rightCost (v : V) : Nat := if fast v then 2 else 6

theorem entry (v : V) : run0 (p v) (entryCost v) ⟨0,[],[]⟩ = some (C 0) := by
  cases v <;> decide

theorem enter (v : V) (n : Nat) :
    run0 (p v) (enterCost v) (C n) =
      some ⟨1,U (2*n+2),[true,false]⟩ := by
  have hn : 2*n+3 = (2*n+2)+1 := by omega
  rw [C,hn,Nat.add_comm (2*n+2) 1,← uadd]
  cases v <;> rfl

theorem leftBlock (v : V) (L R : List Bool) :
    run0 (p v) 2 ⟨1,[true,true]++L,R⟩ = some ⟨1,L,[true,true]++R⟩ := by
  cases v <;> rfl

theorem leftSweep (v : V) (n : Nat) :
    run0 (p v) (2*(n+1)) ⟨1,U (2*n+2),[true,false]⟩ =
      some ⟨1,[],U (2*n+2)++[true,false]⟩ := by
  have h := sweepL (p v) 1 [] [] [true,true] [true,true] 2
    (by intro L R; simpa only [List.nil_append] using leftBlock v L R) (n+1) [] [true,false]
  simpa only [List.nil_append,List.append_nil,pair_rep,show 2*(n+1)=2*n+2 by omega] using h

theorem turn (v : V) (n : Nat) :
    run0 (p v) 2 ⟨1,[],U (2*n+2)++[true,false]⟩ =
      some ⟨5,[true,true],U (2*n+2)++[true,false]⟩ := by
  cases v <;> rfl

theorem rightBlock (v : V) (L R : List Bool) :
    run0 (p v) (rightCost v) ⟨5,[true,true]++L,[true,true]++R⟩ =
      some ⟨5,[true,true,true,true]++L,R⟩ := by
  cases v <;> rfl

theorem rightSweep (v : V) (n : Nat) :
    run0 (p v) (rightCost v*(n+1)) ⟨5,[true,true],U (2*n+2)++[true,false]⟩ =
      some ⟨5,U (2*n+4),[true,false]⟩ := by
  have h := sweepR (p v) 5 [true,true] [] [true,true] [true,true] (rightCost v)
    (by intro L R; simpa only [List.nil_append,List.cons_append] using rightBlock v L R)
    (n+1) [] [true,false]
  have he : [true,true] ++ U (2*(n+1)) = U (2*n+4) := by
    change U 2 ++ U (2*(n+1)) = _
    rw [uadd]; congr 1 <;> omega
  simp only [List.append_nil] at h
  rw [pair_rep,he,show 2*(n+1)=2*n+2 by omega] at h
  simpa only [List.nil_append,List.cons_append] using h

theorem finish (v : V) (n : Nat) :
    run0 (p v) (rightCost v) ⟨5,U (2*n+4),[true,false]⟩ = some (C (n+1)) := by
  have hn : 2*n+4 = 2+(2*n+2) := by omega
  have hm : 2*(n+1)+3 = 3+(2*n+2) := by omega
  have hl : U (2*n+4) = [true,true] ++ U (2*n+2) := by
    change U (2*n+4) = U 2 ++ U (2*n+2)
    rw [uadd,hn]
  have hr : U (2*(n+1)+3) = [true,true,true] ++ U (2*n+2) := by
    change U (2*(n+1)+3) = U 3 ++ U (2*n+2)
    rw [uadd,hm]
  rw [C,hl,hr]
  cases v <;> rfl

def cost (v : V) (n : Nat) : Nat := enterCost v + 2*(n+1) + 2 + rightCost v*(n+1) + rightCost v

theorem growth (v : V) (n : Nat) :
    run0 (p v) (cost v n) (C n) = some (C (n+1)) :=
  join0 (join0 (join0 (join0 (enter v n) (leftSweep v n)) (turn v n)) (rightSweep v n)) (finish v n)

theorem never (v : V) (m : Machine) (hm : compatible (p v) m) : NeverHalts m := by
  apply never_of_growth (p v) C (entryCost v) (cost v) (entry v) _ (growth v) m hm
  intro n
  unfold cost
  omega

theorem bound (v : V) (B : Nat) (m : Machine) (hm : compatible (p v) m) : WeightedBound B m :=
  weighted_never B m (never v m hm)

#print axioms growth
#print axioms never
#print axioms bound
end BB6.Agent26F412F1FiveUnary
