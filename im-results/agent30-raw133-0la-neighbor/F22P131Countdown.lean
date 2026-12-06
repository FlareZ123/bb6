import BinaryGrowthCore
import F02CorrelatedProof
namespace BB6.Agent10F22P131
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def parent : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,true,1⟩, some ⟨true,false,4⟩, some ⟨false,true,0⟩, some ⟨false,false,0⟩, some ⟨false,true,2⟩, some ⟨true,false,4⟩, some ⟨true,true,4⟩])
def cfg (L R : List Bool) : Z0 := ⟨0,R.headD false::L,R.tail⟩
def P : List Bool := [false,false,true]
def A : List Bool := [true,false,true]
def S : List Bool := [false,true,true]
def Z : List Bool := P++P
def O : List Bool := P++S

theorem pop (L R : List Bool) : run0 parent 3 (cfg (P++L) (A++R)) =
    some (cfg L (A++P++R)) := by rfl
theorem popZ (L R : List Bool) : run0 parent 6 (cfg (Z++L) (A++R)) =
    some (cfg L (A++Z++R)) := by rfl
theorem turn (L R : List Bool) : run0 parent 7 (cfg (S++L) (A++R)) =
    some (cfg (Z++L) R) := by rfl
theorem push (L R : List Bool) : run0 parent 6 (cfg L (Z++R)) =
    some (cfg (O++L) R) := by rfl

theorem popAll (n : Nat) (L R : List Bool) :
    run0 parent (6*n) (cfg (rep Z n++L) (A++R)) =
      some (cfg L (A++rep Z n++R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (popZ (rep Z n++L) R) (ih (Z++R))
    rw [show 6+6*n=6*(n+1) by omega] at h
    simpa only [rep,List.append_assoc,← List.append_assoc (rep Z n) Z R,rep_snoc Z n] using h

theorem pushAll (n : Nat) (L R : List Bool) :
    run0 parent (6*n) (cfg L (rep Z n++R)) =
      some (cfg (rep O n++L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (push L (rep Z n++R)) (ih (O++L))
    rw [show 6+6*n=6*(n+1) by omega] at h
    simpa only [rep,List.append_assoc,← List.append_assoc (rep O n) O L,rep_snoc O n] using h

theorem commute (n : Nat) : P++rep Z n = rep Z n++P := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep,Z,List.append_assoc]
    have h := congrArg (fun x => P++P++x) ih
    simpa only [Z,List.append_assoc] using h

/-- Decrement any positive little-endian binary word, preserving arbitrary
higher-order bits and right tail. n is the trailing zero count. -/
theorem decrement (n : Nat) (L R : List Bool) :
    run0 parent (12*n+10) (cfg (rep Z n++O++L) (A++R)) =
      some (cfg (rep O n++Z++L) (P++R)) := by
  have h1 := popAll n (O++L) R
  have h2 := pop (S++L) (rep Z n++R)
  have h3 := turn L (P++rep Z n++R)
  have h4 := pushAll n (Z++L) (P++R)
  have h2' : run0 parent 3 (cfg (O++L) (A++rep Z n++R)) =
      some (cfg (S++L) (A++P++rep Z n++R)) := by simpa only [O,List.append_assoc] using h2
  have h3' : run0 parent 7 (cfg (S++L) (A++P++rep Z n++R)) =
      some (cfg (Z++L) (rep Z n++(P++R))) := by
    rw [← List.append_assoc (rep Z n) P R,← commute]
    simpa only [List.append_assoc] using h3
  have h := join0 (join0 (join0 h1 h2') h3') h4
  rw [show 6*n+3+7+6*n=12*n+10 by omega] at h
  simpa only [List.append_assoc] using h

theorem entry : run0 parent 31 ⟨0,[],[]⟩ = some (cfg [] (A++P++[false])) := by rfl

#print axioms entry
#print axioms decrement
end BB6.Agent10F22P131
