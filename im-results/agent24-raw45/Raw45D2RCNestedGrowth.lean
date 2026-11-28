import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2RCNestedGrowth
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

-- E1 is never queried.
def table : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨false,true,5⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,true,2⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨true,false,4⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨false,true,0⟩)
  | (5,false) => some (some ⟨false,true,2⟩)
  | (5,true) => some (some ⟨false,false,3⟩)
  | _ => none

def O : List Bool := [true,true]
def Z : List Bool := [false,false]
def F (n : Nat) (R : List Bool) : Z0 := ⟨5,[false]++rep Z (n+1)++O,R⟩
def A (n : Nat) (R : List Bool) : Z0 := ⟨5,[true]++rep Z (n+2)++O,R⟩
def shortF1 (R : List Bool) : Z0 := ⟨5,[true,false,false,true,true],R⟩
def phase (n : Nat) : Z0 := F n []
private theorem put1 (n : Nat) (R : List Bool) :
    run0 table 4 (F n (O++R)) = some (A n R) := by rfl
private theorem put0 (n : Nat) (R : List Bool) :
    run0 table 4 (F n ([true,false]++R)) = some (F (n+1) R) := by rfl
private theorem lpacket (L R : List Bool) :
    run0 table 2 ⟨3,Z++L,R⟩ = some ⟨3,L,O++R⟩ := by rfl
private theorem leftSweep (n : Nat) (R : List Bool) :
    run0 table (2*n) ⟨3,rep Z n++O,R⟩ = some ⟨3,O,rep O n++R⟩ := by
  simpa only [List.append_nil,List.nil_append] using sweepL table 3 [] [] Z O 2 lpacket n O R
private theorem dExit (R : List Bool) :
    run0 table 5 ⟨3,O,[true,true,true]++R⟩ = some (shortF1 R) := by rfl
private theorem shortReset (R : List Bool) :
    run0 table 8 (shortF1 R) = some (F 0 R) := by rfl
private theorem aEnter (n : Nat) (R : List Bool) :
    run0 table 1 (A n R) = some ⟨3,rep Z (n+2)++O,[false]++R⟩ := by rfl
private theorem aReset (n : Nat) (R : List Bool) :
    run0 table (2*n+18) (A n R) = some (F 0 (rep O n++[true,false]++R)) := by
  have h1 := aEnter n R
  have h2 := leftSweep (n+2) ([false]++R)
  have h3 : run0 table 5 ⟨3,O,rep O (n+2)++([false]++R)⟩ =
      some (shortF1 (rep O n++[true,false]++R)) := by
    have e : [true]++rep O n = rep O n++[true] := by
      simpa only [O,List.cons_append,List.nil_append] using rotate true [true] n
    have h := dExit ([true]++rep O n++[false]++R)
    rw [show rep O (n+2) = [true,true,true]++([true]++rep O n) by rfl]
    simpa only [List.append_assoc,List.cons_append,List.nil_append,e] using h
  have h4 := shortReset (rep O n++[true,false]++R)
  have H := join0 (join0 (join0 h1 h2) h3) h4
  have e : 1+2*(n+2)+5+8=2*n+18 := by omega
  simpa only [e] using H

/-- The nested counter first consumes an entire prefix of 1-pairs,
then recursively replays the prefix before advancing the zero count. -/
def counterCost : Nat → Nat
  | 0 => 0
  | n+1 => 2*counterCost n+2*n+26
private theorem counter (n : Nat) (R : List Bool) :
    run0 table (counterCost n) (F 0 (rep O n++R)) = some (F n R) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (O++R)
    have e : rep O (n+1)++R = rep O n++(O++R) := by
      rw [← List.append_assoc,rep_snoc];rfl
    rw [← e] at h1
    have h2 := put1 n R
    have h3 := aReset n R
    have h4 := ih ([true,false]++R)
    have h4' : run0 table (counterCost n) (F 0 (rep O n++[true,false]++R)) =
        some (F n ([true,false]++R)) := by simpa only [List.append_assoc] using h4
    have h5 := put0 n R
    have H := join0 (join0 (join0 (join0 h1 h2) h3) h4') h5
    have t : counterCost n+4+(2*n+18)+counterCost n+4=counterCost (n+1) := by
      simp only [counterCost];omega
    simpa only [t] using H

private theorem startEpoch (n : Nat) :
    run0 table 3 (phase n) = some ⟨3,rep Z (n+2)++O,[true]⟩ := by rfl
private theorem endSweep (n : Nat) :
    run0 table 5 ⟨3,O,rep O (n+2)++[true]⟩ = some (shortF1 (rep O (n+1))) := by
  have e : rep O n++[true] = [true]++rep O n := by
    simpa only [O,List.cons_append,List.nil_append] using (rotate true [true] n).symm
  have h := dExit ([true]++rep O n++[true])
  rw [show rep O (n+2) = [true,true,true]++([true]++rep O n) by rfl]
  have e' : [true]++rep O n++[true] = rep O (n+1) := by
    rw [List.append_assoc,e];rfl
  simpa only [List.append_assoc,e'] using h

def epochCost (n : Nat) : Nat := 2*n+20+counterCost (n+1)
theorem entry : run0 table 10 ⟨0,[],[]⟩ = some (phase 0) := by rfl
theorem growth (n : Nat) : run0 table (epochCost n) (phase n) = some (phase (n+1)) := by
  have h1 := startEpoch n
  have h2 := leftSweep (n+2) [true]
  have h3 := endSweep n
  have h4 := shortReset (rep O (n+1))
  have h5 := counter (n+1) []
  have h5' : run0 table (counterCost (n+1)) (F 0 (rep O (n+1))) = some (phase (n+1)) := by
    simpa only [List.append_nil,phase] using h5
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5'
  have e : 3+2*(n+2)+5+8+counterCost (n+1)=epochCost n := by simp only [epochCost];omega
  simpa only [e] using H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table phase 10 epochCost entry (fun n => by simp only [epochCost];omega) growth m hm
#print axioms entry
#print axioms counter
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2RCNestedGrowth
