import SweepPumping
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace BB6.Agent24Raw45D2ELCGrowth
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- Two one-hole variants of B1=0LE, E1=0LC. A1 remains unassigned. -/
def table (right : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,1⟩)
  | 4,false => some (some ⟨false,right,5⟩)
  | 4,true => some (some ⟨false,false,2⟩)
  | 5,false => some (some ⟨true,true,5⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

def P : List Bool := [true,true]
def Z : List Bool := [false,false]
def phaseL (n : Nat) : Z0 := ⟨3,Z++rep P (3*n+1),[]⟩
def phaseR (n : Nat) : Z0 := ⟨3,Z++rep P (2*n+3)++[false],[]⟩

private theorem initial (v : Bool) (L : List Bool) :
    run0 (table v) 4 ⟨3,[false,false,true]++L,[]⟩ = some ⟨4,[true]++L,[false,true]⟩ := by rfl
private theorem leftPair (v : Bool) (L R : List Bool) :
    run0 (table v) 2 ⟨4,P++L,R⟩ = some ⟨4,L,Z++R⟩ := by rfl
private theorem rightPair (v : Bool) (L R : List Bool) :
    run0 (table v) 2 ⟨5,[false]++L,Z++R⟩ = some ⟨5,[false]++P++L,R⟩ := by rfl
private theorem finish (v : Bool) (L : List Bool) :
    run0 (table v) 5 ⟨5,[false]++L,[true]⟩ = some ⟨3,Z++P++P++L,[]⟩ := by rfl
private theorem turnL (R : List Bool) :
    run0 (table false) 1 ⟨4,[],R⟩ = some ⟨5,[],[false]++R⟩ := by rfl
private theorem startL (R : List Bool) :
    run0 (table false) 2 ⟨5,[],Z++R⟩ = some ⟨5,[false]++P,R⟩ := by rfl
private theorem turnR (R : List Bool) :
    run0 (table true) 1 ⟨4,[false],[false]++R⟩ = some ⟨5,Z,R⟩ := by rfl
private theorem rotateZ (n : Nat) : rep Z n++[false,true] = [false]++(rep Z n++[true]) := by
  have h := congrArg (fun t : List Bool => t++[true]) (rotate false [false] n)
  simpa only [Z,List.append_assoc,List.cons_append,List.nil_append] using h.symm

private theorem leftSweep (v : Bool) (k : Nat) (L : List Bool) :
    run0 (table v) (2*k) ⟨4,rep P k++L,[false,true]⟩ =
      some ⟨4,L,rep Z k++[false,true]⟩ := by
  simpa only [List.nil_append,List.append_nil] using
    sweepL (table v) 4 [] [] P Z 2 (leftPair v) k L [false,true]
private theorem rightSweep (v : Bool) (k : Nat) (L : List Bool) :
    run0 (table v) (2*k) ⟨5,[false]++L,rep Z k++[true]⟩ =
      some ⟨5,[false]++rep P k++L,[true]⟩ := by
  simpa only [List.nil_append,List.append_nil] using
    sweepR (table v) 5 [false] [] Z P 2 (rightPair v) k L [true]

theorem entryL : run0 (table false) 3 ⟨0,[],[]⟩ = some (phaseL 0) := by rfl
theorem entryR : run0 (table true) 17 ⟨0,[],[]⟩ = some (phaseR 0) := by rfl

theorem growthL (n : Nat) : run0 (table false) (12*n+16) (phaseL n) = some (phaseL (n+1)) := by
  let k := 3*n+1
  have h1 : run0 (table false) 4 (phaseL n) = some ⟨4,rep P k,[false,true]⟩ := initial false ([true]++rep P (3*n))
  have h2 : run0 (table false) (2*k) ⟨4,rep P k,[false,true]⟩ = some ⟨4,[],rep Z k++[false,true]⟩ := by
    simpa only [List.append_nil] using leftSweep false k []
  have h3 : run0 (table false) 1 ⟨4,[],rep Z k++[false,true]⟩ =
      some ⟨5,[],Z++(rep Z k++[true])⟩ := by
    rw [rotateZ k]
    exact turnL _
  have h4 := startL (rep Z k++[true])
  have h5 := rightSweep false k P
  have h6 : run0 (table false) 5 ⟨5,[false]++rep P k++P,[true]⟩ = some (phaseL (n+1)) := by
    have hs : Z++P++P++(rep P k++P) = Z++rep P (3*(n+1)+1) := by
      rw [rep_snoc P k,show 3*(n+1)+1=k+3 by omega]
      simp only [rep,List.append_assoc]
    have ht := finish false (rep P k++P)
    rw [hs] at ht
    exact ht
  have H := join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6
  have ht : 4+2*k+1+2+2*k+5=12*n+16 := by dsimp [k]; omega
  simpa only [ht] using H

theorem growthR (n : Nat) : run0 (table true) (8*n+22) (phaseR n) = some (phaseR (n+1)) := by
  let k := 2*n+3
  have h1 : run0 (table true) 4 (phaseR n) = some ⟨4,rep P k++[false],[false,true]⟩ := initial true ([true]++(rep P (2*n+2)++[false]))
  have h2 := leftSweep true k [false]
  have h3 : run0 (table true) 1 ⟨4,[false],rep Z k++[false,true]⟩ =
      some ⟨5,Z,rep Z k++[true]⟩ := by
    rw [rotateZ k]
    exact turnR _
  have h4 := rightSweep true k [false]
  have h5 : run0 (table true) 5 ⟨5,[false]++rep P k++[false],[true]⟩ = some (phaseR (n+1)) := by
    have ht := finish true (rep P k++[false])
    have hs : Z++P++P++(rep P k++[false]) = Z++rep P (2*(n+1)+3)++[false] := by
      rw [show 2*(n+1)+3=k+2 by omega]
      simp only [rep,List.append_assoc]
    rw [hs] at ht
    exact ht
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  have ht : 4+2*k+1+2*k+5=8*n+22 := by dsimp [k]; omega
  simpa only [ht] using H

theorem neverL (m : Machine) (hm : compatible (table false) m) : NeverHalts m :=
  never_of_growth (table false) phaseL 3 (fun n => 12*n+16) entryL (fun n => by omega) growthL m hm

theorem neverR (m : Machine) (hm : compatible (table true) m) : NeverHalts m :=
  never_of_growth (table true) phaseR 17 (fun n => 8*n+22) entryR (fun n => by omega) growthR m hm

#print axioms growthL
#print axioms growthR
#print axioms neverL
#print axioms neverR
end BB6.Agent24Raw45D2ELCGrowth
