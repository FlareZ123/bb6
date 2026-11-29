import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2L1CLECounter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

def table : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨false,true,0⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,false,2⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨false,false,4⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨true,true,0⟩)
  | (4,true) => some (some ⟨true,false,5⟩)
  | (5,false) => some (some ⟨true,false,4⟩)
  | _ => none

def P : List Bool := [true,false]
def Z : List Bool := [false,false]
def Q : List Bool := [true,true]
def R : List Bool := [false,true,true]
def E (L : List Bool) : Z0 := ⟨4,L,R⟩
private theorem packetL (L R' : List Bool) :
    run0 table 2 ⟨4,P++L,R'⟩ = some ⟨4,L,Q++R'⟩ := by rfl
private theorem left (n : Nat) (L : List Bool) :
    run0 table (2*n) (E (rep P n++L)) = some ⟨4,L,rep Q n++R⟩ := by
  simpa only [E,List.nil_append] using sweepL table 4 [] [] P Q 2 packetL n L R
private theorem packetR (L R' : List Bool) :
    run0 table 2 ⟨0,[true]++L,Q++R'⟩ = some ⟨0,[true]++Z++L,R'⟩ := by rfl
private theorem right (n : Nat) (L : List Bool) :
    run0 table (2*n) ⟨0,[true]++L,rep Q n++R⟩ = some ⟨0,[true]++rep Z n++L,R⟩ := by
  simpa only [List.nil_append] using sweepR table 0 [true] [] Q Z 2 packetR n L R
private theorem finish (L : List Bool) :
    run0 table 8 ⟨0,[true]++L,R⟩ = some (E ([true]++L)) := by rfl
private theorem commute (n : Nat) : [false]++rep Z n=rep Z n++[false] := by
  simpa only [Z,List.cons_append,List.nil_append] using rotate false [false] n
private theorem increment (n : Nat) (L : List Bool) :
    run0 table (4*n+12) (E (rep P (n+1)++Z++L)) = some (E (P++rep Z n++P++L)) := by
  have h1 := left (n+1) (Z++L)
  have h2 : run0 table 2 ⟨4,Z++L,rep Q (n+1)++R⟩ = some ⟨0,[true,false,true,false]++L,rep Q n++R⟩ := by rfl
  have h3 := right n ([false,true,false]++L)
  have h4 := finish (rep Z n++([false,true,false]++L))
  have H := join0 (join0 (join0 h1 h2) h3) h4
  have h : [true]++(rep Z n++([false,true,false]++L)) = P++rep Z n++P++L := by
    rw [show [false,true,false]=[false]++P by rfl, List.append_assoc [false] P,←List.append_assoc (rep Z n) [false],←commute];simp only [P,List.append_assoc];rfl
  rw [h] at H
  have t : 2*(n+1)+2+2*n+8=4*n+12 := by omega
  simpa only [List.append_assoc,t] using H
private theorem extend (n : Nat) :
    run0 table (4*n+16) (E (rep P (n+1)++[true])) = some (E (P++rep Z (n+1)++[true])) := by
  have h1 := left (n+1) [true]
  have h2 : run0 table 4 ⟨4,[true],rep Q (n+1)++R⟩ = some ⟨0,[true,false,true],rep Q (n+1)++R⟩ := by rfl
  have h3 := right (n+1) [false,true]
  have h4 := finish (rep Z (n+1)++[false,true])
  have H := join0 (join0 (join0 h1 h2) h3) h4
  have h : [true]++(rep Z (n+1)++[false,true]) = P++rep Z (n+1)++[true] := by
    rw [show [false,true]=[false]++[true] by rfl,←List.append_assoc (rep Z (n+1)) [false],←commute];simp only [P,List.append_assoc];rfl
  rw [h] at H
  have t : 2*(n+1)+4+2*(n+1)+8=4*n+16 := by omega
  simpa only [t] using H

def traversalCost : Nat → Nat
  | 0 => 0
  | n+1 => 2*traversalCost n+4*n+12
private theorem traverse (n : Nat) (L : List Bool) :
    run0 table (traversalCost n) (E (P++rep Z n++L)) = some (E (rep P (n+1)++L)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (Z++L)
    have e : P++rep Z (n+1)++L = P++rep Z n++(Z++L) := by
      have h : rep Z (n+1) = rep Z n ++ Z := (rep_snoc Z n).symm
      rw [h];simp only [List.append_assoc]
    rw [←e] at h1
    have h2 := increment n L
    have h3 := ih (P++L)
    have H := join0 (join0 h1 (by simpa only [List.append_assoc] using h2)) (by simpa only [List.append_assoc] using h3)
    have t : traversalCost n+(4*n+12)+traversalCost n=traversalCost (n+1) := by simp only [traversalCost];omega
    have out : rep P (n+1)++(P++L)=rep P (n+1+1)++L := by
      have h : rep P (n+1+1) = rep P (n+1) ++ P := (rep_snoc P (n+1)).symm
      rw [h,List.append_assoc]
    simpa only [t,out] using H

def phase (n : Nat) : Z0 := E (P++rep Z n++[true])
def epoch (n : Nat) : Nat := traversalCost n+4*n+16
theorem entry : run0 table 20 ⟨0,[],[]⟩ = some (phase 0) := by rfl
theorem growth (n : Nat) : run0 table (epoch n) (phase n) = some (phase (n+1)) := by
  have H := join0 (traverse n [true]) (extend n)
  have t : traversalCost n+(4*n+16)=epoch n := by simp only [epoch];omega
  simpa only [phase,t] using H
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table phase 20 epoch entry (fun n=>by simp only [epoch];omega) growth m hm
#print axioms traverse
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2L1CLECounter
