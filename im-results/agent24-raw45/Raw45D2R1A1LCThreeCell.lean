import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2R1A1LCThreeCell
open BB6Coverage BB6Coverage.Agent31Pump

/-- 1RB1LC_1RC1RA_0RD0RE_1LD1RB_---0RF_0RC0LD -/
def table : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨true,false,2⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,true,0⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨false,true,4⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,true) => some (some ⟨false,true,5⟩)
  | (5,false) => some (some ⟨false,true,2⟩)
  | (5,true) => some (some ⟨false,false,3⟩)
  | _ => none

def I : List Bool := [true,true,true]
def Z : List Bool := [false,true,true]
def O : List Bool := [false,false,false]
def A (R : List Bool) : Z0 := ⟨0,[true,true,true,true],R⟩
def F (n : Nat) (W : List Bool) : Z0 :=
  ⟨5,W.headD false::(rep O n++[false,false,true,true]),W.tail⟩

private theorem enter (W : List Bool) : run0 table 3 (A W) = some (F 0 W) := by rfl
private theorem skip (n : Nat) (R : List Bool) :
    run0 table 3 (F n (Z++R)) = some (F (n+1) R) := by rfl
private theorem scan (n k : Nat) (R : List Bool) :
    run0 table (3*k) (F n (rep Z k++R)) = some (F (n+k) R) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have H := join0 (skip n (rep Z k++R)) (ih (n+1))
    have a : n+1+k=n+(k+1) := by omega
    have b : 3+3*k=3*(k+1) := by omega
    simpa only [rep,List.append_assoc,a,b] using H

private theorem dPacket (L R : List Bool) :
    run0 table 3 ⟨3,O++L,R⟩ = some ⟨3,L,I++R⟩ := by rfl
private theorem clearPair (R : List Bool) :
    run0 table 2 ⟨3,[false,false,true,true],R⟩ =
      some ⟨3,[true,true],[true,true]++R⟩ := by rfl
private theorem turn (R : List Bool) :
    run0 table 2 ⟨3,[true,true],[true,true]++R⟩ = some (A R) := by rfl
private theorem restore (n : Nat) (R : List Bool) :
    run0 table (3*n+4) ⟨3,rep O n++[false,false,true,true],R⟩ =
      some (A (rep I n++R)) := by
  have h1 : run0 table (3*n) ⟨3,rep O n++[false,false,true,true],R⟩ =
      some ⟨3,[false,false,true,true],rep I n++R⟩ := by
    simpa only [List.nil_append] using sweepL table 3 [] [] O I 3 dPacket n [false,false,true,true] R
  have H := join0 (join0 h1 (clearPair (rep I n++R))) (turn (rep I n++R))
  simpa only [show 3*n+2+2=3*n+4 by omega] using H

private theorem carryStart (n : Nat) (R : List Bool) :
    run0 table 1 (F n (I++R)) = some ⟨3,rep O n++[false,false,true,true],Z++R⟩ := by rfl
theorem carry (n : Nat) (R : List Bool) :
    run0 table (6*n+8) (A (rep Z n++I++R)) =
      some (A (rep I n++Z++R)) := by
  have h1 := enter (rep Z n++(I++R))
  have h2 := scan 0 n (I++R)
  simp only [Nat.zero_add] at h2
  have H := join0 (join0 (join0 h1 h2) (carryStart n R)) (restore n (Z++R))
  simpa only [List.append_assoc,show 3+3*n+1+(3*n+4)=6*n+8 by omega] using H

private theorem overflowStart (n : Nat) :
    run0 table 2 (F n []) = some ⟨3,O++(rep O n++[false,false,true,true]),[]⟩ := by rfl
theorem overflow (n : Nat) :
    run0 table (6*n+12) (A (rep Z n)) = some (A (rep I (n+1))) := by
  have h1 := enter (rep Z n++[])
  have h2 := scan 0 n []
  simp only [Nat.zero_add] at h2
  have h3 : run0 table 2 (F n []) = some ⟨3,rep O (n+1)++[false,false,true,true],[]⟩ := by
    simpa only [rep,List.append_assoc] using overflowStart n
  have H := join0 (join0 (join0 h1 h2) h3) (restore (n+1) [])
  simpa only [List.append_nil,show 3+3*n+2+(3*(n+1)+4)=6*n+12 by omega] using H

def countCost : Nat → Nat
  | 0 => 0
  | n+1 => 2*countCost n+6*n+8

theorem countDown (n : Nat) (R : List Bool) :
    run0 table (countCost n) (A (rep I n++R)) = some (A (rep Z n++R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (I++R)
    have h2 := carry n R
    have h3 := ih (Z++R)
    have H := join0 (join0 h1 (by simpa only [List.append_assoc] using h2)) h3
    have e1 : rep I (n+1)++R = rep I n++(I++R) := by rw [← List.append_assoc,rep_snoc]; rfl
    have e2 : rep Z (n+1)++R = rep Z n++(Z++R) := by rw [← List.append_assoc,rep_snoc]; rfl
    rw [e1,e2]
    have t : countCost n+(6*n+8)+countCost n=countCost (n+1) := by simp only [countCost];omega
    simpa only [t] using H

def phase (n : Nat) : Z0 := A (rep I n)
def epoch (n : Nat) : Nat := countCost n+6*n+12

theorem entry : run0 table 7 ⟨0,[],[]⟩ = some (phase 0) := by rfl
theorem growth (n : Nat) : run0 table (epoch n) (phase n) = some (phase (n+1)) := by
  have h1 := countDown n []
  simp only [List.append_nil] at h1
  have H := join0 h1 (overflow n)
  simpa only [phase,epoch,show countCost n+(6*n+12)=countCost n+6*n+12 by omega] using H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table phase 7 epoch entry
    (fun n => by simp only [epoch]; omega) growth m hm

#print axioms carry
#print axioms overflow
#print axioms countDown
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2R1A1LCThreeCell
