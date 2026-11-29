import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2R1A0REDefect
open BB6Coverage BB6Coverage.Agent31Pump

/-- 1RB0RE_1RC1RA_0RD0LE_1LD1RB_1LF1LC_1LC---
    Candidate original-source proof of alternating-word doubling by defect transport. -/
def table : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨false,true,4⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,true,0⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨false,false,4⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨true,false,5⟩)
  | (4,true) => some (some ⟨true,false,2⟩)
  | (5,false) => some (some ⟨true,false,2⟩)
  | _ => none

def I : List Bool := [true,true]
def Z : List Bool := [true,false]
def F (R : List Bool) : Z0 := ⟨5,[],R⟩
def A (n : Nat) (R : List Bool) : Z0 := ⟨0,[false]++rep I n++[false],R⟩

private theorem first (R : List Bool) :
    run0 table 4 (F (Z++R)) = some (A 1 R) := by rfl
private theorem readPacket (L R : List Bool) :
    run0 table 2 ⟨0,[false]++L,Z++R⟩ =
      some ⟨0,[false]++I++L,R⟩ := by rfl
private theorem readAll (n : Nat) (R : List Bool) :
    run0 table (4+2*n) (F (rep Z (n+1)++R)) = some (A (n+1) R) := by
  have h1 : run0 table 4 (F (rep Z (n+1)++R)) =
      some (A 1 (rep Z n++R)) := by
    simpa only [rep,List.append_assoc] using first (rep Z n++R)
  have h2 : run0 table (2*n) (A 1 (rep Z n++R)) = some (A (n+1) R) := by
    have H := sweepR table 0 [false] [] Z I 2 readPacket n (I++[false]) R
    have e : rep I n++(I++[false]) = I++(rep I n++[false]) := by
      rw [← List.append_assoc,rep_snoc,List.append_assoc]
    simpa only [A,rep,List.nil_append,List.append_nil,List.append_assoc,e] using H
  exact join0 h1 h2

private theorem packet (L R : List Bool) :
    run0 table 2 ⟨2,I++L,R⟩ = some ⟨2,L,Z++R⟩ := by rfl
private theorem packetOdd (L R : List Bool) :
    run0 table 2 ⟨2,[true]++I++L,R⟩ =
      some ⟨2,[true]++L,Z++R⟩ := by rfl
private theorem drainEven (n : Nat) (R : List Bool) :
    run0 table (2*n) ⟨2,rep I n++[false],R⟩ =
      some ⟨2,[false],rep Z n++R⟩ := by
  simpa only [List.nil_append] using sweepL table 2 [] [] I Z 2 packet n [false] R
private theorem drainOdd (n : Nat) (R : List Bool) :
    run0 table (2*n) ⟨2,[true]++rep I n++[false],R⟩ =
      some ⟨2,[true,false],rep Z n++R⟩ := by
  simpa only [List.nil_append,List.cons_append] using sweepL table 2 [true] [] I Z 2 packetOdd n [false] R
private theorem endOdd (R : List Bool) :
    run0 table 2 ⟨2,[true,false],R⟩ = some (F (Z++R)) := by rfl
private theorem defectEnter (n : Nat) (R : List Bool) :
    run0 table 2 (A (n+1) ([false,true]++R)) =
      some ⟨2,[true]++rep I (n+2)++[false],R⟩ := by rfl

/-- A single zero defect consumes one adjacent pair and creates two pairs
    at the other side, independently of the uninspected suffix R. -/
theorem shift (n : Nat) (R : List Bool) :
    run0 table (4*n+12) (F (rep Z (n+1)++[false,true]++R)) =
      some (F (rep Z (n+3)++R)) := by
  have h1 := readAll n ([false,true]++R)
  have h2 := defectEnter n R
  have h3 := drainOdd (n+2) R
  have h4 := endOdd (rep Z (n+2)++R)
  have H := join0 (join0 (join0 h1 h2) h3) h4
  have e : 4+2*n+2+2*(n+2)+2 = 4*n+12 := by omega
  simpa only [e,rep,List.append_assoc] using H

private theorem pureEnter (n : Nat) :
    run0 table 5 (A (n+1) [true,true]) =
      some ⟨2,rep I (n+2)++[false],[true,true]⟩ := by rfl
private theorem pureTurn (R : List Bool) :
    run0 table 7 ⟨2,[false],Z++Z++R⟩ =
      some (F (Z++Z++[false]++R)) := by rfl
def defect (a j : Nat) : Z0 :=
  F (rep Z (a+1)++[false]++rep Z j++[true,true])

theorem beginDefect (n : Nat) :
    run0 table (4*n+20) (F (rep Z (n+1)++[true,true])) =
      some (defect 1 n) := by
  have h1 := readAll n [true,true]
  have h2 := pureEnter n
  have h3 := drainEven (n+2) [true,true]
  have h4 : run0 table 7 ⟨2,[false],rep Z (n+2)++[true,true]⟩ =
      some (defect 1 n) := by
    simpa only [defect,rep,List.append_assoc,List.append_nil] using
      pureTurn (rep Z n++[true,true])
  have H := join0 (join0 (join0 h1 h2) h3) h4
  have e : 4+2*n+5+2*(n+2)+7 = 4*n+20 := by omega
  simpa only [e] using H

def finishCost (a : Nat) : Nat → Nat
  | 0 => 4*a+12
  | j+1 => 4*a+12+finishCost (a+2) j

/-- Complete defect transport for arbitrary left and right alternating lengths. -/
theorem finish (a j : Nat) :
    run0 table (finishCost a j) (defect a j) =
      some (F (rep Z (a+2*j+3)++[true])) := by
  induction j generalizing a with
  | zero =>
    simpa only [finishCost,defect,rep,List.nil_append,Nat.mul_zero,Nat.add_zero,
      List.append_assoc,List.cons_append] using shift a [true]
  | succ j ih =>
    have h1 : run0 table (4*a+12) (defect a (j+1)) =
        some (defect (a+2) j) := by
      simpa only [defect,rep,Z,List.append_assoc,List.cons_append,List.nil_append] using
        shift a ([false]++rep Z j++[true,true])
    have H := join0 h1 (ih (a+2))
    have e : a+2+2*j+3 = a+2*(j+1)+3 := by omega
    simpa only [finishCost,e] using H

private theorem singleEnter (n : Nat) :
    run0 table 12 (A (n+1) [true]) =
      some ⟨2,[true]++rep I (n+3)++[false],[true,true]⟩ := by rfl

theorem growSingle (n : Nat) :
    run0 table (4*n+24) (F (rep Z (n+1)++[true])) =
      some (F (rep Z (n+4)++[true,true])) := by
  have h1 := readAll n [true]
  have h2 := singleEnter n
  have h3 := drainOdd (n+3) [true,true]
  have h4 := endOdd (rep Z (n+3)++[true,true])
  have H := join0 (join0 (join0 h1 h2) h3) h4
  have e : 4+2*n+12+2*(n+3)+2 = 4*n+24 := by omega
  simpa only [e,rep,List.append_assoc] using H

def width : Nat → Nat
  | 0 => 1
  | n+1 => 2*width n+6
def phase (n : Nat) : Z0 := F (rep Z (width n+1)++[true,true])
def period (a : Nat) : Nat := 4*a+20+finishCost 1 a+(4*(2*a+3)+24)

theorem epoch (a : Nat) :
    run0 table (period a) (F (rep Z (a+1)++[true,true])) =
      some (F (rep Z (2*a+6+1)++[true,true])) := by
  have h1 := beginDefect a
  have h2 := finish 1 a
  have e : 1+2*a+3 = 2*a+3+1 := by omega
  rw [e] at h2
  have H := join0 (join0 h1 h2) (growSingle (2*a+3))
  have e' : 2*a+3+4 = 2*a+6+1 := by omega
  simpa only [period,e'] using H

theorem entry : run0 table 14 ⟨0,[],[]⟩ = some (phase 0) := by rfl
theorem growth (n : Nat) :
    run0 table (period (width n)) (phase n) = some (phase (n+1)) := by
  simpa only [phase,width] using epoch (width n)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table phase 14 (fun n => period (width n)) entry
    (fun n => by simp only [period]; omega) growth m hm

#print axioms shift
#print axioms finish
#print axioms epoch
#print axioms never
end BB6.Agent24Raw45D2R1A0REDefect
