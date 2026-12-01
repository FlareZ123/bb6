import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30OneLCOneRBSweep
open BB6Coverage BB6Coverage.Agent31Pump

/-- Literal 1RB0LA1RC0RE0RD1LC1LB1RB0RF0LD1RA---. F1 is unassigned. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,1⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | _,_ => none

def P : List Bool := [false,false,false,false,false,false,true]
def Q : List Bool := [false,true,true,false,true,false,true]
def lp : List Bool := [true,true]
def rp : List Bool := [true,true,true,false,false,false,false,true]
def S1 : List Bool := [false,false,true]
def S2 : List Bool := [false,false,false,false,true]

def phase (n : Nat) (S : List Bool) : Z0 :=
  ⟨2,[],lp++rep P (n+1)++S⟩

theorem rightOne (L R : List Bool) :
    run0 table 35 ⟨1,lp++L,P++R⟩ = some ⟨1,lp++Q++L,R⟩ := by rfl

theorem leftOne (L R : List Bool) :
    run0 table 37 ⟨2,Q++L,rp++R⟩ = some ⟨2,L,rp++P++R⟩ := by rfl

theorem turn1 (L : List Bool) :
    run0 table 63 ⟨1,lp++Q++L,S1⟩ = some ⟨2,L,rp++S2⟩ := by rfl

theorem turn2 (L : List Bool) :
    run0 table 97 ⟨1,lp++Q++L,S2⟩ = some ⟨2,L,rp++P⟩ := by rfl

theorem turn3 (L : List Bool) :
    run0 table 115 ⟨1,lp++L,P⟩ = some ⟨2,Q++L,rp++S1⟩ := by rfl

theorem finish (R : List Bool) :
    run0 table 11 ⟨2,[false],rp++R⟩ = some ⟨2,[],lp++P++R⟩ := by rfl

theorem right (n : Nat) (S : List Bool) :
    run0 table (2+35*(n+1)) (phase n S) =
      some ⟨1,lp++rep Q (n+1)++[false],S⟩ := by
  have h : run0 table 2 (phase n S) =
      some ⟨1,lp++[false],rep P (n+1)++S⟩ := by rfl
  have g := sweepR table 1 lp [] P Q 35 (by intro L R; exact rightOne L R)
    (n+1) [false] S
  exact join0 h g

theorem leftFinish (n : Nat) (S : List Bool) :
    run0 table (37*n+11) ⟨2,rep Q n++[false],rp++S⟩ =
      some (phase n S) := by
  have h := sweepL table 2 [] rp Q P 37 (by intro L R; exact leftOne L R)
    n [false] S
  have g := finish (rep P n++S)
  have hg := join0 h (by simpa only [List.append_assoc,List.nil_append] using g)
  simpa only [phase,rep,List.append_assoc,List.nil_append] using hg

def cost1 (n : Nat) : Nat := (2+35*(n+1))+63+(37*n+11)
def cost2 (n : Nat) : Nat := (2+35*(n+1))+97+(37*n+11)
def cost3 (n : Nat) : Nat := (2+35*(n+1))+115+(37*(n+2)+11)

theorem phase1 (n : Nat) :
    run0 table (cost1 n) (phase n S1) = some (phase n S2) := by
  have h := turn1 (rep Q n++[false])
  have g : run0 table 63 ⟨1,lp++rep Q (n+1)++[false],S1⟩ =
      some ⟨2,rep Q n++[false],rp++S2⟩ := by
    simpa only [rep,List.append_assoc] using h
  exact join0 (join0 (right n S1) g) (leftFinish n S2)

theorem phase2 (n : Nat) :
    run0 table (cost2 n) (phase n S2) = some (phase n P) := by
  have h := turn2 (rep Q n++[false])
  have g : run0 table 97 ⟨1,lp++rep Q (n+1)++[false],S2⟩ =
      some ⟨2,rep Q n++[false],rp++P⟩ := by
    simpa only [rep,List.append_assoc] using h
  exact join0 (join0 (right n S2) g) (leftFinish n P)

theorem phase3 (n : Nat) :
    run0 table (cost3 n) (phase n P) = some (phase (n+2) S1) := by
  have h := turn3 (rep Q (n+1)++[false])
  have g : run0 table 115 ⟨1,lp++rep Q (n+1)++[false],P⟩ =
      some ⟨2,rep Q (n+2)++[false],rp++S1⟩ := by
    simpa only [rep,List.append_assoc] using h
  exact join0 (join0 (right n P) g) (leftFinish (n+2) S1)

def family (k : Nat) : Z0 := phase (2*k+1) S1
theorem entry : run0 table 297 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem growth (k : Nat) :
    run0 table (432*k+709) (family k) = some (family (k+1)) := by
  have h := join0 (join0 (phase1 (2*k+1)) (phase2 (2*k+1))) (phase3 (2*k+1))
  have hc : cost1 (2*k+1)+cost2 (2*k+1)+cost3 (2*k+1)=432*k+709 := by
    unfold cost1 cost2 cost3
    omega
  rw [hc,show 2*k+1+2=2*(k+1)+1 by omega] at h
  exact h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 297 (fun k => 432*k+709) entry
    (by intro k; omega) growth m hm

#print axioms phase3
#print axioms growth
#print axioms never
end BB6.Agent32Raw30OneLCOneRBSweep
