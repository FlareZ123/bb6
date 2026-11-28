import SweepPumping
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace BB6.Agent24Raw45D2ERGrowthDouble
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- Raw45 B1=0LC, C1=0RE; E1 remains arbitrary. -/
def table : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨true, false, 5⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 2⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨false, true, 4⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, true, 1⟩)
  | 4, false => some (some ⟨false, false, 5⟩)
  | 5, false => some (some ⟨false, false, 0⟩)
  | 5, true => some (some ⟨false, false, 1⟩)
  | _, _ => none

def L0 : List Bool := [false,false,true,true,true,true,false,true,true,false,true]
def Ld : List Bool := [false,false,true,true,false,true]
def Lb : List Bool := [false,true,false,true,true,false,true,true,false,true]
def P : List Bool := [true,true,false,true,true,false,true]
def W : List Bool := [true,false,true,false,false,true]
def Q : List Bool := [false]++W
def Qr : List Bool := W++[false]
def T : List Bool := [true,false,false,true]
def U : List Bool := [false]++T
def V : List Bool := W++[true]
def phase (n : Nat) : Z0 := ⟨3,L0++rep P n,[]⟩

private theorem initial (L : List Bool) :
    run0 table 11 ⟨3,L0++L,[]⟩ = some ⟨3,Ld++L,U⟩ := by rfl
private theorem lpacket (L R : List Bool) :
    run0 table 13 ⟨3,Ld++P++L,R⟩ = some ⟨3,Ld++L,Q++R⟩ := by rfl
private theorem turn (R : List Bool) :
    run0 table 27 ⟨3,Ld,[false]++R⟩ = some ⟨1,Lb,R⟩ := by rfl
private theorem rpacket (L R : List Bool) :
    run0 table 15 ⟨1,Lb++L,Qr++R⟩ = some ⟨1,Lb++P++L,R⟩ := by rfl
private theorem middle (L : List Bool) :
    run0 table 11 ⟨1,Lb++L,T⟩ = some ⟨3,Ld++P++L,[true]⟩ := by rfl
private theorem finish (L : List Bool) :
    run0 table 22 ⟨1,Lb++L,V⟩ = some ⟨3,L0++P++L,[]⟩ := by rfl

private theorem rotation (n : Nat) (R : List Bool) :
    rep Q n ++ ([false]++R) = [false]++(rep Qr n++R) := by
  have h := congrArg (fun l : List Bool => l++R) (rotate false W n)
  simpa only [Q,Qr,List.append_assoc] using h.symm

private theorem leftSweep (n : Nat) (R : List Bool) :
    run0 table (13*n) ⟨3,Ld++rep P n,R⟩ = some ⟨3,Ld,rep Q n++R⟩ := by
  simpa only [List.append_nil,List.nil_append] using
    sweepL table 3 Ld [] P Q 13 lpacket n [] R
private theorem rightSweep (n : Nat) (R : List Bool) :
    run0 table (15*n) ⟨1,Lb,rep Qr n++R⟩ = some ⟨1,Lb++rep P n,R⟩ := by
  simpa only [List.append_nil,List.nil_append] using
    sweepR table 1 Lb [] Qr P 15 rpacket n [] R

theorem entry : run0 table 58 ⟨0,[],[]⟩ = some (phase 0) := by rfl

/-- Exact double sweep recurrence: 56*n+111 primitive moves, adding one
    seven-bit block P. Every computation avoids the unassigned E1 row. -/
theorem growth (n : Nat) :
    run0 table (56*n+111) (phase n) = some (phase (n+1)) := by
  have h1 : run0 table 11 (phase n) = some ⟨3,Ld++rep P n,U⟩ := initial _
  have h2 := leftSweep n U
  have h3 : run0 table 27 ⟨3,Ld,rep Q n++U⟩ = some ⟨1,Lb,rep Qr n++T⟩ := by
    rw [show U=[false]++T by rfl,rotation]
    exact turn _
  have h4 := rightSweep n T
  have h5 : run0 table 11 ⟨1,Lb++rep P n,T⟩ = some ⟨3,Ld++rep P (n+1),[true]⟩ := by
    simpa only [rep,List.append_assoc] using middle (rep P n)
  have h6 := leftSweep (n+1) [true]
  have h7 : run0 table 27 ⟨3,Ld,rep Q (n+1)++[true]⟩ = some ⟨1,Lb,rep Qr n++V⟩ := by
    have hq : rep Q (n+1) = rep Q n ++ Q := (rep_snoc Q n).symm
    rw [hq,List.append_assoc,show Q++[true]=[false]++V by rfl,rotation]
    exact turn _
  have h8 := rightSweep n V
  have h9 : run0 table 22 ⟨1,Lb++rep P n,V⟩ = some (phase (n+1)) := by
    simpa only [phase,rep,List.append_assoc] using finish (rep P n)
  have H := join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6) h7) h8) h9
  have ht : 11+13*n+27+15*n+11+13*(n+1)+27+15*n+22=56*n+111 := by omega
  simpa only [ht] using H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table phase 58 (fun n => 56*n+111) entry (fun n => by omega) growth m hm

theorem literal_cover (bound : Nat) : Cover (DecidedBelow bound) table :=
  Cover.leaf table (fun m hm => Or.inl (never m hm))

#print axioms entry
#print axioms growth
#print axioms never
#print axioms literal_cover
end BB6.Agent24Raw45D2ERGrowthDouble
