import SweepPumping
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace BB6.Agent24Raw45D2ERGrowthSimple
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- The one-hole Raw45 B1=0LC, C1=0RE cylinder with F0 unassigned. -/
def table : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some ⟨true, false, 1⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 1, true => some (some ⟨false, false, 2⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 2, true => some (some ⟨false, true, 4⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true => some (some ⟨true, true, 1⟩)
  | 4, false => some (some ⟨true, true, 5⟩)
  | 4, true => some (some ⟨false, true, 2⟩)
  | 5, true => some (some ⟨true, false, 0⟩)
  | _, _ => none

def P : List Bool := [false,false]
def Q : List Bool := [true,true]
def phase (n : Nat) : Z0 := ⟨2,[false]++rep P n++Q,[]⟩

private theorem dPair (L R : List Bool) :
    run0 table 2 ⟨3,P++L,R⟩ = some ⟨3,L,Q++R⟩ := by rfl
private theorem turn (R : List Bool) :
    run0 table 7 ⟨3,Q,Q++R⟩ = some ⟨2,[true]++Q,[true]++R⟩ := by rfl
private theorem cPair (L R : List Bool) :
    run0 table 2 ⟨2,[true]++L,[true]++Q++R⟩ =
      some ⟨2,[true]++P++L,[true]++R⟩ := by rfl
private theorem finish (L : List Bool) :
    run0 table 2 ⟨2,[true]++L,[true]⟩ = some ⟨2,[false,false,false]++L,[]⟩ := by rfl

theorem entry : run0 table 2 ⟨0,[],[]⟩ = some (phase 0) := by rfl

theorem growth (n : Nat) :
    run0 table (4*n+12) (phase n) = some (phase (n+1)) := by
  have h1 : run0 table 1 (phase n) = some ⟨3,rep P (n+1)++Q,[]⟩ := by rfl
  have h2 : run0 table (2*(n+1)) ⟨3,rep P (n+1)++Q,[]⟩ =
      some ⟨3,Q,rep Q (n+1)⟩ := by
    simpa only [List.nil_append,List.append_nil] using
      sweepL table 3 [] [] P Q 2 dPair (n+1) Q []
  have h3 : run0 table 7 ⟨3,Q,rep Q (n+1)⟩ =
      some ⟨2,[true]++Q,[true]++rep Q n⟩ := turn (rep Q n)
  have h4 : run0 table (2*n) ⟨2,[true]++Q,[true]++rep Q n⟩ =
      some ⟨2,[true]++rep P n++Q,[true]⟩ := by
    simpa only [List.append_nil] using
      sweepR table 2 [true] [true] Q P 2 cPair n Q []
  have h5 : run0 table 2 ⟨2,[true]++rep P n++Q,[true]⟩ =
      some (phase (n+1)) := by
    simpa only [phase,rep,P,List.append_assoc,List.cons_append,List.nil_append] using finish (rep P n++Q)
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  have ht : 1+2*(n+1)+7+2*n+2=4*n+12 := by omega
  simpa only [ht] using H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table phase 2 (fun n => 4*n+12) entry (fun n => by omega) growth m hm

theorem literal_cover (bound : Nat) : Cover (DecidedBelow bound) table :=
  Cover.leaf table (fun m hm => Or.inl (never m hm))

#print axioms entry
#print axioms growth
#print axioms never
#print axioms literal_cover
end BB6.Agent24Raw45D2ERGrowthSimple
