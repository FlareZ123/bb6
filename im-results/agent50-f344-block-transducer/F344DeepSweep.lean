import F344OffpathSweep
import Lean.Elab.Tactic.Omega
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50F344DeepSweep
open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent50F344OffpathSweep (P H U family fam rep_rotate rotP)

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 1,true => some (some ⟨true,false,3⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨false,false,1⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,true,5⟩)
  | _,_ => none

def A : List Bool := [false,true,false]
def B : List Bool := [true,false,false,true,true,false]
def D : List Bool := [false,false,true,true,false,true]
def K : List Bool := [true,false,false,true]

theorem first : run0 table 28 ⟨0,[],[]⟩ = some (fam 0) := by rfl

theorem start (R : List Bool) : run0 table 6 ⟨4,[],P++P++R⟩ =
    some ⟨4,A++K,R⟩ := by rfl

theorem rightOne (L R : List Bool) : run0 table 6 ⟨4,A++L,(P++P)++R⟩ =
    some ⟨4,A++B++L,R⟩ := by rfl

theorem turn (L : List Bool) : run0 table 9 ⟨4,A++L,U⟩ =
    some ⟨4,[true,false,false,true,true,false]++L,U⟩ := by rfl

theorem leftOne (L R : List Bool) : run0 table 10 ⟨4,[true]++D++L,R⟩ =
    some ⟨4,[true]++L,(P++P)++R⟩ := by rfl

theorem leftFinal (R : List Bool) : run0 table 7 ⟨4,[true]++H,R⟩ =
    some ⟨4,[true],P++R⟩ := by rfl

theorem endTurn (R : List Bool) : run0 table 7 ⟨4,[true],U++R⟩ =
    some ⟨4,[],P++U++R⟩ := by rfl

theorem finish (k : Nat) : run0 table 7 ⟨4,[true],rep P k++U⟩ = some (family (k+1)) := by
  have h := endTurn (rep BB6.Agent50F344OffpathSweep.J k)
  rw [List.append_assoc P U _, ← rotP k] at h
  simpa only [family,rep,List.append_assoc] using h

theorem rightMany (n : Nat) : run0 table (6*(n+1)) (fam n) =
    some ⟨4,A++rep B n++K,U⟩ := by
  have h0 := start (rep (P++P) n++U)
  have h1 := sweepR table 4 A [] (P++P) B 6 rightOne n K U
  simp only [List.nil_append] at h1
  have h := join0 h0 h1
  rw [show 6+6*n=6*(n+1) by omega] at h
  simpa only [fam,family,BB6.Agent50F344OffpathSweep.rep_double,show 2*n+2=2*(n+1) by omega,rep,List.append_assoc] using h

theorem rotateB (n : Nat) : B++(rep B n++K) = [true]++rep D (n+1)++H := by
  have h := rep_rotate [true] [false,false,true,true,false] (n+1)
  change rep B (n+1) ++ [true] = [true] ++ rep D (n+1) at h
  unfold K
  change B++(rep B n++([true]++H)) = _
  rw [← List.append_assoc (rep B n) [true] H,← List.append_assoc B (rep B n++[true]) H,← List.append_assoc B (rep B n) [true]]
  exact congrArg (fun x => x++H) h

theorem growth (n : Nat) : run0 table (16*n+39) (fam n) = some (fam (n+1)) := by
  have h0 := rightMany n
  have h1 : run0 table 9 ⟨4,A++rep B n++K,U⟩ =
      some ⟨4,[true]++rep D (n+1)++H,U⟩ := by
    have h := turn (rep B n++K)
    change run0 table 9 ⟨4,A++(rep B n++K),U⟩ = some ⟨4,B++(rep B n++K),U⟩ at h
    rw [rotateB] at h
    simpa only [List.append_assoc] using h
  have h2 := sweepL table 4 [true] [] D (P++P) 10 leftOne (n+1) H U
  simp only [List.nil_append,BB6.Agent50F344OffpathSweep.rep_double] at h2
  have h3 := leftFinal (rep P (2*(n+1))++U)
  have h3' : run0 table 7 ⟨4,[true]++H,rep P (2*(n+1))++U⟩ =
      some ⟨4,[true],rep P (2*(n+1)+1)++U⟩ := by
    simpa only [rep,List.append_assoc] using h3
  have h4 := finish (2*(n+1)+1)
  have h := join0 (join0 (join0 (join0 h0 h1) h2) h3') h4
  rw [show 6*(n+1)+9+10*(n+1)+7+7=16*n+39 by omega] at h
  simpa only [fam,show 2*(n+1)+1+1=2*(n+1)+2 by omega] using h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table fam 28 (fun n => 16*n+39) first (by intro n; omega) growth m hm

#print axioms first
#print axioms growth
#print axioms never
end BB6.Agent50F344DeepSweep
