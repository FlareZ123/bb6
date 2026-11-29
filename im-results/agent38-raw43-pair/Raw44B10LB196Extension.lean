import SweepPumping
import WeightedTNF
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace BB6.Agent38Raw44B10LB196Extension
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

inductive Kind where
  | m197 | m198 | m201 | m202 | m174
  deriving DecidableEq

def table (v : Kind) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => match v with
    | .m174 => some (some ⟨false,false,5⟩)
    | _ => some (some ⟨true,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => match v with
    | .m197 => some (some ⟨true,false,1⟩)
    | .m198 => some (some ⟨true,false,2⟩)
    | .m201 => some (some ⟨false,true,3⟩)
    | .m202 => some (some ⟨true,true,2⟩)
    | .m174 => some (some ⟨true,false,3⟩)
  | 5,true => match v with
    | .m197 | .m198 => some (some ⟨false,true,0⟩)
    | .m174 => some (some ⟨true,true,5⟩)
    | _ => some (some ⟨true,false,5⟩)
  | _,_ => none

abbrev P : List Bool := [true,false,false,false,true,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,false,false,false,false,false,true,true,true]
abbrev U : List Bool := [false,false,true,true,true]
abbrev V : List Bool := [true,true,false]
abbrev W : List Bool := [true,true,true,true,false]
abbrev K : List Bool := [true,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true]
abbrev C : List Bool := [true,true,true,false,true,true,true,false]
abbrev D : List Bool := [false,false,false,false,false,true,true,true,false]
abbrev T : List Bool := [true,true,true,true,true]
abbrev G : List Bool := [true,true,true]
abbrev H : List Bool := [true,false]
abbrev J : List Bool := [true,false,true]
def tier (v : Kind) : Nat := match v with
  | .m202 => 0
  | .m198 => 2
  | _ => 1
def prepCost (v : Kind) : Nat := 165+28*tier v
def rightCost (v : Kind) : Nat := 9+2*tier v
def turnACost (v : Kind) : Nat := 46+8*tier v
def turnBCost (v : Kind) : Nat := 32+2*tier v
def entryCost (v : Kind) : Nat := 1631+208*tier v

def A (k : Nat) : Z0 := ⟨4,J,P++rep U (k+2)++C++rep V k++T⟩
def B (k : Nat) : Z0 := ⟨4,J,P++rep U (k+2)++D++rep V (k+1)++T⟩

theorem prep (v : Kind) (R : List Bool) :
    run0 (table v) (prepCost v) ⟨4,J,P++R⟩ = some ⟨4,H++K,U++R⟩ :=
  by cases v <;> rfl

theorem rightRule (v : Kind) (L R : List Bool) :
    run0 (table v) (rightCost v) ⟨4,H++L,U++R⟩ = some ⟨4,H++W++L,R⟩ :=
  by cases v <;> rfl

theorem turnA (v : Kind) (L R : List Bool) :
    run0 (table v) (turnACost v) ⟨4,H++L,U++C++R⟩ =
      some ⟨1,L,G++D++V++R⟩ := by cases v <;> rfl

theorem turnB (v : Kind) (L R : List Bool) :
    run0 (table v) (turnBCost v) ⟨4,H++L,U++D++R⟩ =
      some ⟨1,L,G++U++C++R⟩ := by cases v <;> rfl

theorem leftRule (v : Kind) (L R : List Bool) :
    run0 (table v) 9 ⟨1,W++L,G++R⟩ = some ⟨1,L,G++U++R⟩ :=
  by cases v <;> rfl

theorem finish (v : Kind) (R : List Bool) :
    run0 (table v) 45 ⟨1,K,G++R⟩ = some ⟨4,J,P++R⟩ :=
  by cases v <;> rfl

theorem preSweep (v : Kind) (n : Nat) (R : List Bool) :
    run0 (table v) (prepCost v+rightCost v*n) ⟨4,J,P++rep U n++R⟩ =
      some ⟨4,H++rep W n++K,U++R⟩ := by
  have h1 := prep v (rep U n++R)
  have hc : U++rep U n = rep U n++U := (rep_snoc U n).symm
  have h1' : run0 (table v) (prepCost v) ⟨4,J,P++rep U n++R⟩ =
      some ⟨4,H++K,rep U n++(U++R)⟩ := by
    have hr : U++(rep U n++R) = rep U n++(U++R) := by
      rw [← List.append_assoc,hc,List.append_assoc]
    simpa only [List.append_assoc,hr] using h1
  have h2 := sweepR (table v) 4 H [] U W (rightCost v) (rightRule v) n K (U++R)
  simp only [List.nil_append] at h2
  exact join0 h1' h2

theorem postSweep (v : Kind) (n : Nat) (R : List Bool) :
    run0 (table v) (9*n+45) ⟨1,rep W n++K,G++R⟩ =
      some ⟨4,J,P++rep U n++R⟩ := by
  have h1 := sweepL (table v) 1 [] G W U 9 (leftRule v) n K R
  simp only [List.nil_append] at h1
  have h2 := finish v (rep U n++R)
  simpa only [List.append_assoc] using join0 h1 h2

def clockA (v : Kind) (k : Nat) :=
  prepCost v+rightCost v*(k+2)+turnACost v+(9*(k+2)+45)
def clockB (v : Kind) (k : Nat) :=
  prepCost v+rightCost v*(k+2)+turnBCost v+(9*(k+2)+45)

theorem growthA (v : Kind) (k : Nat) :
    run0 (table v) (clockA v k) (A k) = some (B k) := by
  have h1 := preSweep v (k+2) (C++rep V k++T)
  have h2 := turnA v (rep W (k+2)++K) (rep V k++T)
  have h3 := postSweep v (k+2) (D++rep V (k+1)++T)
  have h2' : run0 (table v) (turnACost v)
      ⟨4,H++rep W (k+2)++K,U++(C++rep V k++T)⟩ =
      some ⟨1,rep W (k+2)++K,G++(D++rep V (k+1)++T)⟩ := by
    simpa only [rep,List.append_assoc] using h2
  simpa only [A,B,clockA,List.append_assoc] using join0 (join0 h1 h2') h3

theorem growthB (v : Kind) (k : Nat) :
    run0 (table v) (clockB v k) (B k) = some (A (k+1)) := by
  have h1 := preSweep v (k+2) (D++rep V (k+1)++T)
  have h2 := turnB v (rep W (k+2)++K) (rep V (k+1)++T)
  have h2' : run0 (table v) (turnBCost v)
      ⟨4,H++rep W (k+2)++K,U++(D++rep V (k+1)++T)⟩ =
      some ⟨1,rep W (k+2)++K,G++(U++C++rep V (k+1)++T)⟩ := by
    simpa only [List.append_assoc] using h2
  have h3 := postSweep v (k+2) (U++C++rep V (k+1)++T)
  have he : rep U (k+2)++(U++C++rep V (k+1)++T) =
      rep U ((k+1)+2)++C++rep V (k+1)++T := by
    calc
      _ = (rep U (k+2)++U)++C++rep V (k+1)++T := by simp only [List.append_assoc]
      _ = _ := by rw [rep_snoc,show k+2+1=k+1+2 by omega]
  simpa only [B,A,clockB,List.append_assoc,he] using join0 (join0 h1 h2') h3

theorem entry (v : Kind) :
    run0 (table v) (entryCost v) ⟨0,[],[]⟩ = some (A 0) :=
  by cases v <;> decide

theorem never (v : Kind) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) A (entryCost v)
    (fun k => clockA v k+clockB v k) (entry v)
    (by intro k; unfold clockA clockB; omega)
    (by intro k; exact join0 (growthA v k) (growthB v k)) m hm

theorem cover (v : Kind) (b : Nat) : Cover (WeightedBound b) (table v) := by
  apply Cover.leaf
  intro m hm
  exact weighted_never b m (never v m hm)

#print axioms growthA
#print axioms growthB
#print axioms never
#print axioms cover
end BB6.Agent38Raw44B10LB196Extension
