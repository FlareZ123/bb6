import SweepPumping
import WeightedTNF

set_option maxHeartbeats 0
namespace BB6.Agent38Raw44B10LB67
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

/- v=false: literal 6, 1RB1RE_1RC0LB_0RD0LA_1LD1LB_1LF0RF_---1RA.
   v=true:  literal 7, 1RB1RE_1RC0LB_0RD0LA_1LD1LB_1RE0RF_---1RA.
   Source candidate, paper proof in Raw44-0LB-6-7.md. -/
def table (v : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => if v then some (some ⟨true,true,4⟩) else some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

abbrev P : List Bool := [true,true,false]
abbrev T : List Bool := [true,true,true]
abbrev TT : List Bool := [true,true]
def o (n : Nat) := rep [true] n

theorem rep_add' (W : List Bool) (a b : Nat) :
    rep W (a+b) = rep W a ++ rep W b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem ones_add (a b : Nat) : o a++o b = o (a+b) :=
  (rep_add' [true] a b).symm

theorem triple_ones (n : Nat) : rep T n = o (3*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      rep T (n+1) = T++rep T n := rfl
      _ = o 3++o (3*n) := by rw [ih]
      _ = o (3*(n+1)) := by rw [ones_add]; congr 1; omega

def startCost (v : Bool) : Nat := if v then 1 else 3
def entryCost (v : Bool) : Nat := if v then 408 else 424
def stage (n : Nat) : Z0 := ⟨4,[false,true],o (3*n+2)⟩
def clock (v : Bool) (n : Nat) := startCost v+3*n+8+7*(n+1)+10

theorem prep (v : Bool) (R : List Bool) :
    run0 (table v) (startCost v) ⟨4,[false,true],[true]++R⟩ =
      some ⟨4,T,R⟩ := by cases v <;> rfl

theorem right3 (v : Bool) (L R : List Bool) :
    run0 (table v) 3 ⟨4,[true]++L,T++R⟩ =
      some ⟨4,[true]++P++L,R⟩ := by cases v <;> rfl

theorem turn8 (v : Bool) (L : List Bool) :
    run0 (table v) 8 ⟨4,[true]++L,[true]⟩ =
      some ⟨1,P++L,T⟩ := by cases v <;> rfl

theorem left7 (v : Bool) (L R : List Bool) :
    run0 (table v) 7 ⟨1,P++L,R⟩ = some ⟨1,L,T++R⟩ :=
  by cases v <;> rfl

theorem finish10 (v : Bool) (R : List Bool) :
    run0 (table v) 10 ⟨1,TT,T++R⟩ =
      some ⟨4,[false,true],o 5++R⟩ := by cases v <;> rfl

theorem growth (v : Bool) (n : Nat) :
    run0 (table v) (clock v n) (stage n) = some (stage (n+2)) := by
  have h1 := prep v (o (3*n+1))
  have h2 := sweepR (table v) 4 [true] [] T P 3 (right3 v) n TT [true]
  have hr : rep T n++[true] = o (3*n+1) := by
    rw [triple_ones]
    exact ones_add (3*n) 1
  simp only [List.nil_append,hr] at h2
  have h3 := turn8 v (rep P n++TT)
  have h3' : run0 (table v) 8 ⟨4,[true]++rep P n++TT,[true]⟩ =
      some ⟨1,rep P (n+1)++TT,T⟩ := by
    simpa only [rep,List.append_assoc] using h3
  have h4 := sweepL (table v) 1 [] [] P T 7 (left7 v) (n+1) TT T
  simp only [List.nil_append,rep_snoc T (n+1)] at h4
  have h5 := finish10 v (rep T (n+1))
  have H := join0 (join0 (join0 (join0 h1 h2) h3') h4) h5
  have hf : o 5++rep T (n+1) = o (3*(n+2)+2) := by
    rw [triple_ones,ones_add,show 5+3*(n+1)=3*(n+2)+2 by omega]
  simpa only [clock,stage,hf] using H

theorem entry (v : Bool) :
    run0 (table v) (entryCost v) ⟨0,[],[]⟩ = some (stage 8) :=
  by cases v <;> decide

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (fun k => stage (8+2*k)) (entryCost v)
    (fun k => clock v (8+2*k)) (entry v)
    (by intro k; unfold clock; omega)
    (by intro k; rw [show 8+2*(k+1)=8+2*k+2 by omega]; exact growth v (8+2*k)) m hm

theorem cover (v : Bool) (B : Nat) : Cover (WeightedBound B) (table v) := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never v m hm)

#print axioms growth
#print axioms never
#print axioms cover
end BB6.Agent38Raw44B10LB67
