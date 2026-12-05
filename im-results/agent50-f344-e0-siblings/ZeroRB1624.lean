import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50ZeroRB1624
open BB6Coverage BB6Coverage.Agent31Pump

/-- 1RB0RC0LA1RA1LD0RE1LE1LF0RB0LD---1LC (sole hole F0). -/
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨false,true,1⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,true => some (some ⟨true,false,2⟩)
  | _,_ => none

abbrev E (l r : List Bool) : Z0 := ⟨4,l,r⟩
abbrev C (l r : List Bool) : Z0 := ⟨2,l,r⟩
abbrev X : List Bool := [true,true,true,true,false,true,false,true,false,true,false,true,false]
abbrev Y : List Bool := [true,false,true,false,true,true,true,false,true,false,true,false,true,false]
abbrev Z : List Bool := [true,false,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false]
abbrev O : List Bool := [false,true,true,true,true,true,true,true,true,true,true,true,false]
abbrev V : List Bool := [true,true,false,true,false,true,false,true,false,true,false,true,true]
abbrev U : List Bool := [true,false,true,false,true,true,true,true]
abbrev W : List Bool := [true,true]
abbrev K1 : List Bool := [true,true,false,true,false,true,false,true,false,true,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,true,true,true]
abbrev K2 : List Bool := [true,true,false,true,false,true,false,true,false,true,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,true,true,true,false,true,false,true,false,true,false,true,false,true,true]

theorem phase1 (r : List Bool) :
    run0 table 17 (E [] (X++r)) = some (E [] (Y++r)) := by rfl

theorem phase2 (r : List Bool) :
    run0 table 65 (E [] (Y++X++r)) = some (E [] (Z++r)) := by rfl

theorem prepare (j : Nat) (r : List Bool) :
    run0 table 82 (E [] (rep X (j+2)++r)) =
      some (E [] (Z++rep X j++r)) := by
  have h1 := phase1 (X++rep X j++r)
  have h2 := phase2 (rep X j++r)
  have h1' : run0 table 17 (E [] (rep X (j+2)++r)) =
      some (E [] (Y++X++(rep X j++r))) := by
    simpa only [rep,List.append_assoc] using h1
  have h2' : run0 table 65 (E [] (Y++X++(rep X j++r))) =
      some (E [] (Z++rep X j++r)) := by
    simpa only [List.append_assoc] using h2
  exact join0 h1' h2'

theorem frontEmpty (r : List Bool) :
    run0 table 79 (E [] (Z++X++r)) = some (E ([false]++O) (Z++r)) := by rfl

theorem front (l r : List Bool) :
    run0 table 79 (E ([false]++l) (Z++X++r)) =
      some (E ([false]++O++l) (Z++r)) := by rfl

theorem back (l r : List Bool) :
    run0 table 17 (C ([false]++O++l) r) =
      some (C ([false]++l) (V++r)) := by rfl

theorem term1 (l : List Bool) :
    run0 table 144 (E ([false]++l) (Z++W)) =
      some (C ([false]++l) K1) := by rfl

theorem term2 (l : List Bool) :
    run0 table 194 (E ([false]++l) (Z++U)) =
      some (C ([false]++l) K2) := by rfl

theorem finish (r : List Bool) :
    run0 table 2 (C [false] r) = some (E [] (W++r)) := by rfl

theorem forward (n : Nat) (r : List Bool) :
    run0 table (79*(n+1)) (E [] (Z++rep X (n+1)++r)) =
      some (E ([false]++rep O (n+1)) (Z++r)) := by
  have h1 := frontEmpty (rep X n++r)
  have h1' : run0 table 79 (E [] (Z++rep X (n+1)++r)) =
      some (E ([false]++O) (Z++rep X n++r)) := by
    simpa only [rep,List.append_assoc] using h1
  have h2 := sweepR table 4 [false] Z X O 79 front n O r
  have h := join0 h1' h2
  have ho : [false]++rep O n++O = [false]++rep O (n+1) := by
    rw [List.append_assoc,rep_snoc]
    rfl
  rw [ho,show 79+79*n=79*(n+1) by omega] at h
  exact h

theorem backward (n : Nat) (r : List Bool) :
    run0 table (17*n) (C ([false]++rep O n) r) =
      some (C [false] (rep V n++r)) := by
  have h := sweepL table 2 [false] [] O V 17 (by
    intro l r
    simpa only [List.nil_append] using back l r) n [] r
  simpa only [List.append_nil,List.nil_append] using h

theorem rotateW (n : Nat) : W++rep V n = rep X n++W := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      W++rep V (n+1) = (W++V)++rep V n := by simp only [rep,List.append_assoc]
      _ = (X++W)++rep V n := by rfl
      _ = X++(W++rep V n) := by rw [List.append_assoc]
      _ = X++(rep X n++W) := by rw [ih]
      _ = rep X (n+1)++W := by simp only [rep,List.append_assoc]

theorem repAdd (n a : Nat) : rep X (n+a) = rep X n++rep X a := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [show n+1+a=n+a+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem sweep1 (n : Nat) :
    run0 table (146+96*(n+1)) (E [] (Z++rep X (n+1)++W)) =
      some (E [] (rep X (n+3)++U)) := by
  have h1 := forward n W
  have h2 := term1 (rep O (n+1))
  have h3 := backward (n+1) K1
  have h4 := finish (rep V (n+1)++K1)
  have h := join0 (join0 (join0 h1 h2) h3) h4
  have hout : W++(rep V (n+1)++K1) = rep X (n+3)++U := by
    rw [← List.append_assoc,rotateW,List.append_assoc]
    have hk : W++K1 = rep X 2++U := by rfl
    rw [hk,← List.append_assoc,← repAdd]
  rw [hout,show 79*(n+1)+144+17*(n+1)+2=146+96*(n+1) by omega] at h
  exact h

theorem sweep2 (n : Nat) :
    run0 table (196+96*(n+1)) (E [] (Z++rep X (n+1)++U)) =
      some (E [] (rep X (n+4)++W)) := by
  have h1 := forward n U
  have h2 := term2 (rep O (n+1))
  have h3 := backward (n+1) K2
  have h4 := finish (rep V (n+1)++K2)
  have h := join0 (join0 (join0 h1 h2) h3) h4
  have hout : W++(rep V (n+1)++K2) = rep X (n+4)++W := by
    rw [← List.append_assoc,rotateW,List.append_assoc]
    have hk : W++K2 = rep X 3++W := by rfl
    rw [hk,← List.append_assoc,← repAdd]
  rw [hout,show 79*(n+1)+194+17*(n+1)+2=196+96*(n+1) by omega] at h
  exact h

def family (n : Nat) : Z0 := E [] (rep X (n+3)++W)

theorem first : run0 table 947 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem growth (n : Nat) :
    run0 table (698+192*n) (family n) = some (family (n+1)) := by
  have h1 := prepare (n+1) W
  have h2 := sweep1 n
  have h3 := prepare (n+1) U
  have h4 := sweep2 n
  have h := join0 (join0 (join0 h1 h2) h3) h4
  rw [show 82+(146+96*(n+1))+82+(196+96*(n+1))=698+192*n by omega] at h
  exact h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 947 (fun n => 698+192*n) first
    (by intro n; omega) growth m hm

#print axioms growth
#print axioms never
end BB6.Agent50ZeroRB1624
