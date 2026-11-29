import SweepPumping
import WeightedTNF

set_option maxHeartbeats 0
namespace BB6.Agent16Raw44B10RA149
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,false,4⟩)
  | _,_ => none

abbrev X : List Bool := [false,true]
abbrev Y : List Bool := [true,false]
abbrev P : List Bool := X++X

theorem rep_add' (W : List Bool) (a b : Nat) : rep W (a+b) = rep W a ++ rep W b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem rotX (n : Nat) : [false] ++ rep Y n = rep X n ++ [false] := rotate false [true] n
theorem rotY (n : Nat) : [true] ++ rep X n = rep Y n ++ [true] := rotate true [false] n

theorem Astart (R : List Bool) : run0 table 3 ⟨4,[],X++R⟩ = some ⟨0,[false,false,true],[true]++R⟩ := rfl

theorem rightY (L R : List Bool) : run0 table 2 ⟨0,[false,false]++L,Y++R⟩ = some ⟨0,[false,false]++Y++L,R⟩ := rfl

theorem leftX (L R : List Bool) : run0 table 2 ⟨4,X++L,R⟩ = some ⟨4,L,X++R⟩ := rfl

theorem startSweep (j : Nat) (R : List Bool) :
    run0 table (3+2*j) ⟨4,[],rep X (j+1)++R⟩ = some ⟨0,[false,false]++rep Y j++[true],[true]++R⟩ := by
  have h1 := Astart (rep X j++R)
  have h2 := sweepR table 0 [false,false] [] Y Y 2 rightY j [true] ([true]++R)
  simp only [List.nil_append] at h2
  have hr : [true]++(rep X j++R) = rep Y j++([true]++R) := by
    rw [←List.append_assoc,rotY,List.append_assoc]
  rw [hr] at h1
  have H := join0 h1 h2
  simpa only [rep,List.append_assoc] using H

theorem xLeft (j : Nat) : [false,true,false]++rep Y j++[true] = rep X (j+2) := by
  change X++[false]++rep Y j++[true] = _
  rw [List.append_assoc X [false] (rep Y j),rotX]
  simp only [List.append_assoc]
  change X++(rep X j++X) = _
  rw [rep_snoc]; rfl


def o (n : Nat) : List Bool := rep [true] n

def stage (n m : Nat) : Z0 := ⟨4,X++rep Y (2*n)++[true],[false]++o (m+1)++[false]⟩
def U (j k : Nat) (R : List Bool) : Z0 := ⟨4,[],rep X (j+1)++[false]++rep X (2*k)++[false,false,true]++R⟩
def V (j k : Nat) (R : List Bool) : Z0 := ⟨4,[],rep X (j+4)++[true]++rep X (2*k)++[false,false,true]++R⟩

theorem leftY (L R : List Bool) : run0 table 2 ⟨4,Y++L,R⟩ = some ⟨4,L,Y++R⟩ := rfl
theorem lastY (R : List Bool) : run0 table 2 ⟨4,[true],R⟩ = some ⟨4,[],Y++R⟩ := rfl
theorem prepTurn (R : List Bool) : run0 table 4 ⟨4,[],Y++R⟩ = some ⟨4,X,[false,false]++R⟩ := rfl

theorem prepare (n : Nat) (R : List Bool) :
    run0 table (4*n+10) ⟨4,X++rep Y (2*n)++[true],R⟩ = some (U 0 n R) := by
  have h1 := leftX (rep Y (2*n)++[true]) R
  have h2 := sweepL table 4 [] [] Y Y 2 leftY (2*n) [true] (X++R)
  simp only [List.nil_append] at h2
  have h3 := lastY (rep Y (2*n)++(X++R))
  have h4 := prepTurn (rep Y (2*n)++(X++R))
  have h5 := leftX [] ([false,false]++(rep Y (2*n)++(X++R)))
  have G := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  have hr : [false,false]++(rep Y (2*n)++(X++R)) = [false]++(rep X (2*n)++([false,false,true]++R)) := by
    change [false]++([false]++(rep Y (2*n)++(X++R))) = _
    rw [←List.append_assoc [false] (rep Y (2*n)),rotX,List.append_assoc]
    rfl
  rw [hr] at G
  rw [show 4*n+10=2+2*(2*n)+2+4+2 by omega]
  unfold U
  simpa only [rep,List.append_assoc,List.nil_append] using G

theorem endU (L R : List Bool) : run0 table 7 ⟨0,[false,false]++L,X++X++R⟩ = some ⟨4,[false,true,false]++L,X++[true]++R⟩ := rfl

theorem endV (L R : List Bool) : run0 table 3 ⟨0,[false,false]++L,[true,true]++R⟩ = some ⟨4,[false,true,false]++L,[false]++R⟩ := rfl

theorem endFinal (L R : List Bool) : run0 table 10 ⟨0,[false,false]++L,[false,false,true,false,true]++R⟩ = some ⟨4,X++Y++L,[false,true,true]++R⟩ := rfl

theorem uToV (j k : Nat) (R : List Bool) : run0 table (4*j+18) (U j (k+1) R) = some (V j k R) := by
  let S := rep X (2*k)++([false,false,true]++R)
  have h1 := startSweep j ([false]++(X++(X++S)))
  have h2 := rightY (rep Y j++[true]) (X++(X++S))
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h1 h2
  have G := join0 h1 h2
  have hl : [false,false]++Y++(rep Y j++[true]) = [false,false]++(rep Y (j+1)++[true]) := by simp only [rep,List.append_assoc]
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hl
  rw [hl] at G
  have h3 := endU (rep Y (j+1)++[true]) S
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h3
  have H := join0 G h3
  have hl' : [false,true,false]++(rep Y (j+1)++[true]) = rep X (j+3) := by simpa only [List.append_assoc,show j+1+2=j+3 by omega] using xLeft (j+1)
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hl'
  rw [hl'] at H
  have h4 := sweepL table 4 [] [] X X 2 leftX (j+3) [] (X++[true]++S)
  simp only [List.append_nil,List.nil_append,List.append_assoc] at h4
  have J := join0 H h4
  rw [show 4*j+18=3+2*j+2+7+2*(j+3) by omega]
  unfold U V
  rw [show 2*(k+1)=2+2*k by omega,rep_add' X 2 (2*k)]
  have hr : rep X (j+3)++X = rep X (j+4) := rep_snoc X (j+3)
  have hr2 : rep X (j+3) ++ (X ++ ([true] ++ S)) = rep X (j+4) ++ ([true] ++ S) := by rw [←List.append_assoc,hr]
  rw [hr2] at J
  simpa only [S,List.append_assoc,List.cons_append,List.nil_append,show rep X 2 = X++X by rfl] using J

theorem vToU (j k : Nat) (R : List Bool) : run0 table (4*j+22) (V j k R) = some (U (j+4) k R) := by
  let S := rep X (2*k)++([false,false,true]++R)
  have h1 := startSweep (j+3) ([true]++S)
  have h2 := endV (rep Y (j+3)++[true]) S
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h1 h2
  have G := join0 h1 h2
  have hl : [false,true,false]++(rep Y (j+3)++[true]) = rep X (j+5) := by simpa only [List.append_assoc] using xLeft (j+3)
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hl
  rw [hl] at G
  have h3 := sweepL table 4 [] [] X X 2 leftX (j+5) [] ([false]++S)
  simp only [List.append_nil,List.nil_append,List.append_assoc] at h3
  have J := join0 G h3
  rw [show 4*j+22=3+2*(j+3)+3+2*(j+5) by omega]
  unfold U V
  simpa only [S,List.append_assoc,List.cons_append,List.nil_append,show j+4+1=j+5 by omega,show j+3+1=j+4 by omega] using J

theorem inner (j k : Nat) (R : List Bool) : run0 table (8*j+40) (U j (k+1) R) = some (U (j+4) k R) := by
  rw [show 8*j+40=4*j+18+(4*j+22) by omega]
  exact join0 (uToV j k R) (vToU j k R)

def triClock : Nat → Nat → Nat
  | _,0 => 0
  | j,k+1 => (8*j+40)+triClock (j+4) k

theorem triangle (j k : Nat) (R : List Bool) : run0 table (triClock j k) (U j k R) = some (U (j+4*k) 0 R) := by
  induction k generalizing j with
  | zero => simp [triClock,run0]
  | succ k ih =>
    have G := join0 (inner j k R) (ih (j+4))
    simpa only [triClock,show j+4+4*k=j+4*(k+1) by omega] using G

theorem finish (j : Nat) (R : List Bool) : run0 table (2*j+15) (U j 0 ([false,true]++R)) = some ⟨4,X++rep Y (j+2)++[true],[false,true,true]++R⟩ := by
  have h1 := startSweep j ([false,false,false,true,false,true]++R)
  have h2 := rightY (rep Y j++[true]) ([false,false,true,false,true]++R)
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h1 h2
  have G := join0 h1 h2
  have hl : [false,false]++Y++(rep Y j++[true]) = [false,false]++(rep Y (j+1)++[true]) := by simp only [rep,List.append_assoc]
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hl
  rw [hl] at G
  have h3 := endFinal (rep Y (j+1)++[true]) R
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h3
  have H := join0 G h3
  rw [show 2*j+15=3+2*j+2+10 by omega]
  unfold U
  simpa only [rep,Nat.mul_zero,List.append_assoc,List.cons_append,List.nil_append] using H

def clock (n : Nat) := (4*n+10)+triClock 0 n+(2*(4*n)+15)

theorem growth (n m : Nat) : run0 table (clock n) (stage n m) = some (stage (2*n+1) (m+1)) := by
  let R := o m++[false]
  have h1 := prepare n ([false,true]++R)
  have h2 := triangle 0 n ([false,true]++R)
  simp only [Nat.zero_add] at h2
  have h3 := finish (4*n) R
  have G := join0 (join0 h1 h2) h3
  unfold clock stage
  simpa only [R,o,rep,List.append_assoc,List.cons_append,List.nil_append,show 2*(2*n+1)=4*n+2 by omega,show m+1+1=m+2 by omega] using G

def param : Nat → Nat | 0 => 3 | n+1 => 2*param n+1

theorem entry : run0 table 118 ⟨0,[],[]⟩ = some (stage 3 1) := by decide

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun n => stage (param n) (n+1)) 118
    (fun n => clock (param n)) entry (by intro n; unfold clock; omega)
    (by intro n; exact growth (param n) (n+1)) m hm

theorem cover (B : Nat) : Cover (WeightedBound B) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms growth
#print axioms never
#print axioms cover
end BB6.Agent16Raw44B10RA149
