import SweepPumping
import WeightedTNF

set_option maxHeartbeats 0
namespace BB6.Agent16Raw44B10RA151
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
  | 5,false => some (some ⟨true,true,2⟩)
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

theorem repP (n : Nat) : rep P n = rep X (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      rep P (n+1) = P ++ rep P n := rfl
      _ = P ++ rep X (2*n) := by rw [ih]
      _ = rep X (2*(n+1)) := by rw [show 2*(n+1)=2+2*n by omega,rep_add']; rfl

theorem rotX (n : Nat) : [false] ++ rep Y n = rep X n ++ [false] := rotate false [true] n
theorem rotY (n : Nat) : [true] ++ rep X n = rep Y n ++ [true] := rotate true [false] n

def stage (n : Nat) : Z0 := ⟨4,[false]++rep X (2*n+1),[false,true,true]⟩
def U (j m : Nat) : Z0 := ⟨4,[],rep X (j+1)++rep Y (2*m)⟩
def V (j m : Nat) : Z0 := ⟨4,[],rep X (j+2)++[false,false]++rep Y (2*m+1)⟩

theorem first (L : List Bool) : run0 table 10 ⟨4,[false]++X++L,[false,true,true]⟩ = some ⟨4,[true]++L,P++[false]⟩ := rfl

theorem prepPair (L R : List Bool) : run0 table 18 ⟨4,[true]++P++L,P++R⟩ = some ⟨4,[true]++L,P++P++R⟩ := rfl

theorem prepEnd (R : List Bool) : run0 table 13 ⟨4,[true],P++R⟩ = some ⟨4,[],P++Y++[true]++R⟩ := rfl

theorem prepare (n : Nat) : run0 table (18*n+23) (stage n) = some (U 1 (n+1)) := by
  have h1 := first (rep P n)
  have h2 := sweepL table 4 [true] P P P 18 prepPair n [] [false]
  simp only [List.append_nil] at h2
  have h3 := prepEnd (rep P n++[false])
  simp only [List.append_assoc] at h1 h2 h3
  have H := join0 (join0 h1 h2) h3
  rw [show 18*n+23=10+18*n+13 by omega]
  unfold stage U
  rw [show 2*n+1=2*n+1 by rfl,show rep X (2*n+1)=X++rep P n by rw [repP]; rfl]
  have hr : P++Y++[true]++rep P n++[false] = rep X (1+1)++rep Y (2*(n+1)) := by
    rw [repP]
    simp only [List.append_assoc]
    rw [←List.append_assoc [true] (rep X (2*n)),rotY]
    rw [List.append_assoc (rep Y (2*n)) [true] [false]]
    change P++(Y++(rep Y (2*n)++Y)) = _
    rw [rep_snoc,show 2*(n+1)=2*n+2 by omega]
    rfl
  simp only [List.append_assoc] at hr
  rw [hr] at H
  exact H

theorem Astart (R : List Bool) : run0 table 3 ⟨4,[],X++R⟩ = some ⟨0,[false,false,true],[true]++R⟩ := rfl

theorem rightY (L R : List Bool) : run0 table 2 ⟨0,[false,false]++L,Y++R⟩ = some ⟨0,[false,false]++Y++L,R⟩ := rfl

theorem endU (L R : List Bool) : run0 table 3 ⟨0,[false,false]++L,[true,true]++R⟩ = some ⟨4,[false,true,false]++L,[false]++R⟩ := rfl

theorem endV (L R : List Bool) : run0 table 7 ⟨0,[false,false]++L,[false,true,false]++R⟩ = some ⟨4,[false,true,false]++L,X++R⟩ := rfl

theorem endFinal (L : List Bool) : run0 table 10 ⟨0,[false,false]++L,[true]⟩ = some ⟨4,[false,false,true,false]++L,[false,true,true]⟩ := rfl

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

theorem uToV (j m : Nat) : run0 table (4*j+10) (U j (m+1)) = some (V j m) := by
  have h1 := startSweep j (rep Y (2*(m+1)))
  have hr : [true]++rep Y (2*(m+1)) = [true,true]++([false]++rep Y (2*m+1)) := by
    rw [show 2*(m+1)=2*m+1+1 by omega]; rfl
  rw [hr] at h1
  have h2 := endU (rep Y j++[true]) ([false]++rep Y (2*m+1))
  simp only [List.append_assoc] at h1 h2
  have H := join0 h1 h2
  have hl : [false,true,false]++(rep Y j++[true]) = rep X (j+2) := by simpa only [List.append_assoc] using xLeft j
  rw [hl] at H
  have h3 := sweepL table 4 [] [] X X 2 leftX (j+2) [] ([false,false]++rep Y (2*m+1))
  simp only [List.nil_append,List.append_nil] at h3
  have G := join0 H h3
  rw [show 4*j+10=3+2*j+3+2*(j+2) by omega]
  unfold U V
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using G

theorem vToU (j m : Nat) : run0 table (4*j+22) (V j m) = some (U (j+4) m) := by
  have h1 := startSweep (j+1) ([false,false]++rep Y (2*m+1))
  have h2 := rightY (rep Y (j+1)++[true]) ([false]++rep Y (2*m+1))
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h1 h2
  have H := join0 h1 h2
  have hl : [false,false]++Y++(rep Y (j+1)++[true]) = [false,false]++rep Y (j+2)++[true] := by
    simp only [rep,List.append_assoc]
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hl
  rw [hl] at H
  have hr : [false]++rep Y (2*m+1) = [false,true,false]++rep Y (2*m) := rfl
  have h3 := endV (rep Y (j+2)++[true]) (rep Y (2*m))
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h3 hr
  rw [hr] at H
  have G := join0 H h3
  have hl' : [false,true,false]++(rep Y (j+2)++[true]) = rep X (j+4) := by simpa only [List.append_assoc] using xLeft (j+2)
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hl'
  rw [hl'] at G
  have h4 := sweepL table 4 [] [] X X 2 leftX (j+4) [] (X++rep Y (2*m))
  simp only [List.nil_append,List.append_nil] at h4
  have J := join0 G h4
  rw [show 4*j+22=3+2*(j+1)+2+7+2*(j+4) by omega]
  unfold U V
  have hr' : rep X (j+4)++(X++rep Y (2*m)) = rep X (j+4+1)++rep Y (2*m) := by
    rw [←List.append_assoc,rep_snoc]; rfl
  rw [hr'] at J
  simpa only [List.append_assoc,List.cons_append,List.nil_append,rep] using J

theorem inner (j m : Nat) : run0 table (8*j+32) (U j (m+1)) = some (U (j+4) m) := by
  rw [show 8*j+32=4*j+10+(4*j+22) by omega]
  exact join0 (uToV j m) (vToU j m)

def triClock : Nat → Nat → Nat
  | _,0 => 0
  | j,m+1 => (8*j+32)+triClock (j+4) m

theorem triClock_closed (j m : Nat) : triClock j m = 8*j*m+16*m*m+16*m := by
  induction m generalizing j with
  | zero => simp [triClock]
  | succ m ih =>
    simp only [triClock,ih,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm]
    omega

theorem triangle (j m : Nat) : run0 table (triClock j m) (U j m) = some (U (j+4*m) 0) := by
  induction m generalizing j with
  | zero => simp [triClock,run0]
  | succ m ih =>
    have H := join0 (inner j m) (ih (j+4))
    simpa only [triClock,show j+4+4*m=j+4*(m+1) by omega] using H

theorem finish (j : Nat) : run0 table (2*j+13) (U j 0) = some ⟨4,[false]++rep X (j+2),[false,true,true]⟩ := by
  have h1 := startSweep j []
  simp only [List.append_nil] at h1
  have h2 := endFinal (rep Y j++[true])
  simp only [List.append_assoc] at h1 h2
  have H := join0 h1 h2
  rw [show 2*j+13=3+2*j+10 by omega]
  unfold U
  have hl : [false,false,true,false]++(rep Y j++[true]) = [false]++rep X (j+2) := by
    change [false]++([false,true,false]++(rep Y j++[true])) = _
    rw [←List.append_assoc [false,true,false],xLeft]
  rw [hl] at H
  simpa only [rep,List.append_nil] using H

def clock (n : Nat) := 18*n+23+triClock 1 (n+1)+(2*(1+4*(n+1))+13)

theorem clock_closed (n : Nat) : clock n = 16*n*n+82*n+86 := by
  simp only [clock,triClock_closed,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm]
  omega

theorem growth (n : Nat) : run0 table (clock n) (stage n) = some (stage (2*n+3)) := by
  have H := join0 (join0 (prepare n) (triangle 1 (n+1))) (finish (1+4*(n+1)))
  unfold clock stage
  simpa only [stage,show 1+4*(n+1)+2=2*(2*n+3)+1 by omega] using H

def param : Nat → Nat | 0 => 1 | n+1 => 2*param n+3

theorem entry : run0 table 33 ⟨0,[],[]⟩ = some (stage 1) := by decide

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun n => stage (param n)) 33
    (fun n => clock (param n)) entry (by intro n; unfold clock; omega)
    (by intro n; exact growth (param n)) m hm

theorem cover (B : Nat) : Cover (WeightedBound B) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms growth
#print axioms never
#print axioms cover
end BB6.Agent16Raw44B10RA151
