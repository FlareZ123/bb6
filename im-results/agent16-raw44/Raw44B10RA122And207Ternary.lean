import SweepPumping
import WeightedTNF

set_option maxHeartbeats 0
namespace BB6.Agent16Raw44B10RA122And207
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

/-- alt=false: 122; alt=true: 207. E1 is unknown in both. -/
def table (alt : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => if alt then some (some ⟨true,false,5⟩) else some (some ⟨false,false,5⟩)
  | 5,false => if alt then some (some ⟨true,false,1⟩) else some (some ⟨true,true,3⟩)
  | 5,true => if alt then some (some ⟨false,false,0⟩) else some (some ⟨true,false,0⟩)
  | _,_ => none

abbrev X : List Bool := [false,true]
abbrev Y : List Bool := [true,false]

def leftCost (alt : Bool) : Nat := if alt then 4 else 6
def prepCost (alt : Bool) : Nat := if alt then 5 else 7
def turnCost (alt : Bool) : Nat := if alt then 6 else 4

theorem rep_add' (P : List Bool) (a b : Nat) : rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem leftPair (alt : Bool) (L R : List Bool) :
    run0 (table alt) (leftCost alt) ⟨4,[false]++X++L,R⟩ = some ⟨4,[false]++L,X++R⟩ := by
  cases alt <;> rfl

theorem rightY (alt : Bool) (L R : List Bool) :
    run0 (table alt) 2 ⟨0,[false,false]++L,Y++R⟩ = some ⟨0,[false,false]++Y++L,R⟩ := by
  cases alt <;> rfl

theorem rightX (alt : Bool) (L R : List Bool) :
    run0 (table alt) 4 ⟨0,[false,false]++L,X++R⟩ = some ⟨0,[false,false]++Y++L,R⟩ := by
  cases alt <;> rfl

theorem prepareA (alt : Bool) (R : List Bool) :
    run0 (table alt) (prepCost alt) ⟨4,[false],X++R⟩ = some ⟨0,[false,false],[true]++X++R⟩ := by
  cases alt <;> rfl

theorem endA (alt : Bool) (L : List Bool) :
    run0 (table alt) 3 ⟨0,[false,false]++L,[true,true]⟩ = some ⟨4,[false,true,false]++L,[false]⟩ := by
  cases alt <;> rfl

theorem turnA (alt : Bool) (L R : List Bool) :
    run0 (table alt) (turnCost alt) ⟨4,X++X++L,R⟩ = some ⟨0,[false,false,true,true]++L,R⟩ := by
  cases alt <;> rfl

theorem turnAEnd (alt : Bool) (R : List Bool) :
    run0 (table alt) (turnCost alt) ⟨4,[false,true,false],R⟩ = some ⟨0,[false,false,true],R⟩ := by
  cases alt <;> rfl

theorem finish1 (alt : Bool) (L : List Bool) :
    run0 (table alt) 10 ⟨0,[false,false]++L,[true]⟩ = some ⟨4,[false,false,true,false]++L,[false,true,true]⟩ := by
  cases alt <;> rfl

theorem finish0 (alt : Bool) (L : List Bool) :
    run0 (table alt) 8 ⟨0,[false,false]++L,[false]⟩ = some ⟨4,[false,false]++L,[false,true,true]⟩ := by
  cases alt <;> rfl

theorem rotX (n : Nat) : [false] ++ rep Y n = rep X n ++ [false] := rotate false [true] n

theorem rotY (n : Nat) : [true] ++ rep X n = rep Y n ++ [true] := rotate true [false] n

def stage (n : Nat) : Z0 := ⟨4,[false]++rep X 4,rep X n++[true]⟩
def body (j k : Nat) : Z0 := ⟨4,[false]++rep X j++[true]++rep X k++[false],[false,true,true]⟩
def terminal (j : Nat) : Z0 := ⟨4,[false]++rep X j,[false,true,true]⟩

theorem leftTransfer (alt : Bool) (j : Nat) (L R : List Bool) :
    run0 (table alt) (leftCost alt*j) ⟨4,[false]++rep X j++L,R⟩ = some ⟨4,[false]++L,rep X j++R⟩ := by
  simpa only [List.nil_append] using sweepL (table alt) 4 [false] [] X X (leftCost alt) (leftPair alt) j L R

theorem prepare (alt : Bool) (m : Nat) :
    run0 (table alt) (prepCost alt+2*(m+1)+3+turnCost alt+8) ⟨4,[false],rep X (m+1)++[true]⟩ = some (body 1 m) := by
  have h1 := prepareA alt (rep X m++[true])
  have h2 := sweepR (table alt) 0 [false,false] [] Y Y 2 (rightY alt) (m+1) [] [true,true]
  simp only [List.nil_append,List.append_nil] at h2
  have h3 := endA alt (rep Y (m+1))
  have h4 := turnA alt (rep X m++[false]) [false]
  have h5 := finish0 alt ([true,true]++rep X m++[false])
  have hr : [true]++rep X (m+1)++[true] = rep Y (m+1)++[true,true] := by
    rw [rotY]; simp only [List.append_assoc]; rfl
  have h1' : run0 (table alt) (prepCost alt) ⟨4,[false],rep X (m+1)++[true]⟩ = some ⟨0,[false,false],rep Y (m+1)++[true,true]⟩ := by
    rw [←hr]
    simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using h1
  have h := join0 (join0 h1' h2) h3
  have hl : [false,true,false]++rep Y (m+1) = X++X++(rep X m++[false]) := by
    change X++[false]++rep Y (m+1) = _
    rw [List.append_assoc X [false],rotX]
    simp only [rep,List.append_assoc]
  rw [hl] at h
  have H := join0 (join0 h h4) h5
  unfold body
  simpa only [List.append_assoc,List.cons_append,List.nil_append,rep] using H

theorem transferPrefix (alt : Bool) (j : Nat) (L : List Bool) :
    run0 (table alt) (leftCost alt*j+turnCost alt+4*(j+1)+10)
      ⟨4,[false]++rep X j++[true]++X++L,[false,true,true]⟩ =
      some ⟨4,[false]++rep X (j+3)++[true]++L,[false,true,true]⟩ := by
  have h1 := leftTransfer alt j ([true]++X++L) [false,true,true]
  have hr : rep X j++[false,true,true] = rep X (j+1)++[true] := by
    change rep X j++(X++[true]) = _
    rw [←List.append_assoc,rep_snoc]; rfl
  rw [hr] at h1
  have h2 := turnA alt L (rep X (j+1)++[true])
  have h3 := sweepR (table alt) 0 [false,false] [] X Y 4 (rightX alt) (j+1) ([true,true]++L) [true]
  simp only [List.nil_append] at h3
  have h4 := finish1 alt (rep Y (j+1)++([true,true]++L))
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h1 h2 h3 h4
  have H := join0 (join0 (join0 h1 h2) h3) h4
  have hl : [false,false,true,false]++rep Y (j+1)++[true,true]++L = [false]++rep X (j+3)++[true]++L := by
    change [false]++X++[false]++rep Y (j+1)++[true,true]++L = _
    rw [List.append_assoc ([false]++X) [false],rotX]
    simp only [List.append_assoc]
    change [false]++(X++(rep X (j+1)++(X++([true]++L)))) = _
    rw [←List.append_assoc (rep X (j+1)) X,rep_snoc]
    rfl
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hl
  rw [hl] at H
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using H

theorem advance (alt : Bool) (j k : Nat) :
    run0 (table alt) (leftCost alt*j+turnCost alt+4*(j+1)+10) (body j (k+1)) = some (body (j+3) k) := by
  unfold body
  simpa only [rep,List.append_assoc] using transferPrefix alt j (rep X k++[false])

theorem exit (alt : Bool) (j : Nat) :
    run0 (table alt) (leftCost alt*j+turnCost alt+4*(j+1)+10) (body j 0) = some (terminal (j+3)) := by
  have h1 := leftTransfer alt j [true,false] [false,true,true]
  have hr : rep X j++[false,true,true] = rep X (j+1)++[true] := by
    change rep X j++(X++[true]) = _
    rw [←List.append_assoc,rep_snoc]; rfl
  rw [hr] at h1
  have h2 := turnAEnd alt (rep X (j+1)++[true])
  have h3 := sweepR (table alt) 0 [false,false] [] X Y 4 (rightX alt) (j+1) [true] [true]
  simp only [List.nil_append] at h3
  have h4 := finish1 alt (rep Y (j+1)++[true])
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h1 h2 h3 h4
  have H := join0 (join0 (join0 h1 h2) h3) h4
  have hl : [false,false,true,false]++rep Y (j+1)++[true] = [false]++rep X (j+3) := by
    change [false]++X++[false]++rep Y (j+1)++[true] = _
    rw [List.append_assoc ([false]++X) [false],rotX]
    simp only [List.append_assoc]
    change [false]++(X++(rep X (j+1)++X)) = _
    rw [rep_snoc]; rfl
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hl
  rw [hl] at H
  unfold body terminal
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using H

def bodyCost (alt : Bool) (j : Nat) := leftCost alt*j+turnCost alt+4*(j+1)+10

def triClock (alt : Bool) : Nat → Nat → Nat
  | j,0 => bodyCost alt j
  | j,k+1 => bodyCost alt j+triClock alt (j+3) k

theorem triClock_false (j k : Nat) :
    triClock false j k = (10*j+18)*(k+1)+15*k*(k+1) := by
  induction k generalizing j with
  | zero => simp [triClock,bodyCost,leftCost,turnCost]; omega
  | succ k ih =>
    simp only [triClock,ih,bodyCost,leftCost,turnCost,Bool.false_eq_true,ite_false,
      Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm]
    omega

theorem triClock_true (j k : Nat) :
    triClock true j k = (8*j+20)*(k+1)+12*k*(k+1) := by
  induction k generalizing j with
  | zero => simp [triClock,bodyCost,leftCost,turnCost]; omega
  | succ k ih =>
    simp only [triClock,ih,bodyCost,leftCost,turnCost,ite_true,
      Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm]
    omega

theorem triangle (alt : Bool) (j k : Nat) :
    run0 (table alt) (triClock alt j k) (body j k) = some (terminal (j+3*(k+1))) := by
  induction k generalizing j with
  | zero => simpa only [triClock,bodyCost,show j+3*(0+1)=j+3 by omega] using exit alt j
  | succ k ih =>
    have H := join0 (advance alt j k) (ih (j+3))
    simpa only [triClock,bodyCost,show j+3+3*(k+1)=j+3*(k+1+1) by omega] using H

def clock (alt : Bool) (n : Nat) := leftCost alt*4+(prepCost alt+2*(n+4)+3+turnCost alt+8)+triClock alt 1 (n+3)+leftCost alt*(3*n+9)

theorem clock_false (n : Nat) : clock false n = 15*n*n+153*n+400 := by
  simp only [clock,triClock_false,leftCost,prepCost,turnCost,Bool.false_eq_true,ite_false,
    Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm]
  omega

theorem clock_true (n : Nat) : clock true n = 12*n*n+126*n+338 := by
  simp only [clock,triClock_true,leftCost,prepCost,turnCost,ite_true,
    Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm]
  omega

theorem growth (alt : Bool) (n : Nat) :
    run0 (table alt) (clock alt n) (stage n) = some (stage (3*n+10)) := by
  have h1 := leftTransfer alt 4 [] (rep X n++[true])
  simp only [List.append_nil,List.append_assoc] at h1
  have h2 := prepare alt (n+3)
  rw [show n+3+1=n+4 by omega] at h2
  have h1' : run0 (table alt) (leftCost alt*4) (stage n) = some ⟨4,[false],rep X (n+4)++[true]⟩ := by
    unfold stage
    rw [show n+4=4+n by omega,rep_add']
    simpa only [List.append_assoc] using h1
  have h3 := triangle alt 1 (n+3)
  have h4 := leftTransfer alt (3*n+9) (rep X 4) [false,true,true]
  have h3' : run0 (table alt) (triClock alt 1 (n+3)) (body 1 (n+3)) = some ⟨4,[false]++rep X (3*n+9)++rep X 4,[false,true,true]⟩ := by
    unfold terminal at h3
    rw [List.append_assoc,←rep_add']
    simpa only [show 1+3*(n+3+1)=3*n+9+4 by omega] using h3
  have H := join0 (join0 (join0 h1' h2) h3') h4
  unfold stage clock
  have hr : rep X (3*n+9)++[false,true,true] = rep X (3*n+10)++[true] := by
    change rep X (3*n+9)++(X++[true]) = _
    rw [←List.append_assoc,rep_snoc,show 3*n+10=3*n+9+1 by omega]; rfl
  rw [hr] at H
  exact H

def param : Nat → Nat | 0 => 1 | n+1 => 3*param n+10

theorem entry (alt : Bool) : run0 (table alt) 60 ⟨0,[],[]⟩ = some (stage 1) := by cases alt <;> decide

theorem never (alt : Bool) (m : Machine) (hm : compatible (table alt) m) : NeverHalts m :=
  never_of_growth (table alt) (fun n => stage (param n)) 60
    (fun n => clock alt (param n)) (entry alt) (by intro n; unfold clock; omega)
    (by intro n; exact growth alt (param n)) m hm

theorem cover (alt : Bool) (B : Nat) : Cover (WeightedBound B) (table alt) := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never alt m hm)

#print axioms growth
#print axioms never
#print axioms cover
end BB6.Agent16Raw44B10RA122And207
