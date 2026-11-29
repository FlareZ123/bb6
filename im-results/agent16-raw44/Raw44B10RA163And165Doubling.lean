import SweepPumping
import WeightedTNF

set_option maxHeartbeats 0
namespace BB6.Agent16Raw44B10RA163And165
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

/-- alt=false: 163; alt=true: 165. Each missing move remains genuinely absent. -/
def table (alt : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => if alt then none else some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => if alt then some (some ⟨true,true,5⟩) else some (some ⟨true,true,3⟩)
  | 5,false => if alt then some (some ⟨true,false,4⟩) else none
  | 5,true => if alt then some (some ⟨true,false,5⟩) else some (some ⟨true,false,4⟩)
  | _,_ => none

abbrev X : List Bool := [false,true]
abbrev Y : List Bool := [true,false]
abbrev TT : List Bool := [true,true]
abbrev tail : List Bool := [false,true,false]
def o (n : Nat) : List Bool := rep [true] n

theorem rep_add' (P : List Bool) (a b : Nat) : rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem pair_ones (n : Nat) : rep TT n = o (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      rep TT (n+1) = TT ++ rep TT n := rfl
      _ = TT ++ o (2*n) := by rw [ih]
      _ = o (2*(n+1)) := by
        unfold o
        rw [show 2*(n+1)=2+2*n by omega,rep_add']
        rfl

theorem x_front (j : Nat) : X ++ rep X j = rep X (j+1) := rfl

theorem rot (j : Nat) : [false] ++ rep Y j = rep X j ++ [false] := rotate false [true] j

def stage (k : Nat) : Z0 := ⟨4,[false]++rep X k,[false,true,true]⟩
def body (j m : Nat) : Z0 := ⟨4,[],rep X j++[false]++o (2*m+1)++tail⟩

-- Exact local rules, common to the two source tables.
theorem prep (alt : Bool) (L : List Bool) :
    run0 (table alt) 10 ⟨4,[false,false,true]++L,[false,true,true]⟩ =
      some ⟨4,[true]++L,[false,true,false,true,false]⟩ := by cases alt <;> rfl

theorem startB (alt : Bool) (R : List Bool) :
    run0 (table alt) 2 ⟨4,[],R⟩ = some ⟨1,[true,true],R⟩ := by
  cases alt <;> rfl

theorem pairB (alt : Bool) (L R : List Bool) :
    run0 (table alt) 2 ⟨1,[true]++L,X++R⟩ =
      some ⟨1,[true]++Y++L,R⟩ := by cases alt <;> rfl

theorem turn (alt : Bool) (L R : List Bool) :
    run0 (table alt) 4 ⟨1,[true]++L,[false,true,true,true]++R⟩ =
      some ⟨4,[false,true,false]++L,[false,true]++R⟩ := by cases alt <;> rfl

theorem pairE (alt : Bool) (L R : List Bool) :
    run0 (table alt) 2 ⟨4,X++L,R⟩ = some ⟨4,L,X++R⟩ := by cases alt <;> rfl

theorem endB (alt : Bool) (L : List Bool) :
    run0 (table alt) 9 ⟨1,[true]++L,[false]⟩ =
      some ⟨4,[false,false]++L,[false,true,true]⟩ := by cases alt <;> rfl

-- Shared triangular transfer.
theorem turn_left (j : Nat) : [false,true,false]++rep Y j++[true] = rep X (j+2) := by
  change X ++ [false] ++ rep Y j ++ [true] = _
  rw [List.append_assoc X [false] (rep Y j),rot]
  simp only [List.append_assoc]
  change X ++ (rep X j ++ X) = rep X (j+2)
  rw [rep_snoc]
  rfl

theorem out_right (alt : Bool) (j : Nat) (R : List Bool) :
    run0 (table alt) (2*j+6) ⟨4,[],rep X j++[false,true,true,true]++R⟩ =
      some ⟨4,rep X (j+2),[false,true]++R⟩ := by
  have h1 := startB alt (rep X j++[false,true,true,true]++R)
  have h2 := sweepR (table alt) 1 [true] [] X Y 2 (pairB alt) j [true] ([false,true,true,true]++R)
  simp only [List.nil_append,List.append_nil,List.append_assoc] at h2
  have h3 := turn alt (rep Y j++[true]) R
  simp only [List.append_assoc] at h1
  have H := join0 (join0 h1 h2) h3
  rw [show 2*j+6=2+2*j+4 by omega]
  simpa only [List.append_assoc,show [false,true,false] ++ (rep Y j ++ [true]) = rep X (j+2) by simpa only [List.append_assoc] using turn_left j] using H

theorem body_advance (alt : Bool) (j m : Nat) :
    run0 (table alt) (4*j+10) (body j (m+1)) = some (body (j+2) m) := by
  have h1 := out_right alt j (o (2*m)++tail)
  have h2 := sweepL (table alt) 4 [] [] X X 2 (pairE alt) (j+2) [] ([false,true]++o (2*m)++tail)
  simp only [List.nil_append,List.append_nil,List.append_assoc] at h2
  have H := join0 h1 h2
  rw [show 4*j+10=2*j+6+2*(j+2) by omega]
  unfold body
  have hr : o (2*(m+1)+1) = [true,true,true]++o (2*m) := by
    unfold o
    rw [show 2*(m+1)+1=3+2*m by omega,rep_add']
    rfl
  rw [hr]
  change run0 (table alt) (2*j+6+2*(j+2)) ⟨4,[],rep X j ++ [false] ++ ([true,true,true] ++ o (2*m)) ++ tail⟩ = _
  simpa only [o,rep,List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using H

def triClock : Nat → Nat → Nat
  | _,0 => 0
  | j,m+1 => (4*j+10)+triClock (j+2) m

theorem tri (alt : Bool) (j m : Nat) :
    run0 (table alt) (triClock j m) (body j m) = some (body (j+2*m) 0) := by
  induction m generalizing j with
  | zero => simp [triClock,run0]
  | succ m ih =>
    have H := join0 (body_advance alt j m) (ih (j+2))
    simpa only [triClock,show j+2+2*m=j+2*(m+1) by omega] using H

theorem triClock_closed (j m : Nat) : triClock j m = 4*j*m+4*m*m+6*m := by
  induction m generalizing j with
  | zero => simp [triClock]
  | succ m ih =>
    simp only [triClock,ih,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm]
    omega

theorem body_zero (j : Nat) : body j 0 = ⟨4,[],rep X (j+2)++[false]⟩ := by
  unfold body
  rw [rep_add']
  simp only [Nat.mul_zero,Nat.zero_add,o,rep,List.nil_append,List.append_nil,List.append_assoc,List.cons_append]

theorem finish_left (j : Nat) : [false,false]++rep Y j++[true] = [false]++rep X (j+1) := by
  change [false] ++ [false] ++ rep Y j ++ [true] = _
  rw [List.append_assoc [false] [false] (rep Y j),rot]
  simp only [List.append_assoc]
  change [false] ++ (rep X j ++ X) = _
  rw [rep_snoc]
  rfl

theorem finish (alt : Bool) (j : Nat) :
    run0 (table alt) (2*j+11) ⟨4,[],rep X j++[false]⟩ = some (stage (j+1)) := by
  have h1 := startB alt (rep X j++[false])
  have h2 := sweepR (table alt) 1 [true] [] X Y 2 (pairB alt) j [true] [false]
  simp only [List.nil_append,List.append_nil,List.append_assoc] at h2
  have h3 := endB alt (rep Y j++[true])
  have H := join0 (join0 h1 h2) h3
  rw [show 2*j+11=2+2*j+9 by omega]
  unfold stage
  simpa only [List.append_assoc,show [false,false] ++ (rep Y j ++ [true]) = [false]++rep X (j+1) by simpa only [List.append_assoc] using finish_left j] using H

-- Distinct initial left sweeps.
theorem left163 (L R : List Bool) :
    run0 (table false) 8 ⟨4,[true]++X++L,[false,true]++R⟩ =
      some ⟨4,[true]++L,[false,true]++TT++R⟩ := rfl

theorem last163 (R : List Bool) :
    run0 (table false) 8 ⟨4,[true],[false,true]++R⟩ =
      some ⟨4,[],[false,true,true,true]++R⟩ := rfl

theorem prepare163 (n : Nat) :
    run0 (table false) (8*n+18) (stage (n+1)) = some (body 0 (n+1)) := by
  have h1 := prep false (rep X n)
  have h2 := sweepL (table false) 4 [true] [false,true] X TT 8 left163 n [] tail
  simp only [List.append_nil,List.append_assoc,pair_ones] at h2
  have h3 := last163 (o (2*n)++tail)
  have H := join0 (join0 h1 h2) h3
  rw [show 8*n+18=10+8*n+8 by omega]
  unfold stage body
  have hr : o (2*(n+1)+1) = [true,true,true]++o (2*n) := by
    unfold o
    rw [show 2*(n+1)+1=3+2*n by omega,rep_add']
    rfl
  rw [hr]
  simpa only [rep,List.nil_append,List.append_assoc,List.cons_append] using H

theorem first165 (L R : List Bool) :
    run0 (table true) 6 ⟨4,[true]++X++L,[false,true]++R⟩ =
      some ⟨4,[true]++L,[true,true,true,true]++R⟩ := rfl

theorem left165 (L R : List Bool) :
    run0 (table true) 4 ⟨4,[true]++X++L,[true]++R⟩ =
      some ⟨4,[true]++L,[true]++TT++R⟩ := rfl

theorem last165 (R : List Bool) :
    run0 (table true) 4 ⟨4,[true],[true]++R⟩ =
      some ⟨4,[],[true,true,true]++R⟩ := rfl

theorem init165 (R : List Bool) :
    run0 (table true) 6 ⟨4,[],[true,true]++R⟩ =
      some ⟨4,[],[false,true,false,true]++R⟩ := rfl

theorem prepare165 (n : Nat) :
    run0 (table true) (4*n+26) (stage (n+2)) = some (body 1 (n+2)) := by
  have h1 := prep true (rep X (n+1))
  have h2 := first165 (rep X n) tail
  have h3 := sweepL (table true) 4 [true] [true] X TT 4 left165 n [] ([true,true,true]++tail)
  simp only [List.append_nil,List.append_assoc,pair_ones] at h3
  have h4 := last165 (o (2*n)++[true,true,true]++tail)
  have h5 := init165 (o (2*n+4)++tail)
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h1 h2 h3 h4 h5
  have h := join0 (join0 (join0 h1 h2) h3) h4
  have hr : [true,true,true]++o (2*n)++[true,true,true]++tail = [true,true]++o (2*n+4)++tail := by
    change o 3++o (2*n)++o 3++tail = o 2++o (2*n+4)++tail
    simp only [o,← rep_add']
    congr 2 <;> omega
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hr
  rw [hr] at h
  have H := join0 h h5
  rw [show 4*n+26=10+6+4*n+4+6 by omega]
  unfold stage body
  have hr' : o (2*(n+2)+1) = [true]++o (2*n+4) := by
    unfold o
    rw [show 2*(n+2)+1=1+(2*n+4) by omega,rep_add']
    rfl
  rw [hr']
  simpa only [rep,List.nil_append,List.append_assoc,List.cons_append] using H

def clock163 (n : Nat) := (8*n+18)+triClock 0 (n+1)+(2*(2*(n+1)+2)+11)
def clock165 (n : Nat) := (4*n+26)+triClock 1 (n+2)+(2*(1+2*(n+2)+2)+11)

theorem growth163 (n : Nat) :
    run0 (table false) (clock163 n) (stage (n+1)) = some (stage ((2*n+4)+1)) := by
  have H := join0 (prepare163 n) (tri false 0 (n+1))
  rw [Nat.zero_add,body_zero] at H
  have G := join0 H (finish false (2*(n+1)+2))
  unfold clock163
  simpa only [show 2*(n+1)+2+1=(2*n+4)+1 by omega] using G

theorem growth165 (n : Nat) :
    run0 (table true) (clock165 n) (stage (n+2)) = some (stage ((2*n+6)+2)) := by
  have H := join0 (prepare165 n) (tri true 1 (n+2))
  rw [body_zero] at H
  have G := join0 H (finish true (1+2*(n+2)+2))
  unfold clock165
  simpa only [show 1+2*(n+2)+2+1=(2*n+6)+2 by omega] using G

def param163 : Nat → Nat | 0 => 2 | n+1 => 2*param163 n+4
def param165 : Nat → Nat | 0 => 1 | n+1 => 2*param165 n+6

theorem entry163 : run0 (table false) 33 ⟨0,[],[]⟩ = some (stage 3) := by decide
theorem entry165 : run0 (table true) 33 ⟨0,[],[]⟩ = some (stage 3) := by decide

theorem never163 (m : Machine) (hm : compatible (table false) m) : NeverHalts m :=
  never_of_growth (table false) (fun n => stage (param163 n+1)) 33
    (fun n => clock163 (param163 n)) entry163 (by intro n; unfold clock163; omega)
    (by intro n; exact growth163 (param163 n)) m hm

theorem never165 (m : Machine) (hm : compatible (table true) m) : NeverHalts m :=
  never_of_growth (table true) (fun n => stage (param165 n+2)) 33
    (fun n => clock165 (param165 n)) entry165 (by intro n; unfold clock165; omega)
    (by intro n; exact growth165 (param165 n)) m hm

theorem cover163 (B : Nat) : Cover (WeightedBound B) (table false) := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never163 m hm)

theorem cover165 (B : Nat) : Cover (WeightedBound B) (table true) := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never165 m hm)

#print axioms growth163
#print axioms growth165
#print axioms never163
#print axioms never165
#print axioms cover163
#print axioms cover165
end BB6.Agent16Raw44B10RA163And165
