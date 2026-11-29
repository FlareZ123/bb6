import SweepPumping
import WeightedTNF

-- Residual 150 differs from the source-accepted candidate 147 only at F0.
-- The exact growing blank-root orbit proved below never enters state F, so
-- the same finite zipper rewrites establish nonhalting with F0=1RC instead
-- of F0=1LC. The sole remaining hole is F1.

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent16Raw44B10RA150
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,2⟩)
  | _,_ => none

abbrev X : List Bool := [false,true]
abbrev Y : List Bool := [true,false]
def o (n : Nat) : List Bool := rep [true] n

theorem rep_add' (W : List Bool) (a b : Nat) : rep W (a+b) = rep W a ++ rep W b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem rotX (n : Nat) : [false] ++ rep Y n = rep X n ++ [false] := rotate false [true] n
theorem rotY (n : Nat) : [true] ++ rep X n = rep Y n ++ [true] := rotate true [false] n

def stage (n : Nat) : Z0 := ⟨4,[false]++rep X (n+4),[false,true,true]⟩
def body (j m : Nat) : Z0 := ⟨4,rep X (j+1),[false]++o (2*(m+1))⟩

theorem prep (L : List Bool) : run0 table 257 ⟨4,[false]++rep X 4++L,[false,true,true]⟩ = some ⟨4,X++L,[false]++o 24⟩ := rfl

theorem prepare (n : Nat) : run0 table 257 (stage n) = some (body n 11) := by
  unfold stage body
  rw [show n+4=4+n by omega,rep_add']
  simpa only [List.append_assoc,rep] using prep (rep X n)

theorem leftX (L R : List Bool) : run0 table 2 ⟨4,X++L,R⟩ = some ⟨4,L,X++R⟩ := rfl

theorem Astart (R : List Bool) : run0 table 3 ⟨4,[],X++R⟩ = some ⟨0,[false,false,true],[true]++R⟩ := rfl

theorem rightY (L R : List Bool) : run0 table 2 ⟨0,[false,false]++L,Y++R⟩ = some ⟨0,[false,false]++Y++L,R⟩ := rfl

theorem startSweep (j : Nat) (R : List Bool) :
    run0 table (3+2*j) ⟨4,[],rep X (j+1)++R⟩ = some ⟨0,[false,false]++rep Y j++[true],[true]++R⟩ := by
  have h1 := Astart (rep X j++R)
  have h2 := sweepR table 0 [false,false] [] Y Y 2 rightY j [true] ([true]++R)
  simp only [List.nil_append] at h2
  have hr : [true]++(rep X j++R) = rep Y j++([true]++R) := by
    rw [←List.append_assoc,rotY,List.append_assoc]
  rw [hr] at h1
  have G := join0 h1 h2
  simpa only [rep,List.append_assoc] using G

theorem startLeft (j : Nat) (R : List Bool) : run0 table (2*j) ⟨4,rep X j,R⟩ = some ⟨4,[],rep X j++R⟩ := by
  simpa only [List.append_nil,List.nil_append] using sweepL table 4 [] [] X X 2 leftX j [] R

theorem Aturn (L R : List Bool) : run0 table 3 ⟨0,[false,false]++L,[true,true]++R⟩ = some ⟨4,[false,true,false]++L,[false]++R⟩ := rfl

theorem xLeft (j : Nat) : [false,true,false]++rep Y j++[true] = rep X (j+2) := by
  change X++[false]++rep Y j++[true] = _
  rw [List.append_assoc X [false] (rep Y j),rotX]
  simp only [List.append_assoc]
  change X++(rep X j++X) = _
  rw [rep_snoc]; rfl

theorem inner (j m : Nat) : run0 table (4*j+10) (body j (m+1)) = some (body (j+2) m) := by
  have h1 := startLeft (j+1) ([false]++o (2*(m+2)))
  have h2 := startSweep j ([false]++o (2*(m+2)))
  have h3 := rightY (rep Y j++[true]) (o (2*(m+2)))
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h1 h2 h3
  have G := join0 (join0 h1 h2) h3
  have hl : [false,false]++Y++(rep Y j++[true]) = [false,false]++rep Y (j+1)++[true] := by simp only [rep,List.append_assoc]
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hl
  rw [hl] at G
  have hr : o (2*(m+2)) = [true,true]++o (2*(m+1)) := by
    unfold o; rw [show 2*(m+2)=2+2*(m+1) by omega,rep_add']; rfl
  rw [hr] at G
  have h4 := Aturn (rep Y (j+1)++[true]) (o (2*(m+1)))
  simp only [List.append_assoc,List.cons_append,List.nil_append] at G h4
  have J := join0 G h4
  have hl' : [false,true,false]++(rep Y (j+1)++[true]) = rep X (j+1+2) := by simpa only [List.append_assoc] using xLeft (j+1)
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hl'
  rw [hl'] at J
  rw [show 4*j+10=2*(j+1)+(3+2*j)+2+3 by omega]
  unfold body
  rw [show m+1+1=m+2 by omega,hr]
  simpa only [List.append_assoc,List.cons_append,List.nil_append,show j+1+2=j+2+1 by omega] using J

def triClock : Nat → Nat → Nat
  | _,0 => 0
  | j,m+1 => (4*j+10)+triClock (j+2) m

theorem triangle (j m : Nat) : run0 table (triClock j m) (body j m) = some (body (j+2*m) 0) := by
  induction m generalizing j with
  | zero => simp [triClock,run0]
  | succ m ih =>
    have G := join0 (inner j m) (ih (j+2))
    simpa only [triClock,show j+2+2*m=j+2*(m+1) by omega] using G

theorem triClock_closed (j m : Nat) : triClock j m = 4*j*m+4*m*m+6*m := by
  induction m generalizing j with
  | zero => simp [triClock]
  | succ m ih =>
    simp only [triClock,ih,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm]
    omega

theorem finishA (L : List Bool) : run0 table 8 ⟨0,[false,false]++L,[]⟩ = some ⟨4,[false,false]++L,[false,true,true]⟩ := rfl

theorem finish (j : Nat) : run0 table (8*j+33) (body j 0) = some ⟨4,[false]++rep X (j+4),[false,true,true]⟩ := by
  have h1 := startLeft (j+1) [false,true,true]
  have h2 := startSweep (j+1) [true]
  have hr : rep X (j+1)++[false,true,true] = rep X (j+1+1)++[true] := by
    change rep X (j+1)++(X++[true]) = _
    rw [←List.append_assoc,rep_snoc]; rfl
  rw [hr] at h1
  have h3 := Aturn (rep Y (j+1)++[true]) []
  simp only [List.append_assoc,List.append_nil] at h2 h3
  have G := join0 (join0 h1 h2) h3
  have hl : [false,true,false]++(rep Y (j+1)++[true]) = rep X (j+1+2) := by simpa only [List.append_assoc] using xLeft (j+1)
  rw [hl] at G
  have h4 := startLeft (j+1+2) [false]
  have h5 := startSweep (j+2) [false]
  have h6 := rightY (rep Y (j+2)++[true]) []
  simp only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at G h4 h5 h6
  have J := join0 (join0 (join0 G h4) (by simpa only [show j+1+2=j+2+1 by omega] using h5)) h6
  have hl' : [false,false]++Y++(rep Y (j+2)++[true]) = [false,false]++rep Y (j+3)++[true] := by simp only [rep,List.append_assoc]
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hl'
  rw [hl'] at J
  have h7 := finishA (rep Y (j+3)++[true])
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h7
  have K := join0 J h7
  have hl'' : [false,false]++rep Y (j+3)++[true] = [false]++rep X (j+4) := by
    change [false]++[false]++rep Y (j+3)++[true] = _
    rw [List.append_assoc [false] [false],rotX]
    simp only [List.append_assoc]
    change [false]++(rep X (j+3)++X) = _
    rw [rep_snoc]; rfl
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hl''
  rw [hl''] at K
  rw [show 8*j+33=2*(j+1)+(3+2*(j+1))+3+2*(j+1+2)+(3+2*(j+2))+2+8 by omega]
  unfold body
  simpa only [o,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using K

def clock (n : Nat) := 257+triClock n 11+(8*(n+22)+33)

theorem clock_closed (n : Nat) : clock n = 52*n+1016 := by rw [clock,triClock_closed]; omega

theorem growth (n : Nat) : run0 table (clock n) (stage n) = some (stage (n+22)) := by
  have G := join0 (join0 (prepare n) (triangle n 11)) (finish (n+22))
  unfold clock stage
  simpa only [stage,show n+2*11=n+22 by omega] using G

def param (n : Nat) : Nat := 21+22*n

theorem entry : run0 table 997 ⟨0,[],[]⟩ = some (stage 21) := by decide

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun n => stage (param n)) 997
    (fun n => clock (param n)) entry (by intro n; unfold clock; omega)
    (by intro n; simpa only [param, Nat.mul_succ, Nat.add_assoc] using growth (param n)) m hm

theorem cover (B : Nat) : Cover (WeightedBound B) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms growth
#print axioms never
#print axioms cover
end BB6.Agent16Raw44B10RA150
