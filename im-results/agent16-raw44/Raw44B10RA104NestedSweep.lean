import SweepPumping
import WeightedTNF

set_option maxHeartbeats 0
namespace BB6.Agent16Raw44B10RA104
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

-- Canonical residual 104: 1RB0LE_1RC0RA_0RD0RF_1LD1LB_0LB0RC_---0RE.
-- F0 is not queried. The section parameter k grows to 3*k+4.
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,false,1⟩)
  | 4,true => some (some ⟨false,true,2⟩)
  | 5,true => some (some ⟨false,true,4⟩)
  | _,_ => none

def z (n : Nat) := rep [false] n
def o (n : Nat) := rep [true] n

theorem rep_add' (P : List Bool) (a b : Nat) :
    rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem rep3 (b : Bool) (n : Nat) :
    rep [b,b,b] n = rep [b] (3*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 3*(n+1)=3+3*n by omega,rep_add']
    simp only [rep,ih,List.nil_append,List.append_nil]

def stage (k : Nat) : Z0 := ⟨4,[false],[false]++o (3*k+2)⟩
def mid (j m : Nat) : Z0 :=
  ⟨4,[true,false,false,true]++z m++[true],o (3*j)⟩
def swept (j m : Nat) : Z0 :=
  ⟨4,[true]++z (3*j+2)++[true]++z m++[true],[]⟩

theorem entry : run0 table 8 ⟨0,[],[]⟩ = some (stage 0) := by decide
theorem prep1 (R : List Bool) :
    run0 table 9 ⟨4,[false],[false]++R⟩ = some ⟨4,[true,false,false,true],R⟩ := by rfl
theorem right3 (L R : List Bool) :
    run0 table 3 ⟨4,[true]++L,[true,true,true]++R⟩ =
      some ⟨4,[true]++[false,false,false]++L,R⟩ := by rfl
theorem prep2 (L : List Bool) :
    run0 table 3 ⟨4,[true]++L,[true,true]⟩ =
      some ⟨4,[false,false,false,false]++L,[]⟩ := by rfl
theorem prep3 (L : List Bool) :
    run0 table 9 ⟨4,[false,false,false]++L,[]⟩ =
      some ⟨4,[true,false,false,true]++L,[]⟩ := by rfl

theorem turnD (L : List Bool) :
    run0 table 2 ⟨4,[true]++L,[]⟩ =
      some ⟨3,[false,false,false]++L,[]⟩ := by rfl
theorem left1 (L R : List Bool) :
    run0 table 1 ⟨3,[false]++L,R⟩ = some ⟨3,L,[true]++R⟩ := by rfl
theorem turnE (L R : List Bool) :
    run0 table 4 ⟨3,[true,false]++L,[true,true,true]++R⟩ =
      some ⟨4,[true,false,false,true]++L,[true]++R⟩ := by rfl
theorem finishE (R : List Bool) :
    run0 table 3 ⟨3,[true,true],R⟩ = some ⟨4,[false],[false]++R⟩ := by rfl

theorem prepare (k : Nat) :
    run0 table (3*k+21) (stage k) = some (mid 0 (3*k+3)) := by
  have h1 := prep1 (o (3*k+2))
  have h2 := sweepR table 4 [true] [] [true,true,true] [false,false,false] 3
    right3 k [false,false,true] [true,true]
  simp only [List.nil_append,List.append_nil,rep3] at h2
  have hr : o (3*k+2) = o (3*k)++[true,true] := by
    unfold o
    rw [rep_add']
    rfl
  rw [hr] at h1
  have h3 := prep2 (z (3*k)++[false,false,true])
  have h4 := prep3 ([false]++z (3*k)++[false,false,true])
  have H := join0 (join0 (join0 h1 h2) h3) h4
  have hz : [false]++z (3*k)++[false,false,true] = z (3*k+3)++[true] := by
    unfold z
    rw [show 3*k+3=1+(3*k+2) by omega,rep_add',rep_add']
    simp only [rep,List.append_assoc,List.nil_append,List.append_nil]
  rw [hz] at H
  rw [show 3*k+21=9+3*k+3+9 by omega]
  unfold stage mid
  rw [hr]
  simpa only [o,z,rep,List.nil_append,List.append_nil,List.append_assoc] using H

theorem sweep_out (j m : Nat) :
    run0 table (3*j) (mid j m) = some (swept j m) := by
  have H := sweepR table 4 [true] [] [true,true,true] [false,false,false] 3
    right3 j ([false,false,true]++z m++[true]) []
  simp only [List.nil_append,List.append_nil,rep3] at H
  unfold mid swept z o
  rw [rep_add' [false] (3*j) 2]
  simpa only [rep,List.append_assoc,List.nil_append,List.append_nil] using H

def atD (j m : Nat) : Z0 := ⟨3,[true]++z m++[true],o (3*j+5)⟩

theorem sweep_back (j m : Nat) :
    run0 table (3*j+7) (swept j m) = some (atD j m) := by
  have h1 := turnD (z (3*j+2)++[true]++z m++[true])
  have h2 := sweepL table 3 [] [] [false] [true] 1 left1
    (3*j+5) ([true]++z m++[true]) []
  simp only [List.nil_append,List.append_nil,Nat.one_mul] at h2
  have hz : z (3*j+5) = [false,false,false]++z (3*j+2) := by
    unfold z
    rw [show 3*j+5=3+(3*j+2) by omega,rep_add']
    rfl
  change run0 table (3*j+7) (swept j m) = some (atD j m)
  unfold swept atD
  rw [show 3*j+7=2+(3*j+5) by omega]
  simp only [z,o] at hz h1 h2 ⊢
  rw [hz] at h2
  exact join0 h1 (by simpa only [List.append_assoc] using h2)

theorem advance (j m : Nat) :
    run0 table (6*j+11) (mid j (m+1)) = some (mid (j+1) m) := by
  have h1 := sweep_out j (m+1)
  have h2 := sweep_back j (m+1)
  have h3 := turnE (z m++[true]) (o (3*j+2))
  have hr : o (3*j+5) = [true,true,true]++o (3*j+2) := by
    unfold o
    rw [show 3*j+5=3+(3*j+2) by omega,rep_add']
    rfl
  have hr' : [true]++o (3*j+2) = o (3*(j+1)) := by
    unfold o
    rw [show 3*(j+1)=1+(3*j+2) by omega,rep_add']
    rfl
  have H : run0 table 4 (atD j (m+1)) = some (mid (j+1) m) := by
    unfold atD mid z
    rw [hr,← hr']
    simpa only [rep,List.append_assoc] using h3
  rw [show 6*j+11=3*j+(3*j+7)+4 by omega]
  exact join0 (join0 h1 h2) H

def loopClock : Nat → Nat → Nat
  | _,0 => 0
  | j,m+1 => (6*j+11) + loopClock (j+1) m

theorem loop (j m : Nat) :
    run0 table (loopClock j m) (mid j m) = some (mid (j+m) 0) := by
  induction m generalizing j with
  | zero => simp [loopClock,run0]
  | succ m ih =>
    have H := join0 (advance j m) (ih (j+1))
    simpa only [loopClock,show j+1+m=j+(m+1) by omega] using H

theorem loopClock_closed (j m : Nat) :
    loopClock j m = 6*j*m+3*m*m+8*m := by
  induction m generalizing j with
  | zero => simp [loopClock]
  | succ m ih =>
    simp only [loopClock,ih,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega

theorem finish (j : Nat) :
    run0 table (6*j+10) (mid j 0) = some (stage (j+1)) := by
  have H := join0 (join0 (sweep_out j 0) (sweep_back j 0)) (finishE (o (3*j+5)))
  rw [show 6*j+10=3*j+(3*j+7)+3 by omega]
  unfold stage
  rw [show 3*(j+1)+2=3*j+5 by omega]
  exact H

theorem growth (k : Nat) :
    run0 table (27*k*k+99*k+100) (stage k) = some (stage (3*k+4)) := by
  let m := 3*k+3
  have h := loop 0 m
  simp only [loopClock_closed,Nat.zero_mul,Nat.mul_zero,Nat.zero_add] at h
  have H := join0 (join0 (prepare k) h) (finish m)
  rw [show 27*k*k+99*k+100=(3*k+21)+(3*m*m+8*m)+(6*m+10) by
    dsimp [m]; simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm]; omega]
  rw [show 3*k+4=m+1 by dsimp [m]; omega]
  exact H

def parameter : Nat → Nat
  | 0 => 0
  | n+1 => 3*parameter n+4

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun n => stage (parameter n)) 8
    (fun n => 27*parameter n*parameter n+99*parameter n+100)
    entry (by intro n; omega) (by intro n; exact growth (parameter n)) m hm

theorem cover (B : Nat) : Cover (WeightedBound B) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms growth
#print axioms never
#print axioms cover
end BB6.Agent16Raw44B10RA104
