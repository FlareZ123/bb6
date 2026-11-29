import SweepPumping
import WeightedTNF

set_option maxHeartbeats 0
namespace BB6.Agent16Raw44B10RA161
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

-- Literal canonical residual 161 of the Raw44 B1=0RA first-use cut:
-- 1RB0LE_1RC0RA_0RD---_1LD1LB_1LA1LF_1LE---
-- C1 and F1 remain unspecified throughout the authentic orbit.
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨true,false,4⟩)
  | _,_ => none

def tailWord : List Bool := [false,true,false,true,false]
def stage (k : Nat) : Z0 :=
  ⟨4,[false]++rep [false,true] k,[false,true,true]⟩
def mid (j m : Nat) : Z0 :=
  ⟨4,[],rep [false,true] (2*j)++rep [true,true] m++tailWord⟩

theorem repeat_add (P : List Bool) (a b : Nat) :
    rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem alt (n : Nat) :
    [false]++(rep [true,false] n++[true]) = rep [false,true] (n+1) := by
  calc
    _ = ([false]++rep [true,false] n)++[true] := by rfl
    _ = (rep [false,true] n++[false])++[true] :=
      congrArg (fun xs => xs++[true]) (rotate false [true] n)
    _ = rep [false,true] n++[false,true] := by simp only [List.append_assoc]
    _ = _ := by simpa only [rep] using rep_snoc [false,true] n

theorem entry : run0 table 8 ⟨0,[],[]⟩ = some (stage 0) := by decide
theorem prepCore (L : List Bool) :
    run0 table 10 ⟨4,[false,false,true]++L,[false,true,true]⟩ =
      some ⟨4,[true]++L,tailWord⟩ := by rfl
theorem onesLeft (L R : List Bool) :
    run0 table 2 ⟨4,[true,false]++L,R⟩ =
      some ⟨4,L,[true,true]++R⟩ := by rfl
theorem onesEnd (R : List Bool) :
    run0 table 2 ⟨4,[true],R⟩ =
      some ⟨4,[],[true,true]++R⟩ := by rfl
theorem startB (R : List Bool) :
    run0 table 2 ⟨4,[],R⟩ = some ⟨1,[true,true],R⟩ := by rfl
theorem rightStep (L R : List Bool) :
    run0 table 2 ⟨1,[true]++L,[false,true]++R⟩ =
      some ⟨1,[true]++[true,false]++L,R⟩ := by rfl
theorem turn (L R : List Bool) :
    run0 table 2 ⟨1,[true]++L,[true,true]++R⟩ =
      some ⟨4,[false]++L,[false,true]++R⟩ := by rfl
theorem altLeft (L R : List Bool) :
    run0 table 2 ⟨4,[false,true]++L,R⟩ =
      some ⟨4,L,[false,true]++R⟩ := by rfl
theorem finish9 (L : List Bool) :
    run0 table 9 ⟨1,[true]++L,[false]⟩ =
      some ⟨4,[false,false]++L,[false,true,true]⟩ := by rfl

theorem prepare (k : Nat) :
    run0 table (10+2*k) (stage k) = some (mid 0 k) := by
  cases k with
  | zero => decide
  | succ k =>
    have h1 := prepCore (rep [false,true] k)
    have hr : [true]++rep [false,true] k = rep [true,false] k++[true] :=
      rotate true [false] k
    rw [hr] at h1
    have h2 := sweepL table 4 [] [] [true,false] [true,true] 2
      onesLeft k [true] tailWord
    simp only [List.nil_append] at h2
    have h3 := onesEnd (rep [true,true] k++tailWord)
    have H := join0 (join0 h1 h2) h3
    rw [show 10+2*(k+1)=10+2*k+2 by omega]
    simpa only [stage,mid,rep,List.nil_append,List.append_assoc] using H

-- Convert a pair of ones into two 01 blocks. The already-converted prefix
-- is traversed in both directions; each conversion costs 8*j+6 moves.
theorem convert_one (j m : Nat) :
    run0 table (8*j+6) (mid j (m+1)) = some (mid (j+1) m) := by
  let p := 2*j
  let T := rep [true,true] m++tailWord
  have h1 := startB (rep [false,true] p++[true,true]++T)
  simp only [List.append_assoc] at h1
  have h2 := sweepR table 1 [true] [] [false,true] [true,false] 2
    rightStep p [true] ([true,true]++T)
  simp only [List.nil_append,List.append_assoc] at h2
  have h3 := turn (rep [true,false] p++[true]) T
  rw [alt p] at h3
  have h4 := sweepL table 4 [] [] [false,true] [false,true] 2
    altLeft (p+1) [] ([false,true]++T)
  simp only [List.nil_append,List.append_nil] at h4
  have hr : rep [false,true] (p+1)++([false,true]++T) =
      rep [false,true] (p+2)++T := by
    calc
      _ = (rep [false,true] (p+1)++rep [false,true] 1)++T := by
        simp only [rep,List.append_nil,List.append_assoc]
      _ = _ := by rw [← repeat_add]
  rw [hr] at h4
  have H := join0 (join0 (join0 h1 h2) h3) h4
  unfold mid
  rw [show 2*(j+1)=p+2 by dsimp [p]; omega]
  rw [show 8*j+6=2+2*p+2+2*(p+1) by dsimp [p]; omega]
  simpa only [p,T,rep,List.append_assoc] using H

def loopClock : Nat → Nat → Nat
  | _,0 => 0
  | j,m+1 => (8*j+6) + loopClock (j+1) m

theorem convert_all (j m : Nat) :
    run0 table (loopClock j m) (mid j m) = some (mid (j+m) 0) := by
  induction m generalizing j with
  | zero => simp [loopClock,run0]
  | succ m ih =>
    have H := join0 (convert_one j m) (ih (j+1))
    simpa only [loopClock,show j+1+m=j+(m+1) by omega] using H

theorem loopClock_closed (j m : Nat) :
    loopClock j m = 8*j*m+4*m*m+2*m := by
  induction m generalizing j with
  | zero => simp [loopClock]
  | succ m ih =>
    simp only [loopClock,ih,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega

theorem finish (k : Nat) :
    run0 table (4*k+15) (mid k 0) = some (stage (2*k+3)) := by
  let p := 2*k+2
  have hr : rep [false,true] (2*k)++tailWord =
      rep [false,true] p++[false] := by
    dsimp [p]
    rw [repeat_add [false,true] (2*k) 2]
    simp only [tailWord,rep,List.append_nil,List.append_assoc]
  have h1 := startB (rep [false,true] p++[false])
  have h2 := sweepR table 1 [true] [] [false,true] [true,false] 2
    rightStep p [true] [false]
  simp only [List.nil_append,List.append_assoc] at h2
  have h3 := finish9 (rep [true,false] p++[true])
  have ha : [false,false]++(rep [true,false] p++[true]) =
      [false]++rep [false,true] (p+1) :=
    congrArg (fun xs => [false]++xs) (alt p)
  rw [ha] at h3
  have H := join0 (join0 h1 h2) h3
  have h0 : mid k 0 = ⟨4,[],rep [false,true] p++[false]⟩ := by
    unfold mid
    rw [show rep [true,true] 0 = [] by rfl,List.append_nil,hr]
  rw [h0,show 4*k+15=2+2*p+9 by dsimp [p]; omega]
  rw [show 2*k+3=p+1 by dsimp [p]; omega]
  exact H

theorem growth (k : Nat) :
    run0 table (4*k*k+8*k+25) (stage k) = some (stage (2*k+3)) := by
  have h := convert_all 0 k
  simp only [loopClock_closed,Nat.zero_mul,Nat.mul_zero,Nat.zero_add] at h
  have H := join0 (join0 (prepare k) h) (finish k)
  rw [show 4*k*k+8*k+25=(10+2*k)+(4*k*k+2*k)+(4*k+15) by omega]
  exact H

def parameter : Nat → Nat
  | 0 => 0
  | n+1 => 2*parameter n+3

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun n => stage (parameter n)) 8
    (fun n => 4*parameter n*parameter n+8*parameter n+25)
    entry (by intro n; omega) (by intro n; exact growth (parameter n)) m hm

theorem cover (B : Nat) : Cover (WeightedBound B) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms growth
#print axioms never
#print axioms cover
end BB6.Agent16Raw44B10RA161
