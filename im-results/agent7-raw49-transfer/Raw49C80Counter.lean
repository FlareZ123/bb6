import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent7Raw49C80Counter
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,2⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨false,true,2⟩)
  | 5,true => some (some ⟨false,true,4⟩)
  | _,_ => none

def digits : List Bool → List Bool
  | [] => []
  | b::w => b::b::b::digits w

def inc : List Bool → List Bool
  | [] => [true]
  | false::w => true::w
  | true::w => false::inc w

def lead : List Bool → Nat
  | true::w => 1+lead w
  | _ => 0

def Z (k : Nat) := rep [false] k
def O (k : Nat) := rep [true] k
def P := [false,false,true,true]
def Q := [false,true,true,true]
def S := [false,true,true,true,true,true,true]

theorem zadd (a b : Nat) : Z (a+b) = Z a ++ Z b := by
  induction a with
  | zero => simp [Z,rep]
  | succ a ih =>
    rw [Nat.succ_add]
    change false :: Z (a+b) = false :: (Z a ++ Z b)
    rw [ih]

theorem carry_one (L R : List Bool) :
    run0 table 5 ⟨0,false::L,true::true::true::true::R⟩ =
      some ⟨0,false::true::true::true::L,true::R⟩ := by rfl

theorem carry_zero (L R : List Bool) :
    run0 table 9 ⟨0,false::L,true::false::false::false::R⟩ =
      some ⟨4,true::true::L,true::true::true::R⟩ := by rfl

theorem carry_nil (L : List Bool) :
    run0 table 9 ⟨0,false::L,[true]⟩ =
      some ⟨4,true::true::L,[true,true,true]⟩ := by rfl

theorem eraseOne (L R : List Bool) :
    run0 table 1 ⟨4,[]++[true]++L,[]++R⟩ = some ⟨4,[]++L,[]++[false]++R⟩ := by rfl

theorem erase (k : Nat) (L R : List Bool) :
    run0 table k ⟨4,O k++L,R⟩ = some ⟨4,L,Z k++R⟩ := by
  simpa [O,Z] using sweepL table 4 [] [] [true] [false] 1 eraseOne k L R

theorem carryBack (w : List Bool) (k : Nat) (T : List Bool) :
    run0 table (k+11+8*lead w) ⟨0,false::(O k++T),true::digits w⟩ =
      some ⟨4,T,Z (k+2)++digits (inc w)⟩ := by
  induction w generalizing k with
  | nil =>
    have h := join0 (carry_nil (O k++T)) (erase (k+2) T [true,true,true])
    simpa [lead,inc,digits,show 9+(k+2)=k+11 by omega] using h
  | cons b w ih =>
    cases b
    · have h := join0 (carry_zero (O k++T) (digits w)) (erase (k+2) T (true::true::true::digits w))
      simpa [lead,inc,digits,show 9+(k+2)=k+11 by omega] using h
    · have h := join0 (carry_one (O k++T) (digits w)) (ih (k+3))
      rw [show k+3+2=k+2+3 by omega, zadd (k+2) 3] at h
      simpa only [lead,inc,digits,List.append_assoc,show Z 3 = [false,false,false] by rfl,List.cons_append,List.nil_append,show 5+(k+3+11+8*lead w)=k+11+8*(1+lead w) by omega] using h

def cylinder (n : Nat) (w : List Bool) : Z0 := ⟨0,[false,true],Z 6++rep P n++Z 5++digits w⟩

theorem setup (R : List Bool) :
    run0 table 60 ⟨0,[false,true],Z 8++R⟩ = some ⟨0,[false,true,false,true,true,true,true,true,true],[true,true,false,false]++R⟩ := by rfl

theorem setupGeneral (n : Nat) (w : List Bool) :
    run0 table 60 (cylinder n w) = some ⟨0,[false,true]++S,[true,true]++rep P n++Z 5++digits w⟩ := by
  cases n with
  | zero => exact setup (Z 3++digits w)
  | succ n => exact setup ([true,true]++rep P n++Z 5++digits w)

theorem forwardOne (L R : List Bool) :
    run0 table 4 ⟨0,[false,true]++L,[true,true]++P++R⟩ =
      some ⟨0,[false,true]++Q++L,[true,true]++R⟩ := by rfl

theorem forward (n : Nat) (w : List Bool) :
    run0 table (4*n) ⟨0,[false,true]++S,[true,true]++rep P n++Z 5++digits w⟩ =
      some ⟨0,[false,true]++rep Q n++S,[true,true]++Z 5++digits w⟩ := by
  simpa only [List.append_assoc] using sweepR table 0 [false,true] [true,true] P Q 4 forwardOne n S (Z 5++digits w)

theorem beginCarry (L R : List Bool) :
    run0 table 22 ⟨0,[false,true]++L,[true,true]++Z 5++R⟩ =
      some ⟨0,false::(O 7++L),true::R⟩ := by rfl

theorem backOne (L R : List Bool) :
    run0 table 14 ⟨4,[]++Q++L,Z 4++R⟩ =
      some ⟨4,[]++L,Z 4++P++R⟩ := by rfl

theorem back (n : Nat) (w : List Bool) :
    run0 table (14*n) ⟨4,rep Q n++S,Z 9++digits w⟩ =
      some ⟨4,S,Z 4++rep P n++Z 5++digits w⟩ := by
  rw [show Z 9 = Z 4 ++ Z 5 by rfl]
  simpa only [List.nil_append,List.append_assoc] using sweepL table 4 [] (Z 4) Q P 14 backOne n S (Z 5++digits w)

theorem finish (R : List Bool) :
    run0 table 18 ⟨4,S,Z 4++R⟩ = some ⟨0,[false,true],Z 6++P++R⟩ := by rfl

theorem growth (n : Nat) (w : List Bool) :
    run0 table (118+18*n+8*lead w) (cylinder n w) = some (cylinder (n+1) (inc w)) := by
  have h1 := join0 (setupGeneral n w) (forward n w)
  have h2 := join0 h1 (beginCarry (rep Q n++S) (digits w))
  have h3 := join0 h2 (carryBack w 7 (rep Q n++S))
  have h4 := join0 h3 (back n (inc w))
  have h5 := join0 h4 (finish (rep P n++Z 5++digits (inc w)))
  simpa only [cylinder,rep,List.append_assoc,show 60+4*n+22+(7+11+8*lead w)+14*n+18=118+18*n+8*lead w by omega] using h5

def count : Nat → List Bool
  | 0 => [true]
  | k+1 => inc (count k)
def family (k : Nat) : Z0 := cylinder (k+1) (count k)
def cost (k : Nat) := 118+18*(k+1)+8*lead (count k)

theorem entry : run0 table 124 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 124 cost entry (by intro k; unfold cost; omega)
    (by intro k; exact growth (k+1) (count k)) m hm

#print axioms growth
#print axioms never
end BB6.Agent7Raw49C80Counter
