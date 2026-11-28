import Raw55RECounter
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55LB.M747
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent9Raw55RE

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,false,1⟩)
  | 5,false => some (some ⟨true,true,4⟩)
  | _,_ => none

def boundary (xs : List Bool) : Z0 := ⟨2,[false,true,true],[true,false,false] ++ xs⟩

theorem setup (xs : List Bool) : run0 table 5 (boundary xs) = some ⟨5,[false,true,true,false,true,true],xs⟩ := by rfl

theorem carry (n j : Nat) (R : List Bool) :
    run0 table (3*n) ⟨5,false :: o (j+2) ++ [false,true,true],o n ++ R⟩ =
      some ⟨5,false :: o (j+n+2) ++ [false,true,true],R⟩ := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h := ih (j+1)
    rw [show j+1+n+2=j+(n+1)+2 by omega] at h
    have h0 : run0 table 3 ⟨5,false :: o (j+2) ++ [false,true,true],o (n+1) ++ R⟩ = some ⟨5,false :: o (j+1+2) ++ [false,true,true],o n ++ R⟩ := by rfl
    have H := join0 h0 h
    rw [show 3+3*n=3*(n+1) by omega] at H
    exact H

theorem turn (n : Nat) (R : List Bool) : run0 table 3 ⟨5,false :: o (n+2) ++ [false,true,true],false::R⟩ = some ⟨2,o (n+2) ++ [false,true,true],false::true::R⟩ := by rfl

theorem turnEmpty (n : Nat) : run0 table 3 ⟨5,false :: o (n+2) ++ [false,true,true],[]⟩ = some ⟨2,o (n+2) ++ [false,true,true],[false,true]⟩ := by rfl

theorem scanBack (n j : Nat) (R : List Bool) : run0 table n ⟨2,o n ++ [false,true,true],z j ++ true::R⟩ = some ⟨2,[false,true,true],z (j+n) ++ true::R⟩ := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h := ih (j+1)
    rw [show j+1+n=j+(n+1) by omega] at h
    exact h

theorem finish (n : Nat) (R : List Bool) : run0 table 6 ⟨2,[false,true,true],z (n+3) ++ true::R⟩ = some (boundary (z n ++ true::R)) := by rfl

theorem advance (xs : List Bool) : run0 table (16+4*lead xs) (boundary xs) = some (boundary (inc xs)) := by
  obtain ⟨R,hx,hi⟩ := word_shape xs
  let n := lead xs
  change run0 table (16+4*n) (boundary xs) = some (boundary (inc xs))
  have h1 := setup xs
  have h3 := scanBack (n+2) 1 R
  rw [show 1+(n+2)=n+3 by omega] at h3
  have h4 := finish n R
  rw [hi]
  rcases hx with hx | ⟨hx,hr⟩
  · have h2 := carry n 0 (false::R)
    rw [←hx,show 0+n+2=n+2 by omega] at h2
    have h := join0 (join0 (join0 (join0 h1 h2) (turn n R)) h3) h4
    rw [show 5+3*n+3+(n+2)+6=16+4*n by omega] at h
    exact h
  · subst R
    have h2 := carry n 0 []
    rw [List.append_nil,←hx,show 0+n+2=n+2 by omega] at h2
    have h := join0 (join0 (join0 (join0 h1 h2) (turnEmpty n)) h3) h4
    rw [show 5+3*n+3+(n+2)+6=16+4*n by omega] at h
    exact h

def words : Nat → List Bool
  | 0 => [true]
  | n+1 => inc (words n)

theorem first : run0 table 24 ⟨0,[],[]⟩ = some (boundary (words 0)) := by rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_growth table (fun n => boundary (words n)) 24
    (fun n => 16+4*lead (words n)) first (by intro n; omega) (fun n => advance (words n)) m hm
#print axioms never
end BB6.Agent9Raw55LB.M747

namespace BB6.Agent9Raw55LB.Block3
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent9Raw55RE

def table (k : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨k,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,if k then 2 else 0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,false,1⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

def enc (k : Bool) : List Bool → List Bool
  | [] => []
  | b::R => b :: (b && k) :: (b && k) :: enc k R

def boundary (k : Bool) (xs : List Bool) : Z0 := ⟨1,[false,true,false],enc k xs⟩

def ones (k : Bool) : Nat → List Bool
  | 0 => []
  | n+1 => true::k::k::ones k n

theorem enc_app (k : Bool) (xs R : List Bool) : enc k (xs++R) = enc k xs ++ enc k R := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [enc,ih]

theorem enc_o (k : Bool) (n : Nat) : enc k (o n) = ones k n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [enc,o,ones,ih]

theorem enc_z (k : Bool) (n : Nat) : enc k (z n) = z (3*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 3*(n+1)=3*n+3 by omega]; simp [z,enc,ih]

theorem carryB (n j : Nat) (R : List Bool) : run0 (table false) (3*n) ⟨1,false::o (j+1) ++ [false],ones false n ++ R⟩ = some ⟨1,false::o (j+3*n+1) ++ [false],R⟩ := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h0 : run0 (table false) 3 ⟨1,false::o (j+1) ++ [false],ones false (n+1) ++ R⟩ = some ⟨1,false::o (j+3+1) ++ [false],ones false n ++ R⟩ := by rfl
    have h := ih (j+3)
    have H := join0 h0 h
    rw [show j+3+3*n+1=j+3*(n+1)+1 by omega,show 3+3*n=3*(n+1) by omega] at H
    exact H

theorem carryC (n j : Nat) (R : List Bool) : run0 (table true) (n+1) ⟨2,true::o j ++ [false],o n ++ false::R⟩ = some ⟨2,false::o (j+n+1) ++ [false],R⟩ := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h := ih (j+1)
    rw [show j+1+n+1=j+(n+1)+1 by omega] at h
    exact h

theorem carryCEmpty (n j : Nat) : run0 (table true) (n+1) ⟨2,true::o j ++ [false],o n⟩ = some ⟨2,false::o (j+n+1) ++ [false],[]⟩ := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h := ih (j+1)
    rw [show j+1+n+1=j+(n+1)+1 by omega] at h
    exact h

theorem ones_true (n : Nat) : ones true n = o (3*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 3*(n+1)=3*n+3 by omega]; simp [ones,o,ih]

theorem scanPrefix (k : Bool) (n : Nat) (R : List Bool) : run0 (table k) (3*n+1) ⟨1,[false,true,false],ones k n ++ false::R⟩ = some ⟨2,false::o (3*n+2) ++ [false],R⟩ := by
  cases k with
  | false =>
    have h := carryB n 0 (false::R)
    rw [show 0+3*n+1=3*n+1 by omega] at h
    have h1 : run0 (table false) 1 ⟨1,false::o (3*n+1) ++ [false],false::R⟩ = some ⟨2,false::o (3*n+2) ++ [false],R⟩ := by rfl
    exact join0 h h1
  | true =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [ones_true,show 3*(n+1)=3*n+3 by omega]
      have h0 : run0 (table true) 1 ⟨1,[false,true,false],o (3*n+3) ++ false::R⟩ = some ⟨2,true::o 2 ++ [false],o (3*n+2) ++ false::R⟩ := by rfl
      have h := carryC (3*n+2) 2 R
      have H := join0 h0 h
      rw [show 1+(3*n+2+1)=3*n+3+1 by omega,show 2+(3*n+2)+1=3*n+3+2 by omega] at H
      exact H

theorem prefixEmpty (k : Bool) (n : Nat) : run0 (table k) (3*n+1) ⟨1,[false,true,false],ones k n⟩ = some ⟨2,false::o (3*n+2) ++ [false],[]⟩ := by
  cases k with
  | false =>
    have h := carryB n 0 []
    rw [List.append_nil,show 0+3*n+1=3*n+1 by omega] at h
    have h1 : run0 (table false) 1 ⟨1,false::o (3*n+1) ++ [false],[]⟩ = some ⟨2,false::o (3*n+2) ++ [false],[]⟩ := by rfl
    exact join0 h h1
  | true =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [ones_true,show 3*(n+1)=3*n+3 by omega]
      have h0 : run0 (table true) 1 ⟨1,[false,true,false],o (3*n+3)⟩ = some ⟨2,true::o 2 ++ [false],o (3*n+2)⟩ := by rfl
      have h := carryCEmpty (3*n+2) 2
      have H := join0 h0 h
      rw [show 1+(3*n+2+1)=3*n+3+1 by omega,show 2+(3*n+2)+1=3*n+3+2 by omega] at H
      exact H

theorem turn (k : Bool) (n : Nat) (R : List Bool) : run0 (table k) 15 ⟨2,false::o (3*n+2) ++ [false],false::false::R⟩ = some ⟨5,o (3*n+2) ++ [false],true::k::k::R⟩ := by cases k <;> rfl

theorem turnEmpty (k : Bool) (n : Nat) : run0 (table k) 15 ⟨2,false::o (3*n+2) ++ [false],[]⟩ = some ⟨5,o (3*n+2) ++ [false],[true,k,k]⟩ := by cases k <;> rfl

theorem back (k : Bool) (n j : Nat) (R : List Bool) : run0 (table k) n ⟨5,o n ++ [false],z j ++ R⟩ = some ⟨5,[false],z (j+n) ++ R⟩ := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h := ih (j+1)
    rw [show j+1+n=j+(n+1) by omega] at h
    exact h

theorem finish (k : Bool) (n : Nat) (R : List Bool) : run0 (table k) (3*n+4) ⟨5,o (3*n+2) ++ [false],true::k::k::R⟩ = some ⟨1,[false,true,false],z (3*n) ++ true::k::k::R⟩ := by
  have h := back k (3*n+2) 0 (true::k::k::R)
  rw [Nat.zero_add] at h
  have h1 : run0 (table k) 2 ⟨5,[false],z (3*n+2) ++ true::k::k::R⟩ = some ⟨1,[false,true,false],z (3*n) ++ true::k::k::R⟩ := by rfl
  have H := join0 h h1
  rw [show (3*n+2)+2=3*n+4 by omega] at H
  exact H

theorem advance (k : Bool) (xs : List Bool) : run0 (table k) (20+6*lead xs) (boundary k xs) = some (boundary k (inc xs)) := by
  obtain ⟨R,hx,hi⟩ := word_shape xs
  let n := lead xs
  change run0 (table k) (20+6*n) (boundary k xs) = some (boundary k (inc xs))
  have h3 := finish k n (enc k R)
  rw [hi]
  simp only [boundary,enc_app,enc_z,enc,Bool.true_and]
  change run0 (table k) (20+6*n) ⟨1,[false,true,false],enc k xs⟩ = some ⟨1,[false,true,false],z (3*n) ++ true::k::k::enc k R⟩
  rcases hx with hx | ⟨hx,hr⟩
  · have h1 := scanPrefix k n (false::false::enc k R)
    have h := join0 (join0 h1 (turn k n (enc k R))) h3
    rw [show (3*n+1)+15+(3*n+4)=20+6*n by omega] at h
    have he := congrArg (enc k) hx
    rw [enc_app,enc_o] at he
    rw [he]
    exact h
  · subst R
    have h1 := prefixEmpty k n
    have h := join0 (join0 h1 (turnEmpty k n)) h3
    rw [show (3*n+1)+15+(3*n+4)=20+6*n by omega] at h
    have he := congrArg (enc k) hx
    rw [enc_o] at he
    rw [he]
    exact h

def words : Nat → List Bool
  | 0 => [true]
  | n+1 => inc (words n)

theorem first (k : Bool) : run0 (table k) 21 ⟨0,[],[]⟩ = some (boundary k (words 0)) := by cases k <;> rfl

theorem never (k : Bool) (m : Machine) (hm : compatible (table k) m) : NeverHalts m := by
  apply never_of_growth (table k) (fun n => boundary k (words n)) 21
    (fun n => 20+6*lead (words n)) (first k) (by intro n; omega) (fun n => advance k (words n)) m hm
#print axioms never
end BB6.Agent9Raw55LB.Block3
