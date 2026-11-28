import SweepPumping

/- Derived from Raw55RECounter: E1=1LC replaces the 0RE right-erasure
   by a three-move C0,D1,E1 equivalent on the zero-framed scan.
   All literal transitions and changed costs are independently checked. -/

set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55LC
open BB6Coverage BB6Coverage.Agent31Pump

def z : Nat → List Bool
  | 0 => []
  | n+1 => false :: z n
def o : Nat → List Bool
  | 0 => []
  | n+1 => true :: o n

def inc : List Bool → List Bool
  | [] => [true]
  | false :: R => true :: R
  | true :: R => false :: inc R

def lead : List Bool → Nat
  | true :: R => lead R + 1
  | _ => 0

theorem word_shape (xs : List Bool) : ∃ R,
    (xs = o (lead xs) ++ false :: R ∨ xs = o (lead xs) ∧ R = []) ∧
    inc xs = z (lead xs) ++ true :: R := by
  induction xs with
  | nil => exact ⟨[], Or.inr ⟨rfl,rfl⟩,rfl⟩
  | cons b xs ih =>
    cases b with
    | false => exact ⟨xs,Or.inl rfl,rfl⟩
    | true =>
      obtain ⟨R,h1,h2⟩ := ih
      refine ⟨R,?_,?_⟩
      · rcases h1 with h | ⟨h,hR⟩
        · exact Or.inl (congrArg (List.cons true) h)
        · exact Or.inr ⟨congrArg (List.cons true) h,hR⟩
      · exact congrArg (List.cons false) h2

inductive Kind where | m1265 | m1266 | m1274 | m1275

def q : Kind → Fin 6
  | .m1265 | .m1266 => 0
  | _ => 1

def table (k : Kind) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨true,false,2⟩)
  | 5,false => some (some ⟨false,false,5⟩)
  | 5,true => some (some ⟨true,false,q k⟩)
  | 0,true => match k with
      | .m1265 | .m1274 => some (some ⟨false,true,0⟩)
      | _ => none
  | 1,true => match k with
      | .m1265 => some (some ⟨false,false,0⟩)
      | .m1266 => some (some ⟨false,false,2⟩)
      | .m1275 => some (some ⟨false,true,0⟩)
      | _ => none
  | 2,true => match k with
      | .m1266 => some (some ⟨false,true,0⟩)
      | .m1274 => some (some ⟨false,false,0⟩)
      | .m1275 => some (some ⟨false,false,1⟩)
      | _ => none
  | _,_ => none

def boundary (k : Kind) (xs : List Bool) : Z0 := ⟨q k,[false],[true,false,false,false] ++ xs⟩

theorem setup (k : Kind) (xs : List Bool) :
    run0 (table k) 12 (boundary k xs) = some ⟨4,[true,false,false,true,false],xs⟩ := by
  cases k <;> rfl

theorem scan (k : Kind) (n j : Nat) (R : List Bool) :
    run0 (table k) (3*n) ⟨4,true :: z (j+1) ++ [true,false],o n ++ R⟩ =
      some ⟨4,true :: z (j+n+1) ++ [true,false],R⟩ := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h := ih (j+1)
    rw [show j+1+n+1=j+(n+1)+1 by omega] at h
    rw [show 3*(n+1)=3*n+3 by omega]
    exact h

theorem back (k : Kind) (n j : Nat) (R : List Bool) :
    run0 (table k) n ⟨5,z n ++ [true,false],z j ++ R⟩ =
      some ⟨5,[true,false],z (j+n) ++ R⟩ := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h := ih (j+1)
    rw [show j+1+n=j+(n+1) by omega] at h
    exact h

theorem turn (k : Kind) (n : Nat) (R : List Bool) :
    run0 (table k) 4 ⟨4,true :: z (n+2) ++ [true,false],false :: R⟩ =
      some ⟨5,z (n+3) ++ [true,false],true :: R⟩ := by rfl

theorem turnEmpty (k : Kind) (n : Nat) :
    run0 (table k) 4 ⟨4,true :: z (n+2) ++ [true,false],[]⟩ =
      some ⟨5,z (n+3) ++ [true,false],[true]⟩ := by rfl

theorem finish (k : Kind) (n : Nat) (R : List Bool) :
    run0 (table k) (n+4) ⟨5,z (n+3) ++ [true,false],true :: R⟩ =
      some (boundary k (z n ++ true :: R)) := by
  have h := back k (n+3) 0 (true :: R)
  rw [Nat.zero_add] at h
  change run0 (table k) (n+3) ⟨5,z (n+3) ++ [true,false],true :: R⟩ = some ⟨5,[true,false],z (n+3) ++ true :: R⟩ at h
  have h' : run0 (table k) 1 ⟨5,[true,false],z (n+3) ++ true :: R⟩ =
      some (boundary k (z n ++ true :: R)) := by
    rw [show n+3=n+1+1+1 by omega]
    cases k <;> rfl
  have hh := join0 h h'
  exact hh

theorem advance (k : Kind) (xs : List Bool) :
    run0 (table k) (20+4*lead xs) (boundary k xs) = some (boundary k (inc xs)) := by
  obtain ⟨R,hx,hi⟩ := word_shape xs
  let n := lead xs
  change run0 (table k) (20+4*n) (boundary k xs) = some (boundary k (inc xs))
  have h1 := setup k xs
  have h3 := finish k n R
  rw [hi]
  rcases hx with hx | ⟨hx,hr⟩
  · have h2 := scan k n 1 (false :: R)
    rw [← hx,show 1+n+1=n+2 by omega] at h2
    have h := join0 (join0 (join0 h1 h2) (turn k n R)) h3
    rw [show 12+3*n+4+(n+4)=20+4*n by omega] at h
    exact h
  · subst R
    have h2 := scan k n 1 []
    rw [List.append_nil,← hx,show 1+n+1=n+2 by omega] at h2
    have h := join0 (join0 (join0 h1 h2) (turnEmpty k n)) h3
    rw [show 12+3*n+4+(n+4)=20+4*n by omega] at h
    exact h

def words : Nat → List Bool
  | 0 => [false,true]
  | n+1 => inc (words n)

theorem first (k : Kind) : run0 (table k) 41 ⟨0,[],[]⟩ = some (boundary k (words 0)) := by
  cases k <;> rfl

theorem never (k : Kind) (m : Machine) (hm : compatible (table k) m) : NeverHalts m := by
  apply never_of_growth (table k) (fun n => boundary k (words n)) 41
    (fun n => 20+4*lead (words n)) (first k) (by intro n; omega) (fun n => advance k (words n)) m hm

#print axioms never
end BB6.Agent9Raw55LC

namespace BB6.Agent9Raw55LC.BlockCounter
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent9Raw55LC

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨true,false,2⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

def blocks : List Bool → List Bool
  | [] => []
  | b::xs => b::b::b::b::blocks xs

theorem blocks_append (x y : List Bool) : blocks (x++y) = blocks x ++ blocks y := by
  induction x with
  | nil => rfl
  | cons b xs ih => simp only [List.cons_append,blocks,ih]

theorem blocks_o (n : Nat) : blocks (o n) = o (4*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 4*(n+1)=4*n+4 by omega]; simp only [o,blocks,ih]

theorem blocks_z (n : Nat) : blocks (z n) = z (4*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 4*(n+1)=4*n+4 by omega]; simp only [z,blocks,ih]

def boundary (xs : List Bool) : Z0 := ⟨0,[false,false],blocks xs⟩

theorem scanB (n j : Nat) (R : List Bool) :
    run0 table n ⟨1,true :: o j ++ [false],o n ++ false :: R⟩ =
      some ⟨1,true :: o (j+n) ++ [false],false :: R⟩ := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h := ih (j+1)
    rw [show j+1+n=j+(n+1) by omega] at h
    exact h

theorem scanBEmpty (n j : Nat) :
    run0 table n ⟨1,true :: o j ++ [false],o n⟩ =
      some ⟨1,true :: o (j+n) ++ [false],[]⟩ := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h := ih (j+1)
    rw [show j+1+n=j+(n+1) by omega] at h
    exact h

theorem entryB (k : Nat) (R : List Bool) :
    run0 table (k+1) ⟨0,[false,false],o k ++ false :: R⟩ =
      some ⟨1,false :: o (k+1) ++ [false],R⟩ := by
  cases k with
  | zero => rfl
  | succ k =>
    have h0 : run0 table 1 ⟨0,[false,false],o (k+1) ++ false :: R⟩ =
      some ⟨1,true :: o 1 ++ [false],o k ++ false :: R⟩ := by rfl
    have h1 := scanB k 1 R
    have h2 : run0 table 1 ⟨1,true :: o (1+k) ++ [false],false :: R⟩ =
      some ⟨1,false :: o (k+2) ++ [false],R⟩ := by
      rw [show k+2=1+k+1 by omega]
      rfl
    have h := join0 (join0 h0 h1) h2
    rw [show 1+k+1=k+1+1 by omega] at h
    exact h

theorem entryBEmpty (k : Nat) :
    run0 table (k+1) ⟨0,[false,false],o k⟩ =
      some ⟨1,false :: o (k+1) ++ [false],[]⟩ := by
  cases k with
  | zero => rfl
  | succ k =>
    have h0 : run0 table 1 ⟨0,[false,false],o (k+1)⟩ =
      some ⟨1,true :: o 1 ++ [false],o k⟩ := by rfl
    have h1 := scanBEmpty k 1
    have h2 : run0 table 1 ⟨1,true :: o (1+k) ++ [false],[]⟩ =
      some ⟨1,false :: o (k+2) ++ [false],[]⟩ := by
      rw [show k+2=1+k+1 by omega]
      rfl
    have h := join0 (join0 h0 h1) h2
    rw [show 1+k+1=k+1+1 by omega] at h
    exact h

theorem process (k : Nat) (R : List Bool) :
    run0 table 13 ⟨1,false :: o (k+1) ++ [false],z 3 ++ R⟩ =
      some ⟨0,[true,false,false,false] ++ o (k+1) ++ [false],R⟩ := by rfl

theorem processEmpty (k : Nat) :
    run0 table 13 ⟨1,false :: o (k+1) ++ [false],[]⟩ =
      some ⟨0,[true,false,false,false] ++ o (k+1) ++ [false],[]⟩ := by rfl

theorem reachF (k : Nat) (R : List Bool) :
    run0 table 8 ⟨0,[true,false,false,false] ++ o (k+1) ++ [false],R⟩ =
      some ⟨5,o (k+1) ++ [false],o 4 ++ R⟩ := by rfl

theorem scanF (n j : Nat) (R : List Bool) :
    run0 table n ⟨5,o n ++ [false],z j ++ R⟩ =
      some ⟨5,[false],z (j+n) ++ R⟩ := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h := ih (j+1)
    rw [show j+1+n=j+(n+1) by omega] at h
    exact h

theorem backA (k : Nat) (R : List Bool) :
    run0 table (k+10) ⟨0,[true,false,false,false] ++ o (k+1) ++ [false],R⟩ =
      some ⟨0,[false,false],z k ++ o 4 ++ R⟩ := by
  have h0 := reachF k R
  have h1 := scanF (k+1) 0 (o 4 ++ R)
  rw [Nat.zero_add] at h1
  have h2 : run0 table 1 ⟨5,[false],z (k+1) ++ (o 4 ++ R)⟩ =
      some ⟨0,[false,false],z k ++ (o 4 ++ R)⟩ := by rfl
  have h := join0 (join0 h0 h1) h2
  rw [show 8+(k+1)+1=k+10 by omega] at h
  simpa only [List.append_assoc] using h

theorem carry (k : Nat) (R : List Bool) :
    run0 table (2*k+24) ⟨0,[false,false],o k ++ z 4 ++ R⟩ =
      some ⟨0,[false,false],z k ++ o 4 ++ R⟩ := by
  have h0 := entryB k (z 3 ++ R)
  have h1 := process k R
  have h2 := backA k R
  have h := join0 (join0 h0 h1) h2
  rw [show (k+1)+13+(k+10)=2*k+24 by omega] at h
  simp only [List.append_assoc]
  change run0 table (2*k+24) ⟨0,[false,false],o k ++ false :: (z 3 ++ R)⟩ = _
  simpa only [List.append_assoc] using h

theorem carryEmpty (k : Nat) :
    run0 table (2*k+24) ⟨0,[false,false],o k⟩ =
      some ⟨0,[false,false],z k ++ o 4⟩ := by
  have h0 := entryBEmpty k
  have h1 := processEmpty k
  have h2 := backA k []
  have h := join0 (join0 h0 h1) h2
  rw [show (k+1)+13+(k+10)=2*k+24 by omega,List.append_nil] at h
  exact h

theorem advance (xs : List Bool) :
    run0 table (24+8*lead xs) (boundary xs) = some (boundary (inc xs)) := by
  obtain ⟨R,hx,hi⟩ := word_shape xs
  let n := lead xs
  change run0 table (24+8*n) (boundary xs) = some (boundary (inc xs))
  unfold boundary
  rw [hi,blocks_append,blocks_z]
  rcases hx with hx | ⟨hx,hr⟩
  · have hxs : blocks xs = o (4*n) ++ z 4 ++ blocks R := by
      rw [hx,blocks_append,blocks_o]
      simp only [List.append_assoc]
      rfl
    rw [hxs]
    have h := carry (4*n) (blocks R)
    rw [show 2*(4*n)+24=24+8*n by omega] at h
    simp only [List.append_assoc]
    change run0 table (24+8*n) ⟨0,[false,false],o (4*n) ++ (z 4 ++ blocks R)⟩ = some ⟨0,[false,false],z (4*n) ++ (o 4 ++ blocks R)⟩
    simpa only [List.append_assoc] using h
  · subst R
    have hxs : blocks xs = o (4*n) := by rw [hx,blocks_o]
    rw [hxs]
    have h := carryEmpty (4*n)
    rw [show 2*(4*n)+24=24+8*n by omega] at h
    exact h

def words : Nat → List Bool
  | 0 => [true]
  | n+1 => inc (words n)

theorem first : run0 table 24 ⟨0,[],[]⟩ = some (boundary (words 0)) := by rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_growth table (fun n => boundary (words n)) 24
    (fun n => 24+8*lead (words n)) first (by intro n; omega) (fun n => advance (words n)) m hm

#print axioms never
end BB6.Agent9Raw55LC.BlockCounter
