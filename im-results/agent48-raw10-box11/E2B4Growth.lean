import SweepPumping
import Box11BranchCore

namespace BB6.Agent48E2B4Growth
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent49Box6 BB6.Agent48Box11Branch
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Row9
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,5⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,0⟩)
  | 5,false => some (some ⟨false,true,2⟩)
  | _,_ => none

def P : List Bool := [false,false,true,true,false,false,true,true]
def Q : List Bool := [false,true,true,false,false,true,true,false]
def U : List Bool := [true,true,false,true,true,true,false,true]
def frameWord : List Bool := [false,true,true,true,true,false,false,true,true,false,false,true,true,true,true]
def family (n : Nat) : Z0 := ⟨0,frameWord ++ rep P n ++ [false],[]⟩

theorem seed : run0 table 101 ⟨0,[],[]⟩ = some (family 0) := by rfl

-- The fixed turns do not query or alter the arbitrary untouched tail.
theorem prepare (W : List Bool) :
    run0 table 43 ⟨0,frameWord ++ W,[]⟩ =
      some ⟨4,W,[false,true,false,false,true,false,true,true,false,true,true,false,true,false,false,true]⟩ := by rfl

theorem leftOne (L R : List Bool) :
    run0 table 40 ⟨4,[false] ++ Q ++ L,[false,true,false,false] ++ R⟩ =
      some ⟨4,[false] ++ L,[false,true,false,false] ++ U ++ R⟩ := by rfl

theorem turn (W : List Bool) :
    run0 table 14 ⟨4,[false],[false,true,false,false] ++ W⟩ =
      some ⟨0,[false,false],[true,false,true,true,false,true] ++ W⟩ := by rfl

theorem rightOne (L R : List Bool) :
    run0 table 28 ⟨0,[false] ++ L,[true,false,true,true,false,true] ++ U ++ R⟩ =
      some ⟨0,[false] ++ P ++ L,[true,false,true,true,false,true] ++ R⟩ := by rfl

theorem finish (W : List Bool) :
    run0 table 108 ⟨0,[false] ++ W,[true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,false,true]⟩ =
      some ⟨0,frameWord ++ P ++ W,[]⟩ := by rfl

theorem growth (n : Nat) :
    run0 table (165+68*n) (family n) = some (family (n+1)) := by
  have h0 : run0 table 43 (family n) =
      some ⟨4,rep P n ++ [false],[false,true,false,false,true,false,true,true,false,true,true,false,true,false,false,true]⟩ := by
    simpa only [family,List.append_assoc] using prepare (rep P n ++ [false])
  have rot : rep P n ++ [false] = [false] ++ rep Q n := by
    exact (rotate false [false,true,true,false,false,true,true] n).symm
  rw [rot] at h0
  have h1 : run0 table (40*n) ⟨4,[false] ++ rep Q n,[false,true,false,false,true,false,true,true,false,true,true,false,true,false,false,true]⟩ =
      some ⟨4,[false],[false,true,false,false] ++ rep U n ++ [true,false,true,true,false,true,true,false,true,false,false,true]⟩ := by
    simpa only [List.append_assoc,List.append_nil,List.nil_append,List.cons_append] using
      sweepL table 4 [false] [false,true,false,false] Q U 40 leftOne n [] [true,false,true,true,false,true,true,false,true,false,false,true]
  have h2 : run0 table 14 ⟨4,[false],[false,true,false,false] ++ rep U n ++ [true,false,true,true,false,true,true,false,true,false,false,true]⟩ =
      some ⟨0,[false,false],[true,false,true,true,false,true] ++ rep U n ++ [true,false,true,true,false,true,true,false,true,false,false,true]⟩ := by
    simpa only [List.append_assoc] using turn (rep U n ++ [true,false,true,true,false,true,true,false,true,false,false,true])
  have h3 : run0 table (28*n) ⟨0,[false,false],[true,false,true,true,false,true] ++ rep U n ++ [true,false,true,true,false,true,true,false,true,false,false,true]⟩ =
      some ⟨0,[false] ++ rep P n ++ [false],[true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,false,true]⟩ := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      sweepR table 0 [false] [true,false,true,true,false,true] U P 28 rightOne n [false] [true,false,true,true,false,true,true,false,true,false,false,true]
  have h4 : run0 table 108 ⟨0,[false] ++ rep P n ++ [false],[true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,false,true]⟩ =
      some (family (n+1)) := by
    simpa only [family,rep,List.append_assoc] using finish (rep P n ++ [false])
  have h := join0 (join0 (join0 (join0 h0 h1) h2) h3) h4
  rwa [show 43+40*n+14+28*n+108=165+68*n by omega] at h

theorem table_eq : table = fromCodes #[8,22,11,4,17,13,11,19,2,1,10,25] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt; omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl

theorem never (m : Machine) (hm : compatible (fromCodes #[8,22,11,4,17,13,11,19,2,1,10,25]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 101 (fun n => 165+68*n) seed (by intro n; omega) growth m hm

#print axioms growth
#print axioms never
end Row9
namespace Row17
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,5⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,true,1⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,true,3⟩)
  | 5,true => some (some ⟨false,true,4⟩)
  | _,_ => none

def family (n m : Nat) : Z0 := ⟨0,[false,true,true,true,true,false,true,true,true,true,false,true,true,true,true,false] ++ rep [true,true,true,true,false] n ++ [false,false,false,true,true,true,true,false,true,true,false] ++ rep [false,true,true,true,true,false,true,true,false] m,[]⟩

theorem seed : run0 table 231 ⟨0,[],[]⟩ = some (family 0 0) := by rfl

/-- Two independent block counts: the second is an untouched tail throughout
    the four variable sweeps. Every epoch inserts one block of each type. -/
theorem growth (n m : Nat) :
    run0 table (234+48*n) (family n m) = some (family (n+1) (m+1)) := by
  have h0 : run0 table (5) (family n m) =
      some ⟨2,[true,true,true,true,false,true,true,true,true,false,true,true,true,true,false] ++ rep [true,true,true,true,false] n ++ [false,false,false,true,true,true,true,false,true,true,false] ++ rep [false,true,true,true,true,false,true,true,false] m,[true,true]⟩ := by
    simp only [family,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] <;> rfl
  have h1 : run0 table (11*n) ⟨2,[true,true,true,true,false,true,true,true,true,false,true,true,true,true,false] ++ rep [true,true,true,true,false] n ++ [false,false,false,true,true,true,true,false,true,true,false] ++ rep [false,true,true,true,true,false,true,true,false] m,[true,true]⟩ =
      some ⟨2,[true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,false,false,false,true,true,true,true,false,true,true,false] ++ rep [false,true,true,true,true,false,true,true,false] m,rep [true,false,true,true,true] n ++ [true,true]⟩ := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using
      (sweepL table 2 [true,true,true,true,false,true,true,true,true,false,true,true,true,true,false] [] [true,true,true,true,false] [true,false,true,true,true] 11
        (by intro L R; rfl) n ([false,false,false,true,true,true,true,false,true,true,false] ++ rep [false,true,true,true,true,false,true,true,false] m) ([true,true]))
  have h2 : run0 table (45) ⟨2,[true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,false,false,false,true,true,true,true,false,true,true,false] ++ rep [false,true,true,true,true,false,true,true,false] m,rep [true,false,true,true,true] n ++ [true,true]⟩ =
      some ⟨0,[false,false,false,true,true,true,true,false,false,true,true,true,true,false,true,true,false] ++ rep [false,true,true,true,true,false,true,true,false] m,[true,true,true,true,true,false,true,true,true] ++ rep [true,false,true,true,true] n ++ [true,true]⟩ := by
    simp only [family,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] <;> rfl
  have h3 : run0 table (13*n) ⟨0,[false,false,false,true,true,true,true,false,false,true,true,true,true,false,true,true,false] ++ rep [false,true,true,true,true,false,true,true,false] m,[true,true,true,true,true,false,true,true,true] ++ rep [true,false,true,true,true] n ++ [true,true]⟩ =
      some ⟨0,[false] ++ rep [true,true,false,true,true] n ++ [false,false,true,true,true,true,false,false,true,true,true,true,false,true,true,false] ++ rep [false,true,true,true,true,false,true,true,false] m,[true,true,true,true,true,false,true,true,true,true,true]⟩ := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using
      (sweepR table 0 [false] [true,true,true,true,true,false,true,true,true] [true,false,true,true,true] [true,true,false,true,true] 13
        (by intro L R; rfl) n ([false,false,true,true,true,true,false,false,true,true,true,true,false,true,true,false] ++ rep [false,true,true,true,true,false,true,true,false] m) ([true,true]))
  have h4 : run0 table (54) ⟨0,[false] ++ rep [true,true,false,true,true] n ++ [false,false,true,true,true,true,false,false,true,true,true,true,false,true,true,false] ++ rep [false,true,true,true,true,false,true,true,false] m,[true,true,true,true,true,false,true,true,true,true,true]⟩ =
      some ⟨2,[true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true] ++ rep [true,true,false,true,true] n ++ [false,false,true,true,true,true,false,false,true,true,true,true,false,true,true,false] ++ rep [false,true,true,true,true,false,true,true,false] m,[true,true]⟩ := by
    simp only [family,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] <;> rfl
  have h5 : run0 table (11*n) ⟨2,[true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true] ++ rep [true,true,false,true,true] n ++ [false,false,true,true,true,true,false,false,true,true,true,true,false,true,true,false] ++ rep [false,true,true,true,true,false,true,true,false] m,[true,true]⟩ =
      some ⟨2,[true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,false,false,true,true,true,true,false,false,true,true,true,true,false,true,true,false] ++ rep [false,true,true,true,true,false,true,true,false] m,rep [true,false,true,true,true] n ++ [true,true]⟩ := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using
      (sweepL table 2 [true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true] [] [true,true,false,true,true] [true,false,true,true,true] 11
        (by intro L R; rfl) n ([false,false,true,true,true,true,false,false,true,true,true,true,false,true,true,false] ++ rep [false,true,true,true,true,false,true,true,false] m) ([true,true]))
  have h6 : run0 table (70) ⟨2,[true,true,true,true,false,true,true,true,true,false,true,true,true,true,false,true,true,false,false,true,true,true,true,false,false,true,true,true,true,false,true,true,false] ++ rep [false,true,true,true,true,false,true,true,false] m,rep [true,false,true,true,true] n ++ [true,true]⟩ =
      some ⟨0,[true,false,false,false,true,true,true,true,false,true,true,false,false,true,true,true,true,false,true,true,false] ++ rep [false,true,true,true,true,false,true,true,false] m,[true,true,true,false,true,true,true,true,false,true,true,true] ++ rep [true,false,true,true,true] n ++ [true,true]⟩ := by
    simp only [family,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] <;> rfl
  have h7 : run0 table (13*n) ⟨0,[true,false,false,false,true,true,true,true,false,true,true,false,false,true,true,true,true,false,true,true,false] ++ rep [false,true,true,true,true,false,true,true,false] m,[true,true,true,false,true,true,true,true,false,true,true,true] ++ rep [true,false,true,true,true] n ++ [true,true]⟩ =
      some ⟨0,[true] ++ rep [true,true,true,true,false] n ++ [false,false,false,true,true,true,true,false,true,true,false,false,true,true,true,true,false,true,true,false] ++ rep [false,true,true,true,true,false,true,true,false] m,[true,true,true,false,true,true,true,true,false,true,true,true,true,true]⟩ := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using
      (sweepR table 0 [true] [true,true,true,false,true,true,true,true,false,true,true,true] [true,false,true,true,true] [true,true,true,true,false] 13
        (by intro L R; rfl) n ([false,false,false,true,true,true,true,false,true,true,false,false,true,true,true,true,false,true,true,false] ++ rep [false,true,true,true,true,false,true,true,false] m) ([true,true]))
  have h8 : run0 table (60) ⟨0,[true] ++ rep [true,true,true,true,false] n ++ [false,false,false,true,true,true,true,false,true,true,false,false,true,true,true,true,false,true,true,false] ++ rep [false,true,true,true,true,false,true,true,false] m,[true,true,true,false,true,true,true,true,false,true,true,true,true,true]⟩ =
      some (family (n+1) (m+1)) := by
    simp only [family,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] <;> rfl
  have h := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5) h6) h7) h8)
  rwa [show 5+11*n+45+13*n+54+11*n+70+13*n+60=234+48*n by omega] at h

theorem table_eq : table = fromCodes #[8,22,11,4,17,13,11,8,2,14,25,18] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt; omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl

theorem never (m : Machine) (hm : compatible (fromCodes #[8,22,11,4,17,13,11,8,2,14,25,18]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table (fun n => family n n) 231 (fun n => 234+48*n) seed
    (by intro n; omega) (fun n => growth n n) m hm

#print axioms growth
#print axioms never
end Row17

end BB6.Agent48E2B4Growth
