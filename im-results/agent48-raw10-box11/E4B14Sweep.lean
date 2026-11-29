import SweepPumping
import Box11BranchCore

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent48E4B14Sweep
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent49Box6
open BB6.Agent48Box11Branch

/-- Conjugate repeated blocks, without relying on finite sample equality. -/
theorem commute_rep (p d q : List Bool) (h : p ++ d = d ++ q) (n : Nat) :
    rep p n ++ d = d ++ rep q n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    simp only [rep, List.append_assoc, ih, ← List.append_assoc p d (rep q n), h]

theorem cut_eq (pre d p q post : List Bool) (h : p ++ d = d ++ q) (n : Nat) :
    pre ++ rep p n ++ (d ++ post) = (pre ++ d) ++ rep q n ++ post := by
  calc
    _ = pre ++ (rep p n ++ d) ++ post := by simp only [List.append_assoc]
    _ = _ := by rw [commute_rep p d q h n]; simp only [List.append_assoc]


namespace Row0
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => none
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,true,0⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨false,true,5⟩)
  | 5,true => some (some ⟨true,false,2⟩)
  | _,_ => none
def family (n : Nat) : Z0 := ⟨4, [], ([false, true, false] ++ rep [true, false, true, true, false, true] n ++ [true])⟩
theorem seed : run0 table 5 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem grow (n : Nat) : run0 table (40*n+61) (family n) = some (family (n+1)) := by
  have h0 : run0 table (9) ⟨4, [], ([false, true, false] ++ rep [true, false, true, true, false, true] n ++ [true])⟩ = some ⟨0, [false, true], ([true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [true])⟩ := by rfl
  have h1 : run0 table (6*n) ⟨0, [false, true], ([true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [true])⟩ = some ⟨0, ([false] ++ rep [false, false, true, false, false, true] n ++ [true]), [true, true, false, true, true]⟩ := by 
    exact sweepR table 0 [false] [true, true, false, true] [true, false, true, true, false, true] [false, false, true, false, false, true] 6 (by intro L R; rfl) n [true] [true]
  have h2 : run0 table (8) ⟨0, ([false] ++ rep [false, false, true, false, false, true] n ++ [true]), [true, true, false, true, true]⟩ = some ⟨2, ([true, false, false, true, false, false, true] ++ rep [false, false, true, false, false, true] n ++ [true]), [true]⟩ := by rfl
  have h3 : run0 table (14*n) ⟨2, ([true, false, false, true, false, false, true] ++ rep [false, false, true, false, false, true] n ++ [true]), [true]⟩ = some ⟨2, [true, false, false, true, false, false, true, true], ([] ++ rep [true, true, false, true, true, false] n ++ [true])⟩ := by 
    exact sweepL table 2 [true, false, false, true, false, false, true] [] [false, false, true, false, false, true] [true, true, false, true, true, false] 14 (by intro L R; rfl) n [true] [true]
  have h4 : run0 table (15) ⟨2, [true, false, false, true, false, false, true, true], ([] ++ rep [true, true, false, true, true, false] n ++ [true])⟩ = some ⟨3, [true], ([false, true, true, false, true, true, false] ++ rep [true, true, false, true, true, false] n ++ [true])⟩ := by rfl
  have h5 : run0 table (6*n) ⟨3, [true], ([false, true, true, false, true, true, false] ++ rep [true, true, false, true, true, false] n ++ [true])⟩ = some ⟨3, ([true] ++ rep [false, true, false, false, true, false] n ++ []), [false, true, true, false, true, true, false, true]⟩ := by 
    exact sweepR table 3 [true] [false, true, true, false, true, true, false] [true, true, false, true, true, false] [false, true, false, false, true, false] 6 (by intro L R; rfl) n [] [true]
  have h6 : run0 table (9) ⟨3, ([true] ++ rep [false, true, false, false, true, false] n ++ []), [false, true, true, false, true, true, false, true]⟩ = some ⟨3, ([false, false, true, false, false, true, false, false, true, false] ++ rep [false, true, false, false, true, false] n ++ []), []⟩ := by rfl
  have h7 : run0 table (14*n) ⟨3, ([false, false, true, false, false, true, false, false, true, false] ++ rep [false, true, false, false, true, false] n ++ []), []⟩ = some ⟨3, [false, false, true, false, false, true, false, false, true, false], ([] ++ rep [false, true, true, false, true, true] n ++ [])⟩ := by 
    exact sweepL table 3 [false, false, true, false, false, true, false, false, true, false] [] [false, true, false, false, true, false] [false, true, true, false, true, true] 14 (by intro L R; rfl) n [] []
  have h8 : run0 table (20) ⟨3, [false, false, true, false, false, true, false, false, true, false], ([] ++ rep [false, true, true, false, true, true] n ++ [])⟩ = some ⟨4, [], ([false, true, false, true, false, true, true, false, true, true] ++ rep [false, true, true, false, true, true] n ++ [])⟩ := by rfl
  have hr : ([false, true, false, true, false, true, true, false, true, true] ++ rep [false, true, true, false, true, true] n ++ []) = ([false, true, false, true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [true]) := (cut_eq [false, true, false, true, false, true, true, false, true] [true] [true, false, true, true, false, true] [false, true, true, false, true, true] [] (by rfl) n).symm
  have H := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5) h6) h7) h8)
  rw [hr] at H
  have hc : (9)+(6*n)+(8)+(14*n)+(15)+(6*n)+(9)+(14*n)+(20) = 40*n+61 := by omega
  rw [hc] at H
  exact H
theorem table_eq : table = fromCodes #[8, 25, 11, 14, 17, 13, 11, 2, 4, 23, 22, 11] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl
theorem never (m : Machine) (hm : compatible (fromCodes #[8, 25, 11, 14, 17, 13, 11, 2, 4, 23, 22, 11]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 5 (fun n => 40*n+61) Row0.seed (by intro n; omega) grow m hm
#print axioms grow
#print axioms table_eq
#print axioms never
end Row0

namespace Row1
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => none
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,true,0⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨false,false,4⟩)
  | 5,true => some (some ⟨true,false,2⟩)
  | _,_ => none
def family (n : Nat) : Z0 := ⟨4, [], ([false, true, false] ++ rep [true, false, true, true, false, true] n ++ [true])⟩
theorem seed : run0 table 5 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem grow (n : Nat) : run0 table (36*n+55) (family n) = some (family (n+1)) := by
  have h0 : run0 table (9) ⟨4, [], ([false, true, false] ++ rep [true, false, true, true, false, true] n ++ [true])⟩ = some ⟨0, [false, true], ([true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [true])⟩ := by rfl
  have h1 : run0 table (6*n) ⟨0, [false, true], ([true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [true])⟩ = some ⟨0, ([false] ++ rep [false, false, true, false, false, true] n ++ [true]), [true, true, false, true, true]⟩ := by 
    exact sweepR table 0 [false] [true, true, false, true] [true, false, true, true, false, true] [false, false, true, false, false, true] 6 (by intro L R; rfl) n [true] [true]
  have h2 : run0 table (8) ⟨0, ([false] ++ rep [false, false, true, false, false, true] n ++ [true]), [true, true, false, true, true]⟩ = some ⟨2, ([true, false, false, true, false, false, true] ++ rep [false, false, true, false, false, true] n ++ [true]), [true]⟩ := by rfl
  have h3 : run0 table (12*n) ⟨2, ([true, false, false, true, false, false, true] ++ rep [false, false, true, false, false, true] n ++ [true]), [true]⟩ = some ⟨2, [true, false, false, true, false, false, true, true], ([] ++ rep [true, true, false, true, true, false] n ++ [true])⟩ := by 
    exact sweepL table 2 [true, false, false, true, false, false, true] [] [false, false, true, false, false, true] [true, true, false, true, true, false] 12 (by intro L R; rfl) n [true] [true]
  have h4 : run0 table (13) ⟨2, [true, false, false, true, false, false, true, true], ([] ++ rep [true, true, false, true, true, false] n ++ [true])⟩ = some ⟨3, [true], ([false, true, true, false, true, true, false] ++ rep [true, true, false, true, true, false] n ++ [true])⟩ := by rfl
  have h5 : run0 table (6*n) ⟨3, [true], ([false, true, true, false, true, true, false] ++ rep [true, true, false, true, true, false] n ++ [true])⟩ = some ⟨3, ([true] ++ rep [false, true, false, false, true, false] n ++ []), [false, true, true, false, true, true, false, true]⟩ := by 
    exact sweepR table 3 [true] [false, true, true, false, true, true, false] [true, true, false, true, true, false] [false, true, false, false, true, false] 6 (by intro L R; rfl) n [] [true]
  have h6 : run0 table (9) ⟨3, ([true] ++ rep [false, true, false, false, true, false] n ++ []), [false, true, true, false, true, true, false, true]⟩ = some ⟨3, ([false, false, true, false, false, true, false, false, true, false] ++ rep [false, true, false, false, true, false] n ++ []), []⟩ := by rfl
  have h7 : run0 table (12*n) ⟨3, ([false, false, true, false, false, true, false, false, true, false] ++ rep [false, true, false, false, true, false] n ++ []), []⟩ = some ⟨3, [false, false, true, false, false, true, false, false, true, false], ([] ++ rep [false, true, true, false, true, true] n ++ [])⟩ := by 
    exact sweepL table 3 [false, false, true, false, false, true, false, false, true, false] [] [false, true, false, false, true, false] [false, true, true, false, true, true] 12 (by intro L R; rfl) n [] []
  have h8 : run0 table (16) ⟨3, [false, false, true, false, false, true, false, false, true, false], ([] ++ rep [false, true, true, false, true, true] n ++ [])⟩ = some ⟨4, [], ([false, true, false, true, false, true, true, false, true, true] ++ rep [false, true, true, false, true, true] n ++ [])⟩ := by rfl
  have hr : ([false, true, false, true, false, true, true, false, true, true] ++ rep [false, true, true, false, true, true] n ++ []) = ([false, true, false, true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [true]) := (cut_eq [false, true, false, true, false, true, true, false, true] [true] [true, false, true, true, false, true] [false, true, true, false, true, true] [] (by rfl) n).symm
  have H := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5) h6) h7) h8)
  rw [hr] at H
  have hc : (9)+(6*n)+(8)+(12*n)+(13)+(6*n)+(9)+(12*n)+(16) = 36*n+55 := by omega
  rw [hc] at H
  exact H
theorem table_eq : table = fromCodes #[8, 25, 11, 14, 17, 13, 11, 2, 4, 23, 17, 11] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl
theorem never (m : Machine) (hm : compatible (fromCodes #[8, 25, 11, 14, 17, 13, 11, 2, 4, 23, 17, 11]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 5 (fun n => 36*n+55) Row1.seed (by intro n; omega) grow m hm
#print axioms grow
#print axioms table_eq
#print axioms never
end Row1

namespace Row2
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,false => none
  | 5,true => some (some ⟨true,false,2⟩)
  | _,_ => none
def family (n : Nat) : Z0 := ⟨4, [], ([false] ++ rep [true, false, true, true, false, true] n ++ [true, false, true, true, false, true, true, false, true])⟩
theorem seed : run0 table 26 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem grow (n : Nat) : run0 table (12*n+33) (family n) = some (family (n+1)) := by
  have h0 : run0 table (1) ⟨4, [], ([false] ++ rep [true, false, true, true, false, true] n ++ [true, false, true, true, false, true, true, false, true])⟩ = some ⟨0, [false, true], ([] ++ rep [true, false, true, true, false, true] n ++ [true, false, true, true, false, true, true, false, true])⟩ := by rfl
  have h1 : run0 table (0) ⟨0, [false, true], ([] ++ rep [true, false, true, true, false, true] n ++ [true, false, true, true, false, true, true, false, true])⟩ = some ⟨0, [false, true], ([true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [true, false, true])⟩ := by 
    have hr : ([] ++ rep [true, false, true, true, false, true] n ++ [true, false, true, true, false, true, true, false, true]) = ([true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [true, false, true]) := cut_eq [] [true, false, true, true, false, true] [true, false, true, true, false, true] [true, false, true, true, false, true] [true, false, true] (by rfl) n
    simp only [run0,hr]
  have h2 : run0 table (8) ⟨0, [false, true], ([true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [true, false, true])⟩ = some ⟨4, [true, true, true, true, true, true], ([false, true] ++ rep [true, false, true, true, false, true] n ++ [true, false, true])⟩ := by rfl
  have h3 : run0 table (6*n) ⟨4, [true, true, true, true, true, true], ([false, true] ++ rep [true, false, true, true, false, true] n ++ [true, false, true])⟩ = some ⟨4, ([true] ++ rep [true, true, true, true, true, true] n ++ [true, true, true, true, true]), [false, true, true, false, true]⟩ := by 
    exact sweepR table 4 [true] [false, true] [true, false, true, true, false, true] [true, true, true, true, true, true] 6 (by intro L R; rfl) n [true, true, true, true, true] [true, false, true]
  have h4 : run0 table (9) ⟨4, ([true] ++ rep [true, true, true, true, true, true] n ++ [true, true, true, true, true]), [false, true, true, false, true]⟩ = some ⟨2, ([true, true, true, true, true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true, true, true, true, true]), [true]⟩ := by rfl
  have h5 : run0 table (6*n) ⟨2, ([true, true, true, true, true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true, true, true, true, true]), [true]⟩ = some ⟨2, [true, true, true, true, true, true, true, true, true, true, true, true, true], ([] ++ rep [true, true, false, true, true, false] n ++ [true])⟩ := by 
    exact sweepL table 2 [true, true, true, true, true, true, true, true] [] [true, true, true, true, true, true] [true, true, false, true, true, false] 6 (by intro L R; rfl) n [true, true, true, true, true] [true]
  have h6 : run0 table (15) ⟨2, [true, true, true, true, true, true, true, true, true, true, true, true, true], ([] ++ rep [true, true, false, true, true, false] n ++ [true])⟩ = some ⟨4, [], ([false, true, false, true, true, false, true, true, false, true, true, false, true, true, false] ++ rep [true, true, false, true, true, false] n ++ [true])⟩ := by rfl
  have hr : ([false, true, false, true, true, false, true, true, false, true, true, false, true, true, false] ++ rep [true, true, false, true, true, false] n ++ [true]) = ([false, true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [true, false, true, true, false, true, true, false, true]) := (cut_eq [false, true, false, true, true, false, true] [true, false, true, true, false, true, true, false] [true, false, true, true, false, true] [true, true, false, true, true, false] [true] (by rfl) n).symm
  have H := (join0 (join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5) h6)
  rw [hr] at H
  have hc : (1)+(0)+(8)+(6*n)+(9)+(6*n)+(15) = 12*n+33 := by omega
  rw [hc] at H
  exact H
theorem table_eq : table = fromCodes #[8, 20, 11, 14, 17, 13, 11, 23, 4, 20, 25, 11] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl
theorem never (m : Machine) (hm : compatible (fromCodes #[8, 20, 11, 14, 17, 13, 11, 23, 4, 20, 25, 11]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 26 (fun n => 12*n+33) Row2.seed (by intro n; omega) grow m hm
#print axioms grow
#print axioms table_eq
#print axioms never
end Row2

namespace Row3
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,false => none
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none
def family (n : Nat) : Z0 := ⟨4, [], ([false, true] ++ rep [false, true, false, false, true, false] n ++ [false, true, false, false, true, false, false, true])⟩
theorem seed : run0 table 30 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem grow (n : Nat) : run0 table (20*n+45) (family n) = some (family (n+1)) := by
  have h0 : run0 table (2) ⟨4, [], ([false, true] ++ rep [false, true, false, false, true, false] n ++ [false, true, false, false, true, false, false, true])⟩ = some ⟨1, [true, true, true], ([] ++ rep [false, true, false, false, true, false] n ++ [false, true, false, false, true, false, false, true])⟩ := by rfl
  have h1 : run0 table (0) ⟨1, [true, true, true], ([] ++ rep [false, true, false, false, true, false] n ++ [false, true, false, false, true, false, false, true])⟩ = some ⟨1, [true, true, true], ([false, true, false, false, true, false] ++ rep [false, true, false, false, true, false] n ++ [false, true])⟩ := by 
    have hr : ([] ++ rep [false, true, false, false, true, false] n ++ [false, true, false, false, true, false, false, true]) = ([false, true, false, false, true, false] ++ rep [false, true, false, false, true, false] n ++ [false, true]) := cut_eq [] [false, true, false, false, true, false] [false, true, false, false, true, false] [false, true, false, false, true, false] [false, true] (by rfl) n
    simp only [run0,hr]
  have h2 : run0 table (7) ⟨1, [true, true, true], ([false, true, false, false, true, false] ++ rep [false, true, false, false, true, false] n ++ [false, true])⟩ = some ⟨4, [false, true, true, true, true, true], ([false, true, false] ++ rep [false, true, false, false, true, false] n ++ [false, true])⟩ := by rfl
  have h3 : run0 table (10*n) ⟨4, [false, true, true, true, true, true], ([false, true, false] ++ rep [false, true, false, false, true, false] n ++ [false, true])⟩ = some ⟨4, ([false] ++ rep [true, true, true, true, true, true] n ++ [true, true, true, true, true]), [false, true, false, false, true]⟩ := by 
    exact sweepR table 4 [false] [false, true, false] [false, true, false, false, true, false] [true, true, true, true, true, true] 10 (by intro L R; rfl) n [true, true, true, true, true] [false, true]
  have h4 : run0 table (13) ⟨4, ([false] ++ rep [true, true, true, true, true, true] n ++ [true, true, true, true, true]), [false, true, false, false, true]⟩ = some ⟨2, ([true, true, true, true, true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true, true, true, true, true]), [true]⟩ := by rfl
  have h5 : run0 table (10*n) ⟨2, ([true, true, true, true, true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true, true, true, true, true]), [true]⟩ = some ⟨2, [true, true, true, true, true, true, true, true, true, true, true, true, true], ([] ++ rep [true, false, false, true, false, false] n ++ [true])⟩ := by 
    exact sweepL table 2 [true, true, true, true, true, true, true, true] [] [true, true, true, true, true, true] [true, false, false, true, false, false] 10 (by intro L R; rfl) n [true, true, true, true, true] [true]
  have h6 : run0 table (23) ⟨2, [true, true, true, true, true, true, true, true, true, true, true, true, true], ([] ++ rep [true, false, false, true, false, false] n ++ [true])⟩ = some ⟨4, [], ([false, true, false, true, false, false, true, false, false, true, false, false, true, false, false] ++ rep [true, false, false, true, false, false] n ++ [true])⟩ := by rfl
  have hr : ([false, true, false, true, false, false, true, false, false, true, false, false, true, false, false] ++ rep [true, false, false, true, false, false] n ++ [true]) = ([false, true, false, true, false, false, true, false] ++ rep [false, true, false, false, true, false] n ++ [false, true, false, false, true, false, false, true]) := (cut_eq [false, true, false, true, false, false, true, false] [false, true, false, false, true, false, false] [false, true, false, false, true, false] [true, false, false, true, false, false] [true] (by rfl) n).symm
  have H := (join0 (join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5) h6)
  rw [hr] at H
  have hc : (2)+(0)+(7)+(10*n)+(13)+(10*n)+(23) = 20*n+45 := by omega
  rw [hc] at H
  exact H
theorem table_eq : table = fromCodes #[8, 20, 11, 14, 17, 13, 11, 23, 4, 20, 25, 10] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl
theorem never (m : Machine) (hm : compatible (fromCodes #[8, 20, 11, 14, 17, 13, 11, 23, 4, 20, 25, 10]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 30 (fun n => 20*n+45) Row3.seed (by intro n; omega) grow m hm
#print axioms grow
#print axioms table_eq
#print axioms never
end Row3

namespace Row4
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,false => none
  | 5,true => some (some ⟨false,false,2⟩)
  | _,_ => none
def family (n : Nat) : Z0 := ⟨4, [], ([false] ++ rep [true, false, false, true, false, false] n ++ [true, false, true])⟩
theorem seed : run0 table 5 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem grow (n : Nat) : run0 table (16*n+21) (family n) = some (family (n+1)) := by
  have h0 : run0 table (1) ⟨4, [], ([false] ++ rep [true, false, false, true, false, false] n ++ [true, false, true])⟩ = some ⟨0, [false, true], ([] ++ rep [true, false, false, true, false, false] n ++ [true, false, true])⟩ := by rfl
  have h1 : run0 table (10*n) ⟨0, [false, true], ([] ++ rep [true, false, false, true, false, false] n ++ [true, false, true])⟩ = some ⟨0, ([false] ++ rep [true, true, true, true, true, true] n ++ [true]), [true, false, true]⟩ := by 
    exact sweepR table 0 [false] [] [true, false, false, true, false, false] [true, true, true, true, true, true] 10 (by intro L R; rfl) n [true] [true, false, true]
  have h2 : run0 table (11) ⟨0, ([false] ++ rep [true, true, true, true, true, true] n ++ [true]), [true, false, true]⟩ = some ⟨2, ([true, true, true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true]), [true]⟩ := by rfl
  have h3 : run0 table (6*n) ⟨2, ([true, true, true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true]), [true]⟩ = some ⟨2, [true, true, true, true, true, true, true], ([] ++ rep [false, true, false, false, true, false] n ++ [true])⟩ := by 
    exact sweepL table 2 [true, true, true, true, true, true] [] [true, true, true, true, true, true] [false, true, false, false, true, false] 6 (by intro L R; rfl) n [true] [true]
  have h4 : run0 table (9) ⟨2, [true, true, true, true, true, true, true], ([] ++ rep [false, true, false, false, true, false] n ++ [true])⟩ = some ⟨4, [], ([false, true, false, false, true, false, false, true, false] ++ rep [false, true, false, false, true, false] n ++ [true])⟩ := by rfl
  have hr : ([false, true, false, false, true, false, false, true, false] ++ rep [false, true, false, false, true, false] n ++ [true]) = ([false, true, false, false, true, false, false] ++ rep [true, false, false, true, false, false] n ++ [true, false, true]) := (cut_eq [false, true, false, false, true, false, false] [true, false] [true, false, false, true, false, false] [false, true, false, false, true, false] [true] (by rfl) n).symm
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  rw [hr] at H
  have hc : (1)+(10*n)+(11)+(6*n)+(9) = 16*n+21 := by omega
  rw [hc] at H
  exact H
theorem table_eq : table = fromCodes #[8, 20, 11, 14, 17, 13, 11, 23, 4, 20, 25, 9] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl
theorem never (m : Machine) (hm : compatible (fromCodes #[8, 20, 11, 14, 17, 13, 11, 23, 4, 20, 25, 9]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 5 (fun n => 16*n+21) Row4.seed (by intro n; omega) grow m hm
#print axioms grow
#print axioms table_eq
#print axioms never
end Row4

namespace Row5
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,false,5⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,false => none
  | 5,true => some (some ⟨true,false,2⟩)
  | _,_ => none
def family (n : Nat) : Z0 := ⟨4, [], ([false, true] ++ rep [false, true, false, false, true, false] n ++ [false, true, false, false, true, false, false, true])⟩
theorem seed : run0 table 26 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem grow (n : Nat) : run0 table (16*n+37) (family n) = some (family (n+1)) := by
  have h0 : run0 table (2) ⟨4, [], ([false, true] ++ rep [false, true, false, false, true, false] n ++ [false, true, false, false, true, false, false, true])⟩ = some ⟨1, [true, true, true], ([] ++ rep [false, true, false, false, true, false] n ++ [false, true, false, false, true, false, false, true])⟩ := by rfl
  have h1 : run0 table (0) ⟨1, [true, true, true], ([] ++ rep [false, true, false, false, true, false] n ++ [false, true, false, false, true, false, false, true])⟩ = some ⟨1, [true, true, true], ([false, true, false, false, true, false] ++ rep [false, true, false, false, true, false] n ++ [false, true])⟩ := by 
    have hr : ([] ++ rep [false, true, false, false, true, false] n ++ [false, true, false, false, true, false, false, true]) = ([false, true, false, false, true, false] ++ rep [false, true, false, false, true, false] n ++ [false, true]) := cut_eq [] [false, true, false, false, true, false] [false, true, false, false, true, false] [false, true, false, false, true, false] [false, true] (by rfl) n
    simp only [run0,hr]
  have h2 : run0 table (7) ⟨1, [true, true, true], ([false, true, false, false, true, false] ++ rep [false, true, false, false, true, false] n ++ [false, true])⟩ = some ⟨4, [false, true, true, true, true, true], ([false, true, false] ++ rep [false, true, false, false, true, false] n ++ [false, true])⟩ := by rfl
  have h3 : run0 table (10*n) ⟨4, [false, true, true, true, true, true], ([false, true, false] ++ rep [false, true, false, false, true, false] n ++ [false, true])⟩ = some ⟨4, ([false] ++ rep [true, true, true, true, true, true] n ++ [true, true, true, true, true]), [false, true, false, false, true]⟩ := by 
    exact sweepR table 4 [false] [false, true, false] [false, true, false, false, true, false] [true, true, true, true, true, true] 10 (by intro L R; rfl) n [true, true, true, true, true] [false, true]
  have h4 : run0 table (13) ⟨4, ([false] ++ rep [true, true, true, true, true, true] n ++ [true, true, true, true, true]), [false, true, false, false, true]⟩ = some ⟨2, ([true, true, true, true, true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true, true, true, true, true]), [true]⟩ := by rfl
  have h5 : run0 table (6*n) ⟨2, ([true, true, true, true, true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true, true, true, true, true]), [true]⟩ = some ⟨2, [true, true, true, true, true, true, true, true, true, true, true, true, true], ([] ++ rep [true, false, false, true, false, false] n ++ [true])⟩ := by 
    exact sweepL table 2 [true, true, true, true, true, true, true, true] [] [true, true, true, true, true, true] [true, false, false, true, false, false] 6 (by intro L R; rfl) n [true, true, true, true, true] [true]
  have h6 : run0 table (15) ⟨2, [true, true, true, true, true, true, true, true, true, true, true, true, true], ([] ++ rep [true, false, false, true, false, false] n ++ [true])⟩ = some ⟨4, [], ([false, true, false, true, false, false, true, false, false, true, false, false, true, false, false] ++ rep [true, false, false, true, false, false] n ++ [true])⟩ := by rfl
  have hr : ([false, true, false, true, false, false, true, false, false, true, false, false, true, false, false] ++ rep [true, false, false, true, false, false] n ++ [true]) = ([false, true, false, true, false, false, true, false] ++ rep [false, true, false, false, true, false] n ++ [false, true, false, false, true, false, false, true]) := (cut_eq [false, true, false, true, false, false, true, false] [false, true, false, false, true, false, false] [false, true, false, false, true, false] [true, false, false, true, false, false] [true] (by rfl) n).symm
  have H := (join0 (join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5) h6)
  rw [hr] at H
  have hc : (2)+(0)+(7)+(10*n)+(13)+(6*n)+(15) = 16*n+37 := by omega
  rw [hc] at H
  exact H
theorem table_eq : table = fromCodes #[8, 20, 11, 14, 17, 13, 11, 21, 4, 20, 25, 11] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl
theorem never (m : Machine) (hm : compatible (fromCodes #[8, 20, 11, 14, 17, 13, 11, 21, 4, 20, 25, 11]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 26 (fun n => 16*n+37) Row5.seed (by intro n; omega) grow m hm
#print axioms grow
#print axioms table_eq
#print axioms never
end Row5

namespace Row6
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,false,5⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,false => none
  | 5,true => some (some ⟨false,true,0⟩)
  | _,_ => none
def family (n : Nat) : Z0 := ⟨4, [], ([false, true, false] ++ rep [true, false, true, true, false, true] n ++ [true])⟩
theorem seed : run0 table 5 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem grow (n : Nat) : run0 table (20*n+29) (family n) = some (family (n+1)) := by
  have h0 : run0 table (5) ⟨4, [], ([false, true, false] ++ rep [true, false, true, true, false, true] n ++ [true])⟩ = some ⟨4, [true, true], ([false, true] ++ rep [true, false, true, true, false, true] n ++ [true])⟩ := by rfl
  have h1 : run0 table (6*n) ⟨4, [true, true], ([false, true] ++ rep [true, false, true, true, false, true] n ++ [true])⟩ = some ⟨4, ([true] ++ rep [true, true, true, true, true, true] n ++ [true]), [false, true, true]⟩ := by 
    exact sweepR table 4 [true] [false, true] [true, false, true, true, false, true] [true, true, true, true, true, true] 6 (by intro L R; rfl) n [true] [true]
  have h2 : run0 table (7) ⟨4, ([true] ++ rep [true, true, true, true, true, true] n ++ [true]), [false, true, true]⟩ = some ⟨2, ([true, true, true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true]), [true]⟩ := by rfl
  have h3 : run0 table (14*n) ⟨2, ([true, true, true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true]), [true]⟩ = some ⟨2, [true, true, true, true, true, true, true], ([] ++ rep [true, false, true, true, false, true] n ++ [true])⟩ := by 
    exact sweepL table 2 [true, true, true, true, true, true] [] [true, true, true, true, true, true] [true, false, true, true, false, true] 14 (by intro L R; rfl) n [true] [true]
  have h4 : run0 table (17) ⟨2, [true, true, true, true, true, true, true], ([] ++ rep [true, false, true, true, false, true] n ++ [true])⟩ = some ⟨4, [], ([false, true, false, true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [true])⟩ := by rfl
  have hr : ([false, true, false, true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [true]) = ([false, true, false, true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [true]) := rfl
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  rw [hr] at H
  have hc : (5)+(6*n)+(7)+(14*n)+(17) = 20*n+29 := by omega
  rw [hc] at H
  exact H
theorem table_eq : table = fromCodes #[8, 20, 11, 14, 17, 13, 11, 21, 4, 20, 25, 2] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl
theorem never (m : Machine) (hm : compatible (fromCodes #[8, 20, 11, 14, 17, 13, 11, 21, 4, 20, 25, 2]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 5 (fun n => 20*n+29) Row6.seed (by intro n; omega) grow m hm
#print axioms grow
#print axioms table_eq
#print axioms never
end Row6

namespace Row7
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,false => none
  | 5,true => some (some ⟨true,false,2⟩)
  | _,_ => none
def family (n : Nat) : Z0 := ⟨4, [], ([false, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [])⟩
theorem seed : run0 table 5 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem grow (n : Nat) : run0 table (16*n+23) (family n) = some (family (n+1)) := by
  have h0 : run0 table (9) ⟨4, [], ([false, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [])⟩ = some ⟨4, [true, true, true, true], ([true] ++ rep [true, false, true, true, false, true] n ++ [])⟩ := by rfl
  have h1 : run0 table (10*n) ⟨4, [true, true, true, true], ([true] ++ rep [true, false, true, true, false, true] n ++ [])⟩ = some ⟨4, ([true] ++ rep [true, true, true, true, true, true] n ++ [true, true, true]), [true]⟩ := by 
    exact sweepR table 4 [true] [true] [true, false, true, true, false, true] [true, true, true, true, true, true] 10 (by intro L R; rfl) n [true, true, true] []
  have h2 : run0 table (5) ⟨4, ([true] ++ rep [true, true, true, true, true, true] n ++ [true, true, true]), [true]⟩ = some ⟨2, ([true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true, true, true]), [true]⟩ := by rfl
  have h3 : run0 table (6*n) ⟨2, ([true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true, true, true]), [true]⟩ = some ⟨2, [true, true, true, true, true, true, true], ([] ++ rep [true, true, false, true, true, false] n ++ [true])⟩ := by 
    exact sweepL table 2 [true, true, true, true] [] [true, true, true, true, true, true] [true, true, false, true, true, false] 6 (by intro L R; rfl) n [true, true, true] [true]
  have h4 : run0 table (9) ⟨2, [true, true, true, true, true, true, true], ([] ++ rep [true, true, false, true, true, false] n ++ [true])⟩ = some ⟨4, [], ([false, true, false, true, true, false, true, true, false] ++ rep [true, true, false, true, true, false] n ++ [true])⟩ := by rfl
  have hr : ([false, true, false, true, true, false, true, true, false] ++ rep [true, true, false, true, true, false] n ++ [true]) = ([false, true, false, true, true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ []) := cut_eq [false, true, false, true, true, false, true, true, false] [true] [true, true, false, true, true, false] [true, false, true, true, false, true] [] (by rfl) n
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  rw [hr] at H
  have hc : (9)+(10*n)+(5)+(6*n)+(9) = 16*n+23 := by omega
  rw [hc] at H
  exact H
theorem table_eq : table = fromCodes #[8, 19, 11, 14, 17, 13, 11, 23, 4, 20, 25, 11] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl
theorem never (m : Machine) (hm : compatible (fromCodes #[8, 19, 11, 14, 17, 13, 11, 23, 4, 20, 25, 11]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 5 (fun n => 16*n+23) Row7.seed (by intro n; omega) grow m hm
#print axioms grow
#print axioms table_eq
#print axioms never
end Row7

namespace Row8
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,false => none
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none
def family (n : Nat) : Z0 := ⟨4, [], ([false, true, false, true] ++ rep [false, false, true, false, false, true] n ++ [])⟩
theorem seed : run0 table 5 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem grow (n : Nat) : run0 table (24*n+27) (family n) = some (family (n+1)) := by
  have h0 : run0 table (9) ⟨4, [], ([false, true, false, true] ++ rep [false, false, true, false, false, true] n ++ [])⟩ = some ⟨4, [true, true, true, true], ([true] ++ rep [false, false, true, false, false, true] n ++ [])⟩ := by rfl
  have h1 : run0 table (14*n) ⟨4, [true, true, true, true], ([true] ++ rep [false, false, true, false, false, true] n ++ [])⟩ = some ⟨4, ([true] ++ rep [true, true, true, true, true, true] n ++ [true, true, true]), [true]⟩ := by 
    exact sweepR table 4 [true] [true] [false, false, true, false, false, true] [true, true, true, true, true, true] 14 (by intro L R; rfl) n [true, true, true] []
  have h2 : run0 table (5) ⟨4, ([true] ++ rep [true, true, true, true, true, true] n ++ [true, true, true]), [true]⟩ = some ⟨2, ([true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true, true, true]), [true]⟩ := by rfl
  have h3 : run0 table (10*n) ⟨2, ([true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true, true, true]), [true]⟩ = some ⟨2, [true, true, true, true, true, true, true], ([] ++ rep [true, false, false, true, false, false] n ++ [true])⟩ := by 
    exact sweepL table 2 [true, true, true, true] [] [true, true, true, true, true, true] [true, false, false, true, false, false] 10 (by intro L R; rfl) n [true, true, true] [true]
  have h4 : run0 table (13) ⟨2, [true, true, true, true, true, true, true], ([] ++ rep [true, false, false, true, false, false] n ++ [true])⟩ = some ⟨4, [], ([false, true, false, true, false, false, true, false, false] ++ rep [true, false, false, true, false, false] n ++ [true])⟩ := by rfl
  have hr : ([false, true, false, true, false, false, true, false, false] ++ rep [true, false, false, true, false, false] n ++ [true]) = ([false, true, false, true, false, false, true, false, false, true] ++ rep [false, false, true, false, false, true] n ++ []) := cut_eq [false, true, false, true, false, false, true, false, false] [true] [true, false, false, true, false, false] [false, false, true, false, false, true] [] (by rfl) n
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  rw [hr] at H
  have hc : (9)+(14*n)+(5)+(10*n)+(13) = 24*n+27 := by omega
  rw [hc] at H
  exact H
theorem table_eq : table = fromCodes #[8, 19, 11, 14, 17, 13, 11, 23, 4, 20, 25, 10] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl
theorem never (m : Machine) (hm : compatible (fromCodes #[8, 19, 11, 14, 17, 13, 11, 23, 4, 20, 25, 10]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 5 (fun n => 24*n+27) Row8.seed (by intro n; omega) grow m hm
#print axioms grow
#print axioms table_eq
#print axioms never
end Row8

namespace Row9
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,false => none
  | 5,true => some (some ⟨false,false,2⟩)
  | _,_ => none
def family (n : Nat) : Z0 := ⟨4, [], ([false] ++ rep [true, false, false, true, false, false] n ++ [true, false, true])⟩
theorem seed : run0 table 5 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem grow (n : Nat) : run0 table (20*n+23) (family n) = some (family (n+1)) := by
  have h0 : run0 table (1) ⟨4, [], ([false] ++ rep [true, false, false, true, false, false] n ++ [true, false, true])⟩ = some ⟨0, [false, true], ([] ++ rep [true, false, false, true, false, false] n ++ [true, false, true])⟩ := by rfl
  have h1 : run0 table (14*n) ⟨0, [false, true], ([] ++ rep [true, false, false, true, false, false] n ++ [true, false, true])⟩ = some ⟨0, ([false] ++ rep [true, true, true, true, true, true] n ++ [true]), [true, false, true]⟩ := by 
    exact sweepR table 0 [false] [] [true, false, false, true, false, false] [true, true, true, true, true, true] 14 (by intro L R; rfl) n [true] [true, false, true]
  have h2 : run0 table (13) ⟨0, ([false] ++ rep [true, true, true, true, true, true] n ++ [true]), [true, false, true]⟩ = some ⟨2, ([true, true, true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true]), [true]⟩ := by rfl
  have h3 : run0 table (6*n) ⟨2, ([true, true, true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true]), [true]⟩ = some ⟨2, [true, true, true, true, true, true, true], ([] ++ rep [false, true, false, false, true, false] n ++ [true])⟩ := by 
    exact sweepL table 2 [true, true, true, true, true, true] [] [true, true, true, true, true, true] [false, true, false, false, true, false] 6 (by intro L R; rfl) n [true] [true]
  have h4 : run0 table (9) ⟨2, [true, true, true, true, true, true, true], ([] ++ rep [false, true, false, false, true, false] n ++ [true])⟩ = some ⟨4, [], ([false, true, false, false, true, false, false, true, false] ++ rep [false, true, false, false, true, false] n ++ [true])⟩ := by rfl
  have hr : ([false, true, false, false, true, false, false, true, false] ++ rep [false, true, false, false, true, false] n ++ [true]) = ([false, true, false, false, true, false, false] ++ rep [true, false, false, true, false, false] n ++ [true, false, true]) := (cut_eq [false, true, false, false, true, false, false] [true, false] [true, false, false, true, false, false] [false, true, false, false, true, false] [true] (by rfl) n).symm
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  rw [hr] at H
  have hc : (1)+(14*n)+(13)+(6*n)+(9) = 20*n+23 := by omega
  rw [hc] at H
  exact H
theorem table_eq : table = fromCodes #[8, 19, 11, 14, 17, 13, 11, 23, 4, 20, 25, 9] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl
theorem never (m : Machine) (hm : compatible (fromCodes #[8, 19, 11, 14, 17, 13, 11, 23, 4, 20, 25, 9]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 5 (fun n => 20*n+23) Row9.seed (by intro n; omega) grow m hm
#print axioms grow
#print axioms table_eq
#print axioms never
end Row9

namespace Row10
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,false,5⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,false => none
  | 5,true => some (some ⟨true,false,2⟩)
  | _,_ => none
def family (n : Nat) : Z0 := ⟨4, [], ([false, true, false, true] ++ rep [false, false, true, false, false, true] n ++ [])⟩
theorem seed : run0 table 5 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem grow (n : Nat) : run0 table (20*n+23) (family n) = some (family (n+1)) := by
  have h0 : run0 table (9) ⟨4, [], ([false, true, false, true] ++ rep [false, false, true, false, false, true] n ++ [])⟩ = some ⟨4, [true, true, true, true], ([true] ++ rep [false, false, true, false, false, true] n ++ [])⟩ := by rfl
  have h1 : run0 table (14*n) ⟨4, [true, true, true, true], ([true] ++ rep [false, false, true, false, false, true] n ++ [])⟩ = some ⟨4, ([true] ++ rep [true, true, true, true, true, true] n ++ [true, true, true]), [true]⟩ := by 
    exact sweepR table 4 [true] [true] [false, false, true, false, false, true] [true, true, true, true, true, true] 14 (by intro L R; rfl) n [true, true, true] []
  have h2 : run0 table (5) ⟨4, ([true] ++ rep [true, true, true, true, true, true] n ++ [true, true, true]), [true]⟩ = some ⟨2, ([true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true, true, true]), [true]⟩ := by rfl
  have h3 : run0 table (6*n) ⟨2, ([true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true, true, true]), [true]⟩ = some ⟨2, [true, true, true, true, true, true, true], ([] ++ rep [true, false, false, true, false, false] n ++ [true])⟩ := by 
    exact sweepL table 2 [true, true, true, true] [] [true, true, true, true, true, true] [true, false, false, true, false, false] 6 (by intro L R; rfl) n [true, true, true] [true]
  have h4 : run0 table (9) ⟨2, [true, true, true, true, true, true, true], ([] ++ rep [true, false, false, true, false, false] n ++ [true])⟩ = some ⟨4, [], ([false, true, false, true, false, false, true, false, false] ++ rep [true, false, false, true, false, false] n ++ [true])⟩ := by rfl
  have hr : ([false, true, false, true, false, false, true, false, false] ++ rep [true, false, false, true, false, false] n ++ [true]) = ([false, true, false, true, false, false, true, false, false, true] ++ rep [false, false, true, false, false, true] n ++ []) := cut_eq [false, true, false, true, false, false, true, false, false] [true] [true, false, false, true, false, false] [false, false, true, false, false, true] [] (by rfl) n
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  rw [hr] at H
  have hc : (9)+(14*n)+(5)+(6*n)+(9) = 20*n+23 := by omega
  rw [hc] at H
  exact H
theorem table_eq : table = fromCodes #[8, 19, 11, 14, 17, 13, 11, 21, 4, 20, 25, 11] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl
theorem never (m : Machine) (hm : compatible (fromCodes #[8, 19, 11, 14, 17, 13, 11, 21, 4, 20, 25, 11]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 5 (fun n => 20*n+23) Row10.seed (by intro n; omega) grow m hm
#print axioms grow
#print axioms table_eq
#print axioms never
end Row10

namespace Row11
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,false,5⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,false => none
  | 5,true => some (some ⟨false,true,0⟩)
  | _,_ => none
def family (n : Nat) : Z0 := ⟨4, [], ([false, true, false] ++ rep [true, false, true, true, false, true] n ++ [true])⟩
theorem seed : run0 table 5 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem grow (n : Nat) : run0 table (24*n+31) (family n) = some (family (n+1)) := by
  have h0 : run0 table (5) ⟨4, [], ([false, true, false] ++ rep [true, false, true, true, false, true] n ++ [true])⟩ = some ⟨4, [true, true], ([false, true] ++ rep [true, false, true, true, false, true] n ++ [true])⟩ := by rfl
  have h1 : run0 table (10*n) ⟨4, [true, true], ([false, true] ++ rep [true, false, true, true, false, true] n ++ [true])⟩ = some ⟨4, ([true] ++ rep [true, true, true, true, true, true] n ++ [true]), [false, true, true]⟩ := by 
    exact sweepR table 4 [true] [false, true] [true, false, true, true, false, true] [true, true, true, true, true, true] 10 (by intro L R; rfl) n [true] [true]
  have h2 : run0 table (9) ⟨4, ([true] ++ rep [true, true, true, true, true, true] n ++ [true]), [false, true, true]⟩ = some ⟨2, ([true, true, true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true]), [true]⟩ := by rfl
  have h3 : run0 table (14*n) ⟨2, ([true, true, true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true]), [true]⟩ = some ⟨2, [true, true, true, true, true, true, true], ([] ++ rep [true, false, true, true, false, true] n ++ [true])⟩ := by 
    exact sweepL table 2 [true, true, true, true, true, true] [] [true, true, true, true, true, true] [true, false, true, true, false, true] 14 (by intro L R; rfl) n [true] [true]
  have h4 : run0 table (17) ⟨2, [true, true, true, true, true, true, true], ([] ++ rep [true, false, true, true, false, true] n ++ [true])⟩ = some ⟨4, [], ([false, true, false, true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [true])⟩ := by rfl
  have hr : ([false, true, false, true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [true]) = ([false, true, false, true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [true]) := rfl
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  rw [hr] at H
  have hc : (5)+(10*n)+(9)+(14*n)+(17) = 24*n+31 := by omega
  rw [hc] at H
  exact H
theorem table_eq : table = fromCodes #[8, 19, 11, 14, 17, 13, 11, 21, 4, 20, 25, 2] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl
theorem never (m : Machine) (hm : compatible (fromCodes #[8, 19, 11, 14, 17, 13, 11, 21, 4, 20, 25, 2]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 5 (fun n => 24*n+31) Row11.seed (by intro n; omega) grow m hm
#print axioms grow
#print axioms table_eq
#print axioms never
end Row11

namespace Row12
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,true,4⟩)
  | 5,false => some (some ⟨true,false,2⟩)
  | 5,true => none
  | _,_ => none
def family (n : Nat) : Z0 := ⟨4, [], ([false, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [])⟩
theorem seed : run0 table 5 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem grow (n : Nat) : run0 table (28*n+29) (family n) = some (family (n+1)) := by
  have h0 : run0 table (9) ⟨4, [], ([false, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [])⟩ = some ⟨4, [true, false, false, true], ([true] ++ rep [true, false, true, true, false, true] n ++ [])⟩ := by rfl
  have h1 : run0 table (10*n) ⟨4, [true, false, false, true], ([true] ++ rep [true, false, true, true, false, true] n ++ [])⟩ = some ⟨4, ([true] ++ rep [false, false, false, false, false, false] n ++ [false, false, true]), [true]⟩ := by 
    exact sweepR table 4 [true] [true] [true, false, true, true, false, true] [false, false, false, false, false, false] 10 (by intro L R; rfl) n [false, false, true] []
  have h2 : run0 table (5) ⟨4, ([true] ++ rep [false, false, false, false, false, false] n ++ [false, false, true]), [true]⟩ = some ⟨2, ([true, true, false, false] ++ rep [false, false, false, false, false, false] n ++ [false, false, true]), [true]⟩ := by rfl
  have h3 : run0 table (18*n) ⟨2, ([true, true, false, false] ++ rep [false, false, false, false, false, false] n ++ [false, false, true]), [true]⟩ = some ⟨2, [true, true, false, false, false, false, true], ([] ++ rep [true, true, false, true, true, false] n ++ [true])⟩ := by 
    exact sweepL table 2 [true, true, false, false] [] [false, false, false, false, false, false] [true, true, false, true, true, false] 18 (by intro L R; rfl) n [false, false, true] [true]
  have h4 : run0 table (15) ⟨2, [true, true, false, false, false, false, true], ([] ++ rep [true, true, false, true, true, false] n ++ [true])⟩ = some ⟨4, [], ([false, true, false, true, true, false, true, true, false] ++ rep [true, true, false, true, true, false] n ++ [true])⟩ := by rfl
  have hr : ([false, true, false, true, true, false, true, true, false] ++ rep [true, true, false, true, true, false] n ++ [true]) = ([false, true, false, true, true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ []) := cut_eq [false, true, false, true, true, false, true, true, false] [true] [true, true, false, true, true, false] [true, false, true, true, false, true] [] (by rfl) n
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  rw [hr] at H
  have hc : (9)+(10*n)+(5)+(18*n)+(15) = 28*n+29 := by omega
  rw [hc] at H
  exact H
theorem table_eq : table = fromCodes #[8, 19, 11, 14, 17, 13, 11, 23, 4, 18, 11, 25] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl
theorem never (m : Machine) (hm : compatible (fromCodes #[8, 19, 11, 14, 17, 13, 11, 23, 4, 18, 11, 25]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 5 (fun n => 28*n+29) Row12.seed (by intro n; omega) grow m hm
#print axioms grow
#print axioms table_eq
#print axioms never
end Row12

namespace Row13
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,true,4⟩)
  | 5,false => some (some ⟨false,false,2⟩)
  | 5,true => none
  | _,_ => none
def family (n : Nat) : Z0 := ⟨4, [], ([false, true, false, false] ++ rep [true, false, true, true, false, true] n ++ [true, false, true, true, false, true])⟩
theorem seed : run0 table 32 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem grow (n : Nat) : run0 table (24*n+53) (family n) = some (family (n+1)) := by
  have h0 : run0 table (10) ⟨4, [], ([false, true, false, false] ++ rep [true, false, true, true, false, true] n ++ [true, false, true, true, false, true])⟩ = some ⟨4, [false, false, false, false, true], ([] ++ rep [true, false, true, true, false, true] n ++ [true, false, true, true, false, true])⟩ := by rfl
  have h1 : run0 table (0) ⟨4, [false, false, false, false, true], ([] ++ rep [true, false, true, true, false, true] n ++ [true, false, true, true, false, true])⟩ = some ⟨4, [false, false, false, false, true], ([true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [])⟩ := by 
    have hr : ([] ++ rep [true, false, true, true, false, true] n ++ [true, false, true, true, false, true]) = ([true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ []) := cut_eq [] [true, false, true, true, false, true] [true, false, true, true, false, true] [true, false, true, true, false, true] [] (by rfl) n
    simp only [run0,hr]
  have h2 : run0 table (2) ⟨4, [false, false, false, false, true], ([true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [])⟩ = some ⟨4, [true, false, false, false, true], ([true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [])⟩ := by rfl
  have h3 : run0 table (10*n) ⟨4, [true, false, false, false, true], ([true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [])⟩ = some ⟨4, ([true] ++ rep [false, false, false, false, false, false] n ++ [false, false, false, true]), [true, false, true, true, false, true]⟩ := by 
    exact sweepR table 4 [true] [true, false, true, true, false, true] [true, false, true, true, false, true] [false, false, false, false, false, false] 10 (by intro L R; rfl) n [false, false, false, true] []
  have h4 : run0 table (13) ⟨4, ([true] ++ rep [false, false, false, false, false, false] n ++ [false, false, false, true]), [true, false, true, true, false, true]⟩ = some ⟨1, ([false, true, true, false, false, false, false, false, false, false] ++ rep [false, false, false, false, false, false] n ++ [false, false, false, true]), []⟩ := by rfl
  have h5 : run0 table (14*n) ⟨1, ([false, true, true, false, false, false, false, false, false, false] ++ rep [false, false, false, false, false, false] n ++ [false, false, false, true]), []⟩ = some ⟨1, [false, true, true, false, false, false, false, false, false, false, false, false, false, true], ([] ++ rep [true, false, true, true, false, true] n ++ [])⟩ := by 
    exact sweepL table 1 [false, true, true, false, false, false, false, false, false, false] [] [false, false, false, false, false, false] [true, false, true, true, false, true] 14 (by intro L R; rfl) n [false, false, false, true] []
  have h6 : run0 table (28) ⟨1, [false, true, true, false, false, false, false, false, false, false, false, false, false, true], ([] ++ rep [true, false, true, true, false, true] n ++ [])⟩ = some ⟨4, [], ([false, true, false, false, true, false, true, true, false, true, true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [])⟩ := by rfl
  have hr : ([false, true, false, false, true, false, true, true, false, true, true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ []) = ([false, true, false, false, true, false, true, true, false, true] ++ rep [true, false, true, true, false, true] n ++ [true, false, true, true, false, true]) := (cut_eq [false, true, false, false, true, false, true, true, false, true] [true, false, true, true, false, true] [true, false, true, true, false, true] [true, false, true, true, false, true] [] (by rfl) n).symm
  have H := (join0 (join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5) h6)
  rw [hr] at H
  have hc : (10)+(0)+(2)+(10*n)+(13)+(14*n)+(28) = 24*n+53 := by omega
  rw [hc] at H
  exact H
theorem table_eq : table = fromCodes #[8, 19, 11, 14, 17, 13, 11, 23, 4, 18, 9, 25] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl
theorem never (m : Machine) (hm : compatible (fromCodes #[8, 19, 11, 14, 17, 13, 11, 23, 4, 18, 9, 25]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 32 (fun n => 24*n+53) Row13.seed (by intro n; omega) grow m hm
#print axioms grow
#print axioms table_eq
#print axioms never
end Row13

namespace Row16
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,5⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,true,0⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,false,3⟩)
  | 5,false => some (some ⟨true,true,3⟩)
  | 5,true => none
  | _,_ => none
def family (n : Nat) : Z0 := ⟨4, [], ([false] ++ rep [true, true, false] n ++ [true, false, true])⟩
theorem seed : run0 table 5 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem grow (n : Nat) : run0 table (12*n+19) (family n) = some (family (n+1)) := by
  have h0 : run0 table (1) ⟨4, [], ([false] ++ rep [true, true, false] n ++ [true, false, true])⟩ = some ⟨0, [false, true], ([] ++ rep [true, true, false] n ++ [true, false, true])⟩ := by rfl
  have h1 : run0 table (3*n) ⟨0, [false, true], ([] ++ rep [true, true, false] n ++ [true, false, true])⟩ = some ⟨0, ([false] ++ rep [false, false, true] n ++ [true]), [true, false, true]⟩ := by 
    exact sweepR table 0 [false] [] [true, true, false] [false, false, true] 3 (by intro L R; rfl) n [true] [true, false, true]
  have h2 : run0 table (2) ⟨0, ([false] ++ rep [false, false, true] n ++ [true]), [true, false, true]⟩ = some ⟨3, ([false, false, true] ++ rep [false, false, true] n ++ [true]), [true]⟩ := by rfl
  have h3 : run0 table (3*n) ⟨3, ([false, false, true] ++ rep [false, false, true] n ++ [true]), [true]⟩ = some ⟨3, [false, false, true, true], ([] ++ rep [true, false, true] n ++ [true])⟩ := by 
    exact sweepL table 3 [false, false, true] [] [false, false, true] [true, false, true] 3 (by intro L R; rfl) n [true] [true]
  have h4 : run0 table (3) ⟨3, [false, false, true, true], ([] ++ rep [true, false, true] n ++ [true])⟩ = some ⟨3, [true], ([true, false, true] ++ rep [true, false, true] n ++ [true])⟩ := by rfl
  have h5 : run0 table (3*n) ⟨3, [true], ([true, false, true] ++ rep [true, false, true] n ++ [true])⟩ = some ⟨3, ([true] ++ rep [true, false, false] n ++ []), [true, false, true, true]⟩ := by 
    exact sweepR table 3 [true] [true, false, true] [true, false, true] [true, false, false] 3 (by intro L R; rfl) n [] [true]
  have h6 : run0 table (8) ⟨3, ([true] ++ rep [true, false, false] n ++ []), [true, false, true, true]⟩ = some ⟨3, ([false, false, true, false, false] ++ rep [true, false, false] n ++ []), [false, true]⟩ := by rfl
  have h7 : run0 table (3*n) ⟨3, ([false, false, true, false, false] ++ rep [true, false, false] n ++ []), [false, true]⟩ = some ⟨3, [false, false, true, false, false], ([] ++ rep [true, false, true] n ++ [false, true])⟩ := by 
    exact sweepL table 3 [false, false, true, false, false] [] [true, false, false] [true, false, true] 3 (by intro L R; rfl) n [] [false, true]
  have h8 : run0 table (5) ⟨3, [false, false, true, false, false], ([] ++ rep [true, false, true] n ++ [false, true])⟩ = some ⟨4, [], ([false, true, true, false, true] ++ rep [true, false, true] n ++ [false, true])⟩ := by rfl
  have hr : ([false, true, true, false, true] ++ rep [true, false, true] n ++ [false, true]) = ([false, true, true, false] ++ rep [true, true, false] n ++ [true, false, true]) := (cut_eq [false, true, true, false] [true] [true, true, false] [true, false, true] [false, true] (by rfl) n).symm
  have H := (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5) h6) h7) h8)
  rw [hr] at H
  have hc : (1)+(3*n)+(2)+(3*n)+(3)+(3*n)+(8)+(3*n)+(5) = 12*n+19 := by omega
  rw [hc] at H
  exact H
theorem table_eq : table = fromCodes #[8, 22, 11, 14, 17, 13, 11, 2, 4, 15, 16, 25] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl
theorem never (m : Machine) (hm : compatible (fromCodes #[8, 22, 11, 14, 17, 13, 11, 2, 4, 15, 16, 25]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 5 (fun n => 12*n+19) Row16.seed (by intro n; omega) grow m hm
#print axioms grow
#print axioms table_eq
#print axioms never
end Row16

namespace Row18
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,true,5⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true => none
  | _,_ => none
def family (n : Nat) : Z0 := ⟨4, [], ([false] ++ rep [true, false, true, false, true, false] n ++ [true, false, true])⟩
theorem seed : run0 table 5 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem grow (n : Nat) : run0 table (20*n+23) (family n) = some (family (n+1)) := by
  have h0 : run0 table (1) ⟨4, [], ([false] ++ rep [true, false, true, false, true, false] n ++ [true, false, true])⟩ = some ⟨0, [false, true], ([] ++ rep [true, false, true, false, true, false] n ++ [true, false, true])⟩ := by rfl
  have h1 : run0 table (14*n) ⟨0, [false, true], ([] ++ rep [true, false, true, false, true, false] n ++ [true, false, true])⟩ = some ⟨0, ([false, true] ++ rep [false, true, false, true, false, true] n ++ []), [true, false, true]⟩ := by 
    exact sweepR table 0 [false, true] [] [true, false, true, false, true, false] [false, true, false, true, false, true] 14 (by intro L R; rfl) n [] [true, false, true]
  have h2 : run0 table (13) ⟨0, ([false, true] ++ rep [false, true, false, true, false, true] n ++ []), [true, false, true]⟩ = some ⟨2, ([true, false, true, false, true, false, true] ++ rep [false, true, false, true, false, true] n ++ []), [true]⟩ := by rfl
  have h3 : run0 table (6*n) ⟨2, ([true, false, true, false, true, false, true] ++ rep [false, true, false, true, false, true] n ++ []), [true]⟩ = some ⟨2, [true, false, true, false, true, false, true], ([] ++ rep [true, false, true, false, true, false] n ++ [true])⟩ := by 
    exact sweepL table 2 [true, false, true, false, true, false, true] [] [false, true, false, true, false, true] [true, false, true, false, true, false] 6 (by intro L R; rfl) n [] [true]
  have h4 : run0 table (9) ⟨2, [true, false, true, false, true, false, true], ([] ++ rep [true, false, true, false, true, false] n ++ [true])⟩ = some ⟨4, [], ([false, true, false, true, false, true, false, true, false] ++ rep [true, false, true, false, true, false] n ++ [true])⟩ := by rfl
  have hr : ([false, true, false, true, false, true, false, true, false] ++ rep [true, false, true, false, true, false] n ++ [true]) = ([false, true, false, true, false, true, false] ++ rep [true, false, true, false, true, false] n ++ [true, false, true]) := (cut_eq [false, true, false, true, false, true, false] [true, false] [true, false, true, false, true, false] [true, false, true, false, true, false] [true] (by rfl) n).symm
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  rw [hr] at H
  have hc : (1)+(14*n)+(13)+(6*n)+(9) = 20*n+23 := by omega
  rw [hc] at H
  exact H
theorem table_eq : table = fromCodes #[8, 10, 11, 14, 17, 13, 11, 24, 4, 13, 2, 25] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl
theorem never (m : Machine) (hm : compatible (fromCodes #[8, 10, 11, 14, 17, 13, 11, 24, 4, 13, 2, 25]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 5 (fun n => 20*n+23) Row18.seed (by intro n; omega) grow m hm
#print axioms grow
#print axioms table_eq
#print axioms never
end Row18

namespace Row19
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,0⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,true,5⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true => none
  | _,_ => none
def family (n : Nat) : Z0 := ⟨4, [], ([false] ++ rep [true, false, true, false, true, false] n ++ [true, false, true])⟩
theorem seed : run0 table 5 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem grow (n : Nat) : run0 table (18*n+23) (family n) = some (family (n+1)) := by
  have h0 : run0 table (1) ⟨4, [], ([false] ++ rep [true, false, true, false, true, false] n ++ [true, false, true])⟩ = some ⟨0, [false, true], ([] ++ rep [true, false, true, false, true, false] n ++ [true, false, true])⟩ := by rfl
  have h1 : run0 table (12*n) ⟨0, [false, true], ([] ++ rep [true, false, true, false, true, false] n ++ [true, false, true])⟩ = some ⟨0, ([false, true] ++ rep [false, true, false, true, false, true] n ++ []), [true, false, true]⟩ := by 
    exact sweepR table 0 [false, true] [] [true, false, true, false, true, false] [false, true, false, true, false, true] 12 (by intro L R; rfl) n [] [true, false, true]
  have h2 : run0 table (13) ⟨0, ([false, true] ++ rep [false, true, false, true, false, true] n ++ []), [true, false, true]⟩ = some ⟨2, ([true, false, true, false, true, false, true] ++ rep [false, true, false, true, false, true] n ++ []), [true]⟩ := by rfl
  have h3 : run0 table (6*n) ⟨2, ([true, false, true, false, true, false, true] ++ rep [false, true, false, true, false, true] n ++ []), [true]⟩ = some ⟨2, [true, false, true, false, true, false, true], ([] ++ rep [true, false, true, false, true, false] n ++ [true])⟩ := by 
    exact sweepL table 2 [true, false, true, false, true, false, true] [] [false, true, false, true, false, true] [true, false, true, false, true, false] 6 (by intro L R; rfl) n [] [true]
  have h4 : run0 table (9) ⟨2, [true, false, true, false, true, false, true], ([] ++ rep [true, false, true, false, true, false] n ++ [true])⟩ = some ⟨4, [], ([false, true, false, true, false, true, false, true, false] ++ rep [true, false, true, false, true, false] n ++ [true])⟩ := by rfl
  have hr : ([false, true, false, true, false, true, false, true, false] ++ rep [true, false, true, false, true, false] n ++ [true]) = ([false, true, false, true, false, true, false] ++ rep [true, false, true, false, true, false] n ++ [true, false, true]) := (cut_eq [false, true, false, true, false, true, false] [true, false] [true, false, true, false, true, false] [true, false, true, false, true, false] [true] (by rfl) n).symm
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  rw [hr] at H
  have hc : (1)+(12*n)+(13)+(6*n)+(9) = 18*n+23 := by omega
  rw [hc] at H
  exact H
theorem table_eq : table = fromCodes #[8, 4, 11, 14, 17, 13, 11, 24, 4, 13, 2, 25] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl
theorem never (m : Machine) (hm : compatible (fromCodes #[8, 4, 11, 14, 17, 13, 11, 24, 4, 13, 2, 25]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 5 (fun n => 18*n+23) Row19.seed (by intro n; omega) grow m hm
#print axioms grow
#print axioms table_eq
#print axioms never
end Row19

namespace Row20
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,true,2⟩)
  | 5,false => some (some ⟨true,true,2⟩)
  | 5,true => none
  | _,_ => none
def family (n : Nat) : Z0 := ⟨4, [], ([false, true] ++ rep [false, true, false, false, true, false] n ++ [false, true])⟩
theorem seed : run0 table 5 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem grow (n : Nat) : run0 table (34*n+33) (family n) = some (family (n+1)) := by
  have h0 : run0 table (1) ⟨4, [], ([false, true] ++ rep [false, true, false, false, true, false] n ++ [false, true])⟩ = some ⟨0, [false, true], ([true] ++ rep [false, true, false, false, true, false] n ++ [false, true])⟩ := by rfl
  have h1 : run0 table (24*n) ⟨0, [false, true], ([true] ++ rep [false, true, false, false, true, false] n ++ [false, true])⟩ = some ⟨0, ([false] ++ rep [true, true, true, true, true, true] n ++ [true]), [true, false, true]⟩ := by 
    exact sweepR table 0 [false] [true] [false, true, false, false, true, false] [true, true, true, true, true, true] 24 (by intro L R; rfl) n [true] [false, true]
  have h2 : run0 table (19) ⟨0, ([false] ++ rep [true, true, true, true, true, true] n ++ [true]), [true, false, true]⟩ = some ⟨2, ([true, true, true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true]), [true]⟩ := by rfl
  have h3 : run0 table (10*n) ⟨2, ([true, true, true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ [true]), [true]⟩ = some ⟨2, [true, true, true, true, true, true, true], ([] ++ rep [true, false, false, true, false, false] n ++ [true])⟩ := by 
    exact sweepL table 2 [true, true, true, true, true, true] [] [true, true, true, true, true, true] [true, false, false, true, false, false] 10 (by intro L R; rfl) n [true] [true]
  have h4 : run0 table (13) ⟨2, [true, true, true, true, true, true, true], ([] ++ rep [true, false, false, true, false, false] n ++ [true])⟩ = some ⟨4, [], ([false, true, false, true, false, false, true, false, false] ++ rep [true, false, false, true, false, false] n ++ [true])⟩ := by rfl
  have hr : ([false, true, false, true, false, false, true, false, false] ++ rep [true, false, false, true, false, false] n ++ [true]) = ([false, true, false, true, false, false, true, false] ++ rep [false, true, false, false, true, false] n ++ [false, true]) := (cut_eq [false, true, false, true, false, false, true, false] [false] [false, true, false, false, true, false] [true, false, false, true, false, false] [true] (by rfl) n).symm
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  rw [hr] at H
  have hc : (1)+(24*n)+(19)+(10*n)+(13) = 34*n+33 := by omega
  rw [hc] at H
  exact H
theorem table_eq : table = fromCodes #[8, 24, 11, 14, 17, 13, 11, 19, 4, 10, 12, 25] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl
theorem never (m : Machine) (hm : compatible (fromCodes #[8, 24, 11, 14, 17, 13, 11, 19, 4, 10, 12, 25]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 5 (fun n => 34*n+33) Row20.seed (by intro n; omega) grow m hm
#print axioms grow
#print axioms table_eq
#print axioms never
end Row20

namespace Row21
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,5⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,false,0⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,true,2⟩)
  | 5,false => none
  | 5,true => some (some ⟨false,false,3⟩)
  | _,_ => none
def family (n : Nat) : Z0 := ⟨4, [], ([false, true] ++ rep [false, false, false] n ++ [false, true])⟩
theorem seed : run0 table 5 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem grow (n : Nat) : run0 table (24*n+19) (family n) = some (family (n+1)) := by
  have h0 : run0 table (1) ⟨4, [], ([false, true] ++ rep [false, false, false] n ++ [false, true])⟩ = some ⟨0, [false, true], ([true] ++ rep [false, false, false] n ++ [false, true])⟩ := by rfl
  have h1 : run0 table (21*n) ⟨0, [false, true], ([true] ++ rep [false, false, false] n ++ [false, true])⟩ = some ⟨0, ([false] ++ rep [true, true, true] n ++ [true]), [true, false, true]⟩ := by 
    exact sweepR table 0 [false] [true] [false, false, false] [true, true, true] 21 (by intro L R; rfl) n [true] [false, true]
  have h2 : run0 table (13) ⟨0, ([false] ++ rep [true, true, true] n ++ [true]), [true, false, true]⟩ = some ⟨3, ([true, true] ++ rep [true, true, true] n ++ [true]), [false, true]⟩ := by rfl
  have h3 : run0 table (3*n) ⟨3, ([true, true] ++ rep [true, true, true] n ++ [true]), [false, true]⟩ = some ⟨3, [true, true, true], ([] ++ rep [false, false, false] n ++ [false, true])⟩ := by 
    exact sweepL table 3 [true, true] [] [true, true, true] [false, false, false] 3 (by intro L R; rfl) n [true] [false, true]
  have h4 : run0 table (5) ⟨3, [true, true, true], ([] ++ rep [false, false, false] n ++ [false, true])⟩ = some ⟨4, [], ([false, true, false, false, false] ++ rep [false, false, false] n ++ [false, true])⟩ := by rfl
  have hr : ([false, true, false, false, false] ++ rep [false, false, false] n ++ [false, true]) = ([false, true, false, false, false] ++ rep [false, false, false] n ++ [false, true]) := rfl
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  rw [hr] at H
  have hc : (1)+(21*n)+(13)+(3*n)+(5) = 24*n+19 := by omega
  rw [hc] at H
  exact H
theorem table_eq : table = fromCodes #[8, 21, 11, 14, 17, 13, 11, 1, 4, 10, 25, 13] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl
theorem never (m : Machine) (hm : compatible (fromCodes #[8, 21, 11, 14, 17, 13, 11, 1, 4, 10, 25, 13]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 5 (fun n => 24*n+19) Row21.seed (by intro n; omega) grow m hm
#print axioms grow
#print axioms table_eq
#print axioms never
end Row21

namespace Row22
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,5⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,false,0⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => none
  | 5,true => some (some ⟨false,false,3⟩)
  | _,_ => none
def family (n : Nat) : Z0 := ⟨4, [], ([false, true] ++ rep [false, false, false] n ++ [false, true])⟩
theorem seed : run0 table 5 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem grow (n : Nat) : run0 table (18*n+17) (family n) = some (family (n+1)) := by
  have h0 : run0 table (1) ⟨4, [], ([false, true] ++ rep [false, false, false] n ++ [false, true])⟩ = some ⟨0, [false, true], ([true] ++ rep [false, false, false] n ++ [false, true])⟩ := by rfl
  have h1 : run0 table (15*n) ⟨0, [false, true], ([true] ++ rep [false, false, false] n ++ [false, true])⟩ = some ⟨0, ([false] ++ rep [true, true, true] n ++ [true]), [true, false, true]⟩ := by 
    exact sweepR table 0 [false] [true] [false, false, false] [true, true, true] 15 (by intro L R; rfl) n [true] [false, true]
  have h2 : run0 table (11) ⟨0, ([false] ++ rep [true, true, true] n ++ [true]), [true, false, true]⟩ = some ⟨3, ([true, true] ++ rep [true, true, true] n ++ [true]), [false, true]⟩ := by rfl
  have h3 : run0 table (3*n) ⟨3, ([true, true] ++ rep [true, true, true] n ++ [true]), [false, true]⟩ = some ⟨3, [true, true, true], ([] ++ rep [false, false, false] n ++ [false, true])⟩ := by 
    exact sweepL table 3 [true, true] [] [true, true, true] [false, false, false] 3 (by intro L R; rfl) n [true] [false, true]
  have h4 : run0 table (5) ⟨3, [true, true, true], ([] ++ rep [false, false, false] n ++ [false, true])⟩ = some ⟨4, [], ([false, true, false, false, false] ++ rep [false, false, false] n ++ [false, true])⟩ := by rfl
  have hr : ([false, true, false, false, false] ++ rep [false, false, false] n ++ [false, true]) = ([false, true, false, false, false] ++ rep [false, false, false] n ++ [false, true]) := rfl
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  rw [hr] at H
  have hc : (1)+(15*n)+(11)+(3*n)+(5) = 18*n+17 := by omega
  rw [hc] at H
  exact H
theorem table_eq : table = fromCodes #[8, 21, 11, 14, 17, 13, 11, 1, 4, 4, 25, 13] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl
theorem never (m : Machine) (hm : compatible (fromCodes #[8, 21, 11, 14, 17, 13, 11, 1, 4, 4, 25, 13]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 5 (fun n => 18*n+17) Row22.seed (by intro n; omega) grow m hm
#print axioms grow
#print axioms table_eq
#print axioms never
end Row22

namespace Row23
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,false,0⟩)
  | 5,false => some (some ⟨false,true,2⟩)
  | 5,true => none
  | _,_ => none
def family (n : Nat) : Z0 := ⟨4, [], ([false, true] ++ rep [false, true, false, false, true, false] n ++ [false, true])⟩
theorem seed : run0 table 5 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem grow (n : Nat) : run0 table (40*n+37) (family n) = some (family (n+1)) := by
  have h0 : run0 table (1) ⟨4, [], ([false, true] ++ rep [false, true, false, false, true, false] n ++ [false, true])⟩ = some ⟨0, [false, true], ([true] ++ rep [false, true, false, false, true, false] n ++ [false, true])⟩ := by rfl
  have h1 : run0 table (26*n) ⟨0, [false, true], ([true] ++ rep [false, true, false, false, true, false] n ++ [false, true])⟩ = some ⟨0, ([false, true] ++ rep [true, true, true, true, true, true] n ++ []), [true, false, true]⟩ := by 
    exact sweepR table 0 [false, true] [true] [false, true, false, false, true, false] [true, true, true, true, true, true] 26 (by intro L R; rfl) n [] [false, true]
  have h2 : run0 table (19) ⟨0, ([false, true] ++ rep [true, true, true, true, true, true] n ++ []), [true, false, true]⟩ = some ⟨2, ([true, true, true, true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ []), [true]⟩ := by rfl
  have h3 : run0 table (14*n) ⟨2, ([true, true, true, true, true, true, true] ++ rep [true, true, true, true, true, true] n ++ []), [true]⟩ = some ⟨2, [true, true, true, true, true, true, true], ([] ++ rep [true, false, false, true, false, false] n ++ [true])⟩ := by 
    exact sweepL table 2 [true, true, true, true, true, true, true] [] [true, true, true, true, true, true] [true, false, false, true, false, false] 14 (by intro L R; rfl) n [] [true]
  have h4 : run0 table (17) ⟨2, [true, true, true, true, true, true, true], ([] ++ rep [true, false, false, true, false, false] n ++ [true])⟩ = some ⟨4, [], ([false, true, false, true, false, false, true, false, false] ++ rep [true, false, false, true, false, false] n ++ [true])⟩ := by rfl
  have hr : ([false, true, false, true, false, false, true, false, false] ++ rep [true, false, false, true, false, false] n ++ [true]) = ([false, true, false, true, false, false, true, false] ++ rep [false, true, false, false, true, false] n ++ [false, true]) := (cut_eq [false, true, false, true, false, false, true, false] [false] [false, true, false, false, true, false] [true, false, false, true, false, false] [true] (by rfl) n).symm
  have H := (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
  rw [hr] at H
  have hc : (1)+(26*n)+(19)+(14*n)+(17) = 40*n+37 := by omega
  rw [hc] at H
  exact H
theorem table_eq : table = fromCodes #[8, 24, 11, 14, 17, 13, 11, 19, 4, 1, 10, 25] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl
theorem never (m : Machine) (hm : compatible (fromCodes #[8, 24, 11, 14, 17, 13, 11, 19, 4, 1, 10, 25]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table family 5 (fun n => 40*n+37) Row23.seed (by intro n; omega) grow m hm
#print axioms grow
#print axioms table_eq
#print axioms never
end Row23


/-- Twenty-one disjoint one-hole rows; all completions are nonhalting. -/
def bank : List NeverRow := [
  ⟨fromCodes #[8, 25, 11, 14, 17, 13, 11, 2, 4, 23, 22, 11], Row0.never⟩,
  ⟨fromCodes #[8, 25, 11, 14, 17, 13, 11, 2, 4, 23, 17, 11], Row1.never⟩,
  ⟨fromCodes #[8, 20, 11, 14, 17, 13, 11, 23, 4, 20, 25, 11], Row2.never⟩,
  ⟨fromCodes #[8, 20, 11, 14, 17, 13, 11, 23, 4, 20, 25, 10], Row3.never⟩,
  ⟨fromCodes #[8, 20, 11, 14, 17, 13, 11, 23, 4, 20, 25, 9], Row4.never⟩,
  ⟨fromCodes #[8, 20, 11, 14, 17, 13, 11, 21, 4, 20, 25, 11], Row5.never⟩,
  ⟨fromCodes #[8, 20, 11, 14, 17, 13, 11, 21, 4, 20, 25, 2], Row6.never⟩,
  ⟨fromCodes #[8, 19, 11, 14, 17, 13, 11, 23, 4, 20, 25, 11], Row7.never⟩,
  ⟨fromCodes #[8, 19, 11, 14, 17, 13, 11, 23, 4, 20, 25, 10], Row8.never⟩,
  ⟨fromCodes #[8, 19, 11, 14, 17, 13, 11, 23, 4, 20, 25, 9], Row9.never⟩,
  ⟨fromCodes #[8, 19, 11, 14, 17, 13, 11, 21, 4, 20, 25, 11], Row10.never⟩,
  ⟨fromCodes #[8, 19, 11, 14, 17, 13, 11, 21, 4, 20, 25, 2], Row11.never⟩,
  ⟨fromCodes #[8, 19, 11, 14, 17, 13, 11, 23, 4, 18, 11, 25], Row12.never⟩,
  ⟨fromCodes #[8, 19, 11, 14, 17, 13, 11, 23, 4, 18, 9, 25], Row13.never⟩,
  ⟨fromCodes #[8, 22, 11, 14, 17, 13, 11, 2, 4, 15, 16, 25], Row16.never⟩,
  ⟨fromCodes #[8, 10, 11, 14, 17, 13, 11, 24, 4, 13, 2, 25], Row18.never⟩,
  ⟨fromCodes #[8, 4, 11, 14, 17, 13, 11, 24, 4, 13, 2, 25], Row19.never⟩,
  ⟨fromCodes #[8, 24, 11, 14, 17, 13, 11, 19, 4, 10, 12, 25], Row20.never⟩,
  ⟨fromCodes #[8, 21, 11, 14, 17, 13, 11, 1, 4, 10, 25, 13], Row21.never⟩,
  ⟨fromCodes #[8, 21, 11, 14, 17, 13, 11, 1, 4, 4, 25, 13], Row22.never⟩,
  ⟨fromCodes #[8, 24, 11, 14, 17, 13, 11, 19, 4, 1, 10, 25], Row23.never⟩
]
theorem bank_sound (B : Nat) (p : PartialMachine) (h : ext bank p = true)
    (m : Machine) (hm : compatible p m) : BB6.Agent49BoxBridge.DecidedBelow B m :=
  ext_sound bank B p h m hm
#print axioms bank_sound
end BB6.Agent48E4B14Sweep
