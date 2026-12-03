import Raw55OLF874Alternating

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9Raw55OLF874Heterogeneous
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent9Raw55OLF874Macro
open BB6.Agent9Raw55OLF874Packets BB6.Agent9Raw55OLF874Alternating

def Z : List Bool := [false,false,true,true,true,true]

theorem right_start31 (L R : List Bool) :
    run0 table 31 (B (false::L) (U ++ R)) =
      some (D (pair ++ Z ++ L) R) := by rfl

theorem right_W8 (L R : List Bool) :
    run0 table 8 (D (pair ++ L) (W ++ R)) =
      some (D (pair ++ Z ++ L) R) := by rfl

theorem right_W (n : Nat) (L R : List Bool) :
    run0 table (8*n) (D (pair ++ L) (rep W n ++ R)) =
      some (D (pair ++ rep Z n ++ L) R) := by
  simpa only [D,List.nil_append] using
    sweepR table 3 pair [] W Z 8 right_W8 n L R

def rv (k : Nat) : List Bool :=
  [true,true,false] ++ rep revAlt k ++ [false,true,true,true,true]

theorem right_X (k : Nat) (L R : List Bool) :
    run0 table (13+2*k) (D (pair ++ L) (X ++ rep alt k ++ Z3 ++ R)) =
      some (B (false::(rv k ++ L)) R) := by
  cases k with
  | zero => rfl
  | succ k =>
    have h1 := right_W8 L (rep alt k ++ Z3 ++ R)
    have h2 := right_pairs k (true::(Z ++ L)) (Z3 ++ R)
    have h3 := right_finish (rep revAlt k ++ (true::(Z ++ L))) R
    have h := join0 (join0 h1 (by simpa only [pair,List.cons_append,List.nil_append,List.append_assoc] using h2))
      (by simpa only [Z3,List.append_assoc] using h3)
    rw [show 8+2*k+7=13+2*(k+1) by omega] at h
    have hh : rv (k+1) = [true,true,false] ++ rep revAlt k ++ [true,false,false,true,true,true,true] := by
      unfold rv
      rw [show rep revAlt (k+1) = rep revAlt k ++ revAlt from by
        rw [rep_snoc]; rfl]
      simp only [revAlt,List.append_assoc,List.cons_append,List.nil_append]
    rw [hh]
    simpa only [rep,X,W,Z,alt,revAlt,List.append_assoc,List.cons_append,List.nil_append] using h

theorem right_long (k n : Nat) (L R : List Bool) :
    run0 table (44+2*k+8*n) (B (false::L) (U ++ rep W n ++ X ++ rep alt k ++ Z3 ++ R)) =
      some (B (false::(rv k ++ rep Z (n+1) ++ L)) R) := by
  have h1 := right_start31 L (rep W n ++ X ++ rep alt k ++ Z3 ++ R)
  have h2 := right_W n (Z ++ L) (X ++ rep alt k ++ Z3 ++ R)
  have h3 := right_X k (rep Z n ++ Z ++ L) R
  have h := join0 (join0 h1 (by simpa only [List.append_assoc] using h2))
    (by simpa only [List.append_assoc] using h3)
  rw [show 31+8*n+(13+2*k)=44+2*k+8*n by omega] at h
  simpa only [List.append_assoc,← List.append_assoc (rep Z n) Z L,rep_snoc Z n,rep] using h

theorem rep_add (P : List Bool) (a b : Nat) :
    rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega, rep, ih]
    simp only [rep,List.append_assoc]

theorem rep_triple (n : Nat) : rep triple n = rep alt (3*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      rep triple (n+1) = triple ++ rep triple n := rfl
      _ = rep alt 3 ++ rep alt (3*n) := by rw [ih]; rfl
      _ = rep alt (3+3*n) := (rep_add alt 3 (3*n)).symm
      _ = rep alt (3*(n+1)) := by rw [show 3+3*n=3*(n+1) by omega]

def cross (k j : Nat) := evenRun k ++ rep alt (3*j+1) ++ zz
def code (k j : Nat) : List Bool :=
  match j with
  | 0 => rightPacket (k+1)
  | j+1 => U ++ rep W j ++ X ++ rep alt k ++ Z3
def restore (k j : Nat) := rv k ++ rep Z j
def lc (k : Nat) : Nat → Nat
  | 0 => 2*k+22
  | j+1 => 2*k+12+60*(j+1)
def rc (k : Nat) : Nat → Nat
  | 0 => 2*k+26
  | j+1 => 2*k+36+8*(j+1)

theorem left_cross (k j : Nat) (L R : List Bool) :
    run0 table (lc k j) (B ([true,false] ++ cross k j ++ L) R) =
      some (B ([true,false] ++ L) (code k j ++ R)) := by
  have h1 := enter_reduced k (rep alt (3*j+1) ++ zz ++ L) R
  cases j with
  | zero =>
    have h2 := reduced_small1 L (rep alt k ++ Z3 ++ R)
    have h := join0 h1 (by simpa only [Nat.mul_zero,Nat.zero_add,rep,List.append_assoc,List.cons_append,List.nil_append] using h2)
    rw [show 2*k+7+15=2*k+22 by omega] at h
    simpa only [cross,code,lc,rightPacket,rep,alt,Z3,zz,Nat.mul_zero,Nat.zero_add,List.append_assoc,List.cons_append,List.nil_append] using h
  | succ j =>
    cases j with
    | zero =>
      have h2 := reduced_small4 L (rep alt k ++ Z3 ++ R)
      have h := join0 h1 (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2)
      rw [show 2*k+7+65=2*k+12+60*1 by omega] at h
      simpa only [cross,code,lc,rep,Nat.zero_add,List.cons_append,List.nil_append,List.append_assoc] using h
    | succ j =>
      have h2 := reduced2 j L (rep alt k ++ Z3 ++ R)
      have hh : rep alt 5 ++ rep triple j ++ rep alt 2 = rep alt (3*(j+1+1)+1) := by
        rw [rep_triple,← rep_add,← rep_add]
        congr 1
        omega
      rw [List.append_assoc [true] (rep alt 5) (rep triple j), List.append_assoc [true] (rep alt 5 ++ rep triple j) (rep alt 2)] at h2
      rw [hh] at h2
      have h := join0 h1 (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2)
      rw [show 2*k+7+(125+60*j)=2*k+12+60*(j+1+1) by omega] at h
      simpa only [cross,code,lc,rep,List.append_assoc,List.cons_append,List.nil_append] using h

theorem right_cross (k j : Nat) (L R : List Bool) :
    run0 table (rc k j) (B (false::L) (code k j ++ R)) =
      some (B (false::(restore k j ++ L)) R) := by
  cases j with
  | zero =>
    simpa only [code,rc,restore,rv,restored,rep,List.append_nil] using right_packet k L R
  | succ j =>
    have h := right_long k j L R
    rw [show 44+2*k+8*j=2*k+36+8*(j+1) by omega] at h
    simpa only [code,rc,restore,List.append_assoc] using h

theorem total_cross_cost (k j : Nat) : lc k j + rc k j = 4*k+48+68*j := by
  cases j <;> simp [lc,rc] <;> omega

def Zrot : List Bool := [true,true,true,true,false,false]
def outCross (k j : Nat) := cluster6 k ++ rep Zrot j

theorem rotate_Z (j : Nat) : four ++ rep Z j = rep Zrot j ++ four := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change four ++ (Z ++ rep Z j) = (Zrot ++ rep Zrot j) ++ four
    calc
      _ = Zrot ++ (four ++ rep Z j) := by rfl
      _ = _ := by rw [ih]; simp only [List.append_assoc]

theorem rotate_cross (k j : Nat) :
    four ++ restore k j = outCross k j ++ four := by
  have h : four ++ rv k = cluster6 k ++ four := by
    calc
      _ = six ++ ([false] ++ rep revAlt k) ++ [false,true,true,true,true] := by
        simp only [four,rv,six,List.append_assoc,List.cons_append,List.nil_append]
      _ = _ := by rw [rotate_alt]; simp only [cluster6,four,List.append_assoc,List.cons_append,List.nil_append]
  rw [restore,← List.append_assoc,h,List.append_assoc,rotate_Z]
  simp only [outCross,List.append_assoc]

#print axioms right_long
#print axioms left_cross
#print axioms right_cross
#print axioms total_cross_cost
#print axioms rotate_cross

def leftWord : List (Nat × Nat) → List Bool
  | [] => []
  | (k,j)::xs => cross k j ++ leftWord xs
def codeWord : List (Nat × Nat) → List Bool
  | [] => []
  | (k,j)::xs => codeWord xs ++ code k j
def restoredWord : List (Nat × Nat) → List Bool
  | [] => []
  | (k,j)::xs => restore k j ++ restoredWord xs
def outWord : List (Nat × Nat) → List Bool
  | [] => []
  | (k,j)::xs => outCross k j ++ outWord xs
def leftCost : List (Nat × Nat) → Nat
  | [] => 0
  | (k,j)::xs => lc k j + leftCost xs
def rightCost : List (Nat × Nat) → Nat
  | [] => 0
  | (k,j)::xs => rc k j + rightCost xs
def totalCost : List (Nat × Nat) → Nat
  | [] => 0
  | (k,j)::xs => 4*k+48+68*j + totalCost xs

theorem cost_sum (xs : List (Nat × Nat)) :
    leftCost xs + rightCost xs = totalCost xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨k,j⟩
    simp only [leftCost,rightCost,totalCost]
    have h := total_cross_cost k j
    omega

theorem left_word (xs : List (Nat × Nat)) (L R : List Bool) :
    run0 table (leftCost xs) (B ([true,false] ++ leftWord xs ++ L) R) =
      some (B ([true,false] ++ L) (codeWord xs ++ R)) := by
  induction xs generalizing R with
  | nil => simp [leftCost,leftWord,codeWord,run0]
  | cons x xs ih =>
    rcases x with ⟨k,j⟩
    have h1 := left_cross k j (leftWord xs ++ L) R
    have h2 := ih (code k j ++ R)
    have h := join0 h1 h2
    simpa only [leftWord,leftCost,codeWord,List.append_assoc] using h

theorem right_word (xs : List (Nat × Nat)) (L R : List Bool) :
    run0 table (rightCost xs) (B (false::L) (codeWord xs ++ R)) =
      some (B (false::(restoredWord xs ++ L)) R) := by
  induction xs generalizing R with
  | nil => simp [rightCost,codeWord,restoredWord,run0]
  | cons x xs ih =>
    rcases x with ⟨k,j⟩
    have h1 := ih (code k j ++ R)
    have h2 := right_cross k j (restoredWord xs ++ L) R
    have h := join0 h1 h2
    rw [Nat.add_comm (rightCost xs) (rc k j)] at h
    simpa only [rightCost,codeWord,restoredWord,List.append_assoc] using h

theorem rotate_word (xs : List (Nat × Nat)) :
    four ++ restoredWord xs = outWord xs ++ four := by
  induction xs with
  | nil => simp [restoredWord,outWord]
  | cons x xs ih =>
    rcases x with ⟨k,j⟩
    simp only [restoredWord,outWord]
    rw [← List.append_assoc,rotate_cross,List.append_assoc,ih]
    simp only [List.append_assoc]

/-- Arbitrary heterogeneous neutral prefix. The turn hypothesis must preserve
    its exact encoded right stack, not merely a right-only abstraction. -/
theorem section_word (xs : List (Nat × Nat)) (c : Nat) (L T R : List Bool)
    (turn : run0 table c (B ([true,false] ++ L) (codeWord xs ++ Q ++ R)) =
      some (B (false::T) (codeWord xs ++ Q ++ R))) :
    run0 table (55+totalCost xs+c) (B (H ++ leftWord xs ++ L) (fiveZeros ++ R)) =
      some (B (H ++ outWord xs ++ four ++ T) R) := by
  have h1 := entry_packet (leftWord xs ++ L) R
  have h2 := left_word xs L (Q ++ R)
  have h3 := right_word xs T (Q ++ R)
  have h4 : run0 table 28 (B (false::(restoredWord xs ++ T)) (Q ++ R)) =
      some (B (H ++ four ++ restoredWord xs ++ T) R) := by
    have h := right_packet 1 (restoredWord xs ++ T) R
    simpa only [Q,V,H,htail,four,restored,rep,revAlt,List.cons_append,List.nil_append,List.append_assoc] using h
  have h12 := join0 h1 h2
  have h123 := join0 h12 (by simpa only [List.append_assoc] using turn)
  have h1234 := join0 h123 (by simpa only [List.append_assoc] using h3)
  have h := join0 h1234 h4
  have hc := cost_sum xs
  rw [show 27+leftCost xs+c+rightCost xs+28=55+totalCost xs+c by omega] at h
  have hh : H ++ four ++ restoredWord xs ++ T = H ++ outWord xs ++ four ++ T := by
    simp only [List.append_assoc]
    rw [← List.append_assoc four (restoredWord xs) T, rotate_word]
    simp only [List.append_assoc]
  rw [hh] at h
  simpa only [fiveZeros,List.append_assoc] using h

#print axioms section_word

end BB6.Agent9Raw55OLF874Heterogeneous
