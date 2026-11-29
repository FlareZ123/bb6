import Raw140ACLow

namespace Raw140ACDrain
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140VariantTransfer Raw140ACWord
open Raw140Double (Reach)
open Raw14042Counter (CTail cword T ccarry next turn)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
attribute [local irreducible] run boundary

def trip : List Bool := [true,false,false]
def C (k : Nat) (W : List Bool) (s : CTail) : Prim := K k W (cword s)

theorem wordTrip (n : Nat) : word (List.flatten (List.replicate n trip)) = T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,word_append,ih]
    rfl

theorem stepC (k : Nat) (W : List Bool) (s : CTail) :
    Reach base (C (k+1) W s) (C k (false::W++List.flatten (List.replicate (ccarry s) trip)) (next s)) := by
  have h := prepC s
  rw [←wordTrip] at h
  exact Raw140ACLow.stepAppend k W _ h

theorem carryWord (n m : Nat) : List.flatten (List.replicate (n+m) trip) = List.flatten (List.replicate n trip) ++ List.flatten (List.replicate m trip) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Nat.succ_add,List.replicate_succ,List.flatten_cons,ih,List.append_assoc]

theorem repFalse (k : Nat) (W : List Bool) : List.replicate k false ++ false :: W = false :: (List.replicate k false ++ W) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ,List.cons_append,ih]

theorem iterateC (k m : Nat) (W : List Bool) (s : CTail) :
    Reach base (C (k+m) W s)
      (C m (List.replicate k false++W++List.flatten (List.replicate (turn k s).1 trip)) (turn k s).2) := by
  induction k generalizing W s with
  | zero => simpa only [Nat.zero_add,turn,List.replicate_zero,List.flatten_nil,List.nil_append,List.append_nil] using Reach.refl base (C m W s)
  | succ k ih =>
    have h0 := stepC (k+m) W s
    have h1 := ih (false::W++List.flatten (List.replicate (ccarry s) trip)) (next s)
    have h := Reach.trans h0 h1
    simpa only [turn,Nat.add_right_comm,carryWord,List.replicate_succ,List.cons_append,List.append_assoc,repFalse] using h

/-- Deplete the left delimiter through two tail rotations, preserving the mixed word. -/
theorem deplete (W : List Bool) (s : CTail) :
    Reach base (C 0 W s) (boundary 1 false [] (U 2 4 ++ word W ++ T (ccarry s+ccarry (next s)) ++ cword (next (next s)))) := by
  let V := List.flatten (List.replicate (ccarry s) trip)
  let X : List Sym := [S 7,S 2]
  have h0 := scan W X (cword s)
  have h1 := prepC s (bank W++X)
  have h2 := back W X (T (ccarry s)++cword (next s))
  have h3 := Raw14042CounterLocal.finishZero (word W++T (ccarry s)++cword (next s))
  simp only [List.append_assoc,Raw140VariantTransfer.Mbase] at h3
  have h := Reach.trans (Reach.trans (Reach.trans h0 h1) h2) ⟨_,h3⟩
  let W' := false::W++V
  have h' : Reach base (C 0 W s) (boundary 4 true [S 2,S 6] (S 3::(word W'++cword (next s)))) := by
    simpa only [C,K,X,W',V,U,List.replicate_zero,List.nil_append,word,word_append,wordTrip,ite_false,Bool.false_eq_true,List.append_assoc,List.cons_append] using h
  have h4 := scan W' [S 6] (cword (next s))
  have h5 := prepC (next s) (bank W'++[S 6])
  have h6 := back W' [S 6] (T (ccarry (next s)) ++ cword (next (next s)))
  have h7 := stepL base 1 1 false (S 6) (S 2) 3 [] (S 2::S 2::(word W'++T (ccarry (next s)) ++ cword (next (next s)))) (by rfl)
  simp only [List.append_assoc,Bool.false_eq_true,ite_false] at h7
  have h8 := Reach.trans (Reach.trans (Reach.trans (Reach.trans h' h4) h5) h6) ⟨3,h7⟩
  simpa only [W',V,word,word_append,wordTrip,Raw14042Counter.Tadd,U,List.replicate_succ,List.replicate_zero,List.cons_append,List.append_assoc,List.nil_append,Bool.false_eq_true,ite_false] using h8

/-- Root C seed obtained by actual A transfers, not a speculative family. -/
def firstW : List Bool := List.replicate 14 false ++ [true] ++ List.replicate 20 false
def firstC : Prim := C 52 firstW .c31

theorem firstCbase : Reach base Raw140ACEntry.firstMixed firstC := by
  let W := true::List.replicate 3 false
  let W1 := false::false::false::(W++[false,false,false,false,false,false])
  let W2 := false::false::false::(W1++[false,false,false,false,false,false])
  have h0 := pairA 63 1 W .t11511
  have h1 := pairA 60 0 W1 .t542
  have h2 := Raw140ACLow.tail152 52 W2
  exact Reach.trans h0 (Reach.trans h1 h2)

theorem firstC43 : Reach M43 primBlank firstC :=
  Reach.trans Raw140ACEntry.firstMixed43 (Reach.ext (fill_extends _ _) firstCbase)
theorem firstC74 : Reach M74 primBlank firstC :=
  Reach.trans Raw140ACEntry.firstMixed74 (Reach.ext (fill_extends _ _) firstCbase)

def firstBL : Prim := boundary 1 false [] (U 2 70 ++ S 3::(U 2 20 ++ T 9 ++ cword .c31))
theorem firstBLbase : Reach base firstC firstBL := by
  have h0 := iterateC 52 0 firstW .c31
  have h1 := deplete (List.replicate 52 false++firstW++List.flatten (List.replicate (turn 52 .c31).1 trip)) (turn 52 .c31).2
  exact Reach.trans h0 h1

theorem firstBL43 : Reach M43 primBlank firstBL :=
  Reach.trans firstC43 (Reach.ext (fill_extends _ _) firstBLbase)
theorem firstBL74 : Reach M74 primBlank firstBL :=
  Reach.trans firstC74 (Reach.ext (fill_extends _ _) firstBLbase)

#print axioms iterateC
#print axioms deplete
#print axioms firstBL43
#print axioms firstBL74
end Raw140ACDrain
