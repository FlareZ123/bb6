import Raw140DoubleOnes
import Raw140Framed

namespace Raw140BMarkerLowReturn
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140ERSweep
open Raw140Double (Reach)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
attribute [local irreducible] run boundary

/-- A normalized two-bank frontier, both left contexts retained. -/
def ER (a b : Nat) (X Y : List Sym) : Prim :=
  boundary 4 true (S 1::S 1::(U 3 b ++ S 1::(U 3 a ++ X))) Y

def EL (a b : Nat) (X Y : List Sym) : Prim :=
  boundary 4 false X (U 1 a ++ S 5::(U 1 b ++ Y))

theorem sweepCross (a n : Nat) (X Y : List Sym) :
    Reach base (boundary 4 false (U 3 (n+1) ++ S 1::(U 3 a ++ X)) Y)
      (EL (a+1) n X Y) := by
  have h0 := sweepL base 4 (S 3) (S 1) 3 (n+1) (S 1::(U 3 a ++ X)) Y (by rfl)
  have h1 := Raw140DoubleOnes.cross a X (U 1 n ++ Y)
  refine ⟨(n+1)*3+(12+3*(a+1)),?_⟩
  simp only [U,List.replicate_succ,List.cons_append] at h0 h1
  simpa only [EL,U,List.replicate_succ,List.cons_append,List.append_assoc] using join h0 h1

/-- The 215 suffix adds two ones to the inner bank and produces a double 5. -/
theorem exit215 (a b : Nat) (X : List Sym) :
    Reach base (ER a b X [S 2,S 1,S 5]) (EL (a+1) (b+2) X [S 5,S 5]) := by
  let Z := U 3 b ++ S 1::(U 3 a ++ X)
  have h0 := Raw140Framed.execute_sound base true false 10 30
    ⟨4,true,[S 1,S 1],[S 2,S 1,S 5]⟩ ⟨4,false,[S 3],[S 1,S 1,S 5,S 5]⟩ Z [] (by decide +kernel)
  have h1 := sweepCross a b X [S 1,S 1,S 5,S 5]
  simp only [Raw140Framed.prim,ite_true,Bool.false_eq_true,ite_false,List.append_nil,List.cons_append,List.nil_append,Z] at h0
  have h0' : Reach base (ER a b X [S 2,S 1,S 5])
    (boundary 4 false (U 3 (b+1) ++ S 1::(U 3 a ++ X)) [S 1,S 1,S 5,S 5]) := by
    refine ⟨30,?_⟩
    simpa only [ER,U,List.replicate_succ,List.cons_append] using h0
  simpa only [EL,U,List.replicate_succ,List.cons_append,rep_cons] using Reach.trans h0' h1

/-- The 42 suffix initially produces a single 2. -/
theorem exit42 (a b : Nat) (X : List Sym) :
    Reach base (ER a b X [S 4,S 2]) (EL (a+1) (b+1) X [S 5,S 2]) := by
  let Z := U 3 b ++ S 1::(U 3 a ++ X)
  have h0 := Raw140Framed.execute_sound base true false 7 17
    ⟨4,true,[S 1,S 1],[S 4,S 2]⟩ ⟨4,false,[S 3,S 3],[S 5,S 2]⟩ Z [] (by decide +kernel)
  have h1 := sweepCross a (b+1) X [S 5,S 2]
  simp only [Raw140Framed.prim,ite_true,Bool.false_eq_true,ite_false,List.append_nil,List.cons_append,List.nil_append,Z] at h0
  have h0' : Reach base (ER a b X [S 4,S 2])
    (boundary 4 false (U 3 (b+2) ++ S 1::(U 3 a ++ X)) [S 5,S 2]) := by
    refine ⟨17,?_⟩
    simpa only [ER,U,List.replicate_succ,List.cons_append] using h0
  exact Reach.trans h0' h1

/-- A single 2 temporarily removes the inner delimiter. -/
theorem exit2 (a b : Nat) (X : List Sym) :
    Reach base (ER a b X [S 2]) (EL (a+1) (b+1) X [S 2,S 1]) := by
  let Z := U 3 b ++ S 1::(U 3 a ++ X)
  have h0 := Raw140Framed.execute_sound base true false 8 22
    ⟨4,true,[S 1,S 1],[S 2]⟩ ⟨4,false,[S 3],[S 1,S 2,S 1]⟩ Z [] (by decide +kernel)
  have h1 := sweepCross a b X [S 1,S 2,S 1]
  simp only [Raw140Framed.prim,ite_true,Bool.false_eq_true,ite_false,List.append_nil,List.cons_append,List.nil_append,Z] at h0
  have h0' : Reach base (ER a b X [S 2])
    (boundary 4 false (U 3 (b+1) ++ S 1::(U 3 a ++ X)) [S 1,S 2,S 1]) := by
    refine ⟨22,?_⟩
    simpa only [ER,U,List.replicate_succ,List.cons_append] using h0
  simpa only [EL,U,List.replicate_succ,rep_cons,List.cons_append] using Reach.trans h0' h1

/-- Convert an initial 3-bank followed by two marked 3-banks back into ones. -/
theorem sweepTwoCross (a b n : Nat) (X Y : List Sym) :
    Reach base (boundary 4 false (U 3 (n+1) ++ S 1::(U 3 b ++ S 1::(U 3 a ++ X))) Y)
      (EL (a+1) b X (S 5::(U 1 n ++ Y))) := by
  have h0 := sweepL base 4 (S 3) (S 1) 3 (n+1) (S 1::(U 3 b ++ S 1::(U 3 a ++ X))) Y (by rfl)
  have h1 := Raw140DoubleOnes.cross b (S 1::(U 3 a ++ X)) (U 1 n ++ Y)
  have h2 := Raw140DoubleOnes.cross a X (U 1 b ++ S 5::(U 1 n ++ Y))
  simp only [U,List.replicate_succ,List.cons_append] at h0 h1 h2
  exact ⟨_,join (join h0 h1) h2⟩

theorem exit5 (a b : Nat) (X : List Sym) :
    Reach base (ER a b X [S 5]) (EL (a+1) b X [S 5,S 1,S 1]) := by
  let Z := U 3 b ++ S 1::(U 3 a ++ X)
  have h0 := Raw140Framed.execute_sound base true false 8 24
    ⟨4,true,[S 1,S 1],[S 5]⟩ ⟨4,false,[S 3,S 3,S 1],[S 1]⟩ Z [] (by decide +kernel)
  have h0' : Reach base (ER a b X [S 5])
    (boundary 4 false (U 3 (1+1) ++ S 1::(U 3 b ++ S 1::(U 3 a ++ X))) [S 1]) := by
    refine ⟨24,?_⟩
    simpa only [ER,Raw140Framed.prim,ite_true,Bool.false_eq_true,ite_false,List.append_nil,List.cons_append,List.nil_append,Z,U,List.replicate_succ,List.replicate_zero] using h0
  have h1 := sweepTwoCross a b 1 X [S 1]
  simpa only [U,List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append] using Reach.trans h0' h1

theorem exit11 (a b : Nat) (X : List Sym) :
    Reach base (ER a b X [S 1,S 1]) (EL (a+1) b X [S 5,S 5,S 4,S 2]) := by
  let Z := U 3 b ++ S 1::(U 3 a ++ X)
  have h0 := Raw140Framed.execute_sound base true false 15 49
    ⟨4,true,[S 1,S 1],[S 1,S 1]⟩ ⟨4,false,[S 3,S 1],[S 5,S 4,S 2]⟩ Z [] (by decide +kernel)
  have h0' : Reach base (ER a b X [S 1,S 1])
    (boundary 4 false (U 3 (0+1) ++ S 1::(U 3 b ++ S 1::(U 3 a ++ X))) [S 5,S 4,S 2]) := by
    refine ⟨49,?_⟩
    simpa only [ER,Raw140Framed.prim,ite_true,Bool.false_eq_true,ite_false,List.append_nil,List.cons_append,List.nil_append,Z,U,List.replicate_succ,List.replicate_zero] using h0
  have h1 := sweepTwoCross a b 0 X [S 5,S 4,S 2]
  simpa only [U,List.replicate_zero,List.nil_append] using Reach.trans h0' h1

/-- Recollect both banks, consuming one 5, without reading the frame. -/
theorem recollect (a b : Nat) (X Y : List Sym) :
    Reach base (EL a b (S 5::X) (S 5::Y)) (ER a b X Y) :=
  ⟨_,Raw140DoubleOnes.collect a b X Y⟩

/-- The delimiter-free 21 intermediate has an exact recovery rule for inner size b+2. -/
theorem recover21 (a b : Nat) (X : List Sym) :
    Reach base (EL a (b+2) (S 5::X) [S 2,S 1]) (EL (a+1) b X [S 5,S 2,S 1,S 5]) := by
  have h0 := stepL base 4 4 true (S 5) (S 1) 1 X (U 1 a ++ S 5::(U 1 (b+2) ++ [S 2,S 1])) (by rfl)
  have h1 := many a X (S 5::(U 1 (b+2) ++ [S 2,S 1]))
  have h2 := stepR base 4 4 true (S 5) (S 1) 7 (S 1::(U 3 a ++ X)) (U 1 (b+2) ++ [S 2,S 1]) (by rfl)
  have h3 := many (b+2) (S 1::(U 3 a ++ X)) [S 2,S 1]
  let Z := U 3 b ++ S 1::(U 3 a ++ X)
  have h4 := Raw140Framed.execute_sound base true false 9 27
    ⟨4,true,[S 1,S 3,S 3],[S 2,S 1]⟩ ⟨4,false,[S 3],[S 5,S 2,S 1,S 5]⟩ Z [] (by decide +kernel)
  have h5 := sweepCross a b X [S 5,S 2,S 1,S 5]
  simp only [EL,ER,U,List.replicate_succ,List.cons_append,List.append_assoc,Raw140Framed.prim,ite_true,Bool.false_eq_true,ite_false,List.append_nil,List.nil_append,Z] at h0 h1 h2 h3 h4
  exact Reach.trans ⟨_,join (join (join (join h0 h1) h2) h3) h4⟩ h5

/-- Arbitrary ordinary 215 frontier reaches the standard double-ones drain. -/
theorem normalize215 (a b : Nat) (X : List Sym) :
    Reach base (ER a b (S 5::S 5::X) [S 2,S 1,S 5])
      (EL (a+3) (b+2) X [S 5,S 5,S 4,S 2]) := by
  have h0 := exit215 a b (S 5::S 5::X)
  have h1 := recollect (a+1) (b+2) (S 5::X) [S 5]
  have h2 := exit5 (a+1) (b+2) (S 5::X)
  have h3 := recollect (a+2) (b+2) X [S 1,S 1]
  have h4 := exit11 (a+2) (b+2) X
  exact Reach.trans (Reach.trans (Reach.trans (Reach.trans h0 h1) h2) h3) h4

/-- Arbitrary ordinary 42 frontier reaches the standard drain after five 5s. -/
theorem normalize42 (a b : Nat) (X : List Sym) :
    Reach base (ER a b (S 5::S 5::S 5::S 5::S 5::X) [S 4,S 2])
      (EL (a+6) (b+2) X [S 5,S 5,S 4,S 2]) := by
  have h0 := exit42 a b (S 5::S 5::S 5::S 5::S 5::X)
  have h1 := recollect (a+1) (b+1) (S 5::S 5::S 5::S 5::X) [S 2]
  have h2 := exit2 (a+1) (b+1) (S 5::S 5::S 5::S 5::X)
  have h3 := recover21 (a+2) b (S 5::S 5::S 5::X)
  have h4 := recollect (a+3) b (S 5::S 5::X) [S 2,S 1,S 5]
  have h5 := normalize215 (a+3) b X
  exact Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans h0 h1) h2) h3) h4) h5

#print axioms normalize215
#print axioms normalize42
end Raw140BMarkerLowReturn
