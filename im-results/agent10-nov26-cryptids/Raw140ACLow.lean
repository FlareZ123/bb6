import Raw140ACEntry

namespace Raw140ACLow
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140VariantTransfer Raw140ACWord
open Raw140Double (Reach)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
attribute [local irreducible] run boundary

/-- Finite suffix rewrites are transported through arbitrary mixed words. -/
theorem stepAppend (k : Nat) (W V : List Bool) {Y Z : List Sym}
    (h : Prepared Y (word V++Z)) :
    Reach base (K (k+1) W Y) (K k (false::W++V) Z) := by
  have h0 := stepWord k W h
  exact shiftWord k (false::W) V Z ▸ h0

theorem prep52 : Prepared [S 5,S 2] [S 2,S 2,S 1] := by
  intro X; refine ⟨42,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 14 42
      ⟨4,true,[S 2],[S 3,S 5,S 2]⟩ ⟨1,false,[],[S 2,S 2,S 2,S 2,S 1]⟩ X [] (by decide +kernel)

theorem prep2 : Prepared [S 2] [S 1,S 5] := by
  intro X; refine ⟨54,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 18 54
      ⟨4,true,[S 2],[S 3,S 2]⟩ ⟨1,false,[],[S 2,S 2,S 1,S 5]⟩ X [] (by decide +kernel)

theorem prep5 : Prepared [S 5] [S 4,S 2] := by
  intro X; refine ⟨34,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 12 34
      ⟨4,true,[S 2],[S 3,S 5]⟩ ⟨1,false,[],[S 2,S 2,S 4,S 2]⟩ X [] (by decide +kernel)

theorem prep242 : Prepared [S 2,S 4,S 2] [S 5,S 2,S 2,S 1] := by
  intro X; refine ⟨70,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 24 70
      ⟨4,true,[S 2],[S 3,S 2,S 4,S 2]⟩ ⟨1,false,[],[S 2,S 2,S 5,S 2,S 2,S 1]⟩ X [] (by decide +kernel)

theorem prep5221 : Prepared [S 5,S 2,S 2,S 1] [S 2,S 2,S 3,S 1] := by
  intro X; refine ⟨42,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 14 42
      ⟨4,true,[S 2],[S 3,S 5,S 2,S 2,S 1]⟩ ⟨1,false,[],[S 2,S 2,S 2,S 2,S 3,S 1]⟩ X [] (by decide +kernel)

theorem prep511 : Prepared [S 5,S 1,S 1] [S 2,S 2,S 4,S 2] := by
  intro X; refine ⟨90,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 28 90
      ⟨4,true,[S 2],[S 3,S 5,S 1,S 1]⟩ ⟨1,false,[],[S 2,S 2,S 2,S 2,S 4,S 2]⟩ X [] (by decide +kernel)

/-- The 42 tail consumes one trailing 2 from the mixed word, then becomes C31. -/
theorem tail42 (k : Nat) (W : List Bool) :
    Reach base (K (k+2) (W++[false]) [S 4,S 2])
      (K k (false::false::(W++[false,false])) (Raw14042Counter.cword .c31)) := by
  have h0 := stepWord (k+1) W prep242
  have e := shiftWord (k+2) W [false] [S 4,S 2]
  have h0' : Reach base (K (k+2) (W++[false]) [S 4,S 2]) (K (k+1) (false::W) [S 5,S 2,S 2,S 1]) := by
    rw [←e]; exact h0
  have h1 := stepAppend k (false::W) [false,false] prep5221
  exact Reach.trans h0' h1

/-- The empty suffix consumes a trailing 2, then follows the 15/5/42 route. -/
theorem tailEmpty (k : Nat) (W : List Bool) :
    Reach base (K (k+5) (W++[false]) [])
      (K k (false::false::false::false::false::(W++[false,false])) (Raw14042Counter.cword .c31)) := by
  have h0 := stepWord (k+4) W prep2
  have e := shiftWord (k+5) W [false] []
  have h0' : Reach base (K (k+5) (W++[false]) []) (K (k+4) (false::W) [S 1,S 5]) := by
    rw [←e]; exact h0
  have h1 := oneStep (k+3) (false::W) [S 5]
  have h2 := stepWord (k+2) (false::(false::W++[false])) prep5
  have h3 := tail42 k (false::false::false::W)
  have h := Reach.trans (Reach.trans h0' h1) h2
  simpa only [List.cons_append,List.append_assoc] using Reach.trans h h3

theorem tail152 (k : Nat) (W : List Bool) :
    Reach base (K (k+8) W (Raw140ERSuffix.tailWord .t152))
      (K k (List.replicate 8 false++W++List.replicate 5 false) (Raw14042Counter.cword .c31)) := by
  have h0 := oneStep (k+7) W [S 5,S 2]
  have h1 := stepAppend (k+6) (false::W++[false]) [false,false] prep52
  have h2 := oneStep (k+5) (false::(false::W++[false])++[false,false]) []
  have h3 := tailEmpty k (false::false::false::(W++[false,false,false]))
  have h := Reach.trans (Reach.trans h0 h1) h2
  simp only [List.cons_append,List.append_assoc] at h h3
  simpa only [Raw140ERSuffix.tailWord,List.cons_append,List.append_assoc,List.replicate_succ,List.replicate_zero,List.nil_append] using Reach.trans h h3

theorem tail11511 (k : Nat) (W : List Bool) :
    Reach base (K (k+5) W (Raw140ERSuffix.tailWord .t11511))
      (K k (List.replicate 5 false++W++List.replicate 5 false) (Raw14042Counter.cword .c31)) := by
  have h0 := oneStep (k+4) W [S 1,S 5,S 1,S 1]
  have h1 := oneStep (k+3) (false::W++[false]) [S 5,S 1,S 1]
  have h2 := stepAppend (k+2) (false::(false::W++[false])++[false]) [false,false] prep511
  have h3 := tail42 k (false::false::false::(W++[false,false,false]))
  have h := Reach.trans (Reach.trans h0 h1) h2
  simp only [List.cons_append,List.append_assoc] at h h3
  simpa only [Raw140ERSuffix.tailWord,List.cons_append,List.append_assoc,List.replicate_succ,List.replicate_zero,List.nil_append] using Reach.trans h h3

#print axioms tail152
#print axioms tail11511
end Raw140ACLow
