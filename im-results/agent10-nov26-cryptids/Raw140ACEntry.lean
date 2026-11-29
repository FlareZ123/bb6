import Raw140ACWord
import Raw140BMarkerOuter

namespace Raw140ACEntry
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140VariantTransfer
open Raw140Double (Reach)
open Raw140ACWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
attribute [local irreducible] run boundary

/-- Convert all remaining leading 1s and their delimiter to a bank of 2s. -/
theorem leading (b : Nat) (X Y : List Sym) :
    Reach base (boundary 2 true (S 6::X) (U 1 (b+1) ++ S 5::Y))
      (boundary 1 false X (U 2 (b+3) ++ Y)) := by
  have h0 := sweepR base 2 (S 1) (S 6) 3 (b+1) (S 6::X) (S 5::Y) (by rfl)
  have h1 := stepR base 2 1 false (S 5) (S 2) 5 (U 6 (b+2) ++ X) Y (by rfl)
  have h2 := sweepL base 1 (S 6) (S 2) 3 (b+2) X (S 2::Y) (by rfl)
  simp only [U,List.replicate_succ,List.cons_append,rep_cons] at h0 h1 h2 ⊢
  exact ⟨_,join (join h0 h1) h2⟩

theorem seed (k b : Nat) (Y : List Sym) :
    Reach base (boundary 1 false (U 3 (k+2) ++ [S 2]) (U 2 (b+3) ++ Y))
      (K k (true::List.replicate (b+1) false) Y) := by
  have h := Raw140Framed.execute_sound base true true 11 33
    ⟨1,false,[S 3,S 3],[S 2,S 2,S 2]⟩ ⟨4,true,[S 2,S 7],[S 3,S 3,S 2]⟩
    (U 3 k ++ [S 2]) (U 2 b ++ Y) (by decide +kernel)
  refine ⟨33,?_⟩
  simpa only [Raw140Framed.prim,ite_true,List.cons_append,List.nil_append,K,word,word_two,Bool.false_eq_true,ite_false,U,List.replicate_succ,List.append_assoc] using h

def A (k b : Nat) (Y : List Sym) : Prim := boundary 0 true (U 3 (k+2) ++ [S 2]) (U 1 (b+2) ++ S 5::Y)

theorem enter43 (k b : Nat) (Y : List Sym) :
    Reach M43 (A k b Y) (K k (true::List.replicate (b+1) false) Y) := by
  have h0 := stepR M43 0 2 true (S 1) (S 6) 3 (U 3 (k+2) ++ [S 2]) (U 1 (b+1) ++ S 5::Y) (by rfl)
  have h1 := leading b (U 3 (k+2) ++ [S 2]) Y
  have h2 := seed k b Y
  exact Reach.trans ⟨3,by simpa only [A,U,List.replicate_succ,List.cons_append,ite_true] using h0⟩ (Reach.ext (fill_extends _ _) (Reach.trans h1 h2))

theorem enter74 (k b : Nat) (Y : List Sym) :
    Reach M74 (A k b Y) (K k (true::List.replicate (b+1) false) Y) := by
  have h0 := stepR M74 0 2 true (S 1) (S 6) 5 (U 3 (k+2) ++ [S 2]) (U 1 (b+1) ++ S 5::Y) (by rfl)
  have h1 := leading b (U 3 (k+2) ++ [S 2]) Y
  have h2 := seed k b Y
  exact Reach.trans ⟨5,by simpa only [A,U,List.replicate_succ,List.cons_append,ite_true] using h0⟩ (Reach.ext (fill_extends _ _) (Reach.trans h1 h2))

def firstMixed : Prim := K 66 (true::List.replicate 3 false) (Raw140ERExit.trip115 3 ++ Raw140ERSuffix.tailWord .t11511)

theorem firstMixed43 : Reach M43 primBlank firstMixed :=
  Reach.trans Raw140BMarkerOuter.firstA43 (enter43 66 2 _)
theorem firstMixed74 : Reach M74 primBlank firstMixed :=
  Reach.trans Raw140BMarkerOuter.firstA74 (enter74 66 2 _)

#print axioms enter43
#print axioms enter74
#print axioms firstMixed43
#print axioms firstMixed74
end Raw140ACEntry
