import Raw140ACDrain

namespace Raw140CDWord
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140VariantTransfer Raw140Double
open Raw14042Counter (CTail cword ccarry next T)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
attribute [local irreducible] run boundary

def Prepared (Y Z : List Sym) : Prop := ∀ X : List Sym,
  Reach base (boundary 2 true (S 4::X) (S 2::Y)) (boundary 3 false (S 5::X) Z)

theorem forward42 (X Y : List Sym) : run base 19 (boundary 2 true (S 4::X) (S 4::S 2::Y)) = some (boundary 2 true (S 4::S 5::X) (S 2::Y)) := by
  simpa only [Raw140Framed.prim,ite_true,List.cons_append,List.nil_append] using
    Raw140Framed.execute_sound base true true 7 19 ⟨2,true,[S 4],[S 4,S 2]⟩ ⟨2,true,[S 4,S 5],[S 2]⟩ X Y (by decide +kernel)
theorem forward62 (X Y : List Sym) : run base 7 (boundary 2 true (S 4::X) (S 6::S 2::Y)) = some (boundary 2 true (S 4::S 4::X) (S 2::Y)) := by
  simpa only [Raw140Framed.prim,ite_true,List.cons_append,List.nil_append] using
    Raw140Framed.execute_sound base true true 3 7 ⟨2,true,[S 4],[S 6,S 2]⟩ ⟨2,true,[S 4,S 4],[S 2]⟩ X Y (by decide +kernel)
theorem lift2 (X Y : List Sym) : run base 5 (boundary 3 false (S 6::X) (S 2::Y)) = some (boundary 2 true (S 4::X) (S 2::Y)) := by
  simpa only [Raw140Framed.prim,ite_true,List.cons_append,List.nil_append] using
    Raw140Framed.execute_sound base true true 3 5 ⟨3,false,[S 6],[S 2]⟩ ⟨2,true,[S 4],[S 2]⟩ X Y (by decide +kernel)

theorem bounceAny (W : List Bool) {Y Z : List Sym} (h : Prepared Y Z) (X : List Sym) :
    Reach base (boundary 2 true (S 4::X) (word W++S 2::Y))
      (boundary 3 false (S 5::X) (word W++Z)) := by
  induction W generalizing X with
  | nil => exact h X
  | cons b W ih =>
    have h0 : Reach base (boundary 2 true (S 4::X) (word (b::W)++S 2::Y))
        (boundary 2 true (S 4::(if b then S 4 else S 5)::X) (word W++S 2::Y)) := by
      cases b <;> cases W with
      | nil => first | exact ⟨_,forward42 X Y⟩ | exact ⟨_,forward62 X Y⟩
      | cons c V =>
        cases c <;> first | exact ⟨_,Raw140Double.forward4_4 X (word V++S 2::Y)⟩ | exact ⟨_,Raw140Double.forward4_6 X (word V++S 2::Y)⟩ | exact ⟨_,Raw140Double.forward6_4 X (word V++S 2::Y)⟩ | exact ⟨_,Raw140Double.forward6_6 X (word V++S 2::Y)⟩
    have h1 := ih ((if b then S 4 else S 5)::X)
    cases b
    · exact Reach.trans (Reach.trans h0 h1) ⟨_,Raw140Double.reverse4 X (word W++Z)⟩
    · exact Reach.trans (Reach.trans h0 h1) ⟨_,Raw140Double.reverse6 X (word W++Z)⟩

/-- Carry a D suffix transduction through any already-converted 4/6 prefix. -/
theorem stepAny (W : List Bool) {Y Z : List Sym} (h : Prepared Y Z) (X : List Sym) :
    Reach base (boundary 3 false (S 6::X) (word W++S 2::Y))
      (boundary 3 false X (S 4::(word W++Z))) := by
  have h0 : Reach base (boundary 3 false (S 6::X) (word W++S 2::Y))
      (boundary 2 true (S 4::X) (word W++S 2::Y)) := by
    cases W with
    | nil => exact ⟨_,lift2 X Y⟩
    | cons b W => cases b <;> first | exact ⟨_,Raw140Double.lift_4 X (word W++S 2::Y)⟩ | exact ⟨_,Raw140Double.lift_6 X (word W++S 2::Y)⟩
  have h1 := bounceAny W h X
  have h2 := stepL base 3 3 false (S 5) (S 4) 3 X (word W++Z) (by rfl)
  exact Reach.trans (Reach.trans h0 h1) ⟨_,h2⟩

theorem dropPrep (Y : List Sym) : Prepared (S 2::Y) (S 4::S 2::Y) := by
  intro X; refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,List.cons_append,List.nil_append] using
    Raw140Framed.execute_sound base true true 7 23 ⟨2,true,[S 4],[S 2,S 2]⟩ ⟨3,false,[S 5],[S 4,S 2]⟩ X Y (by decide +kernel)

/-- Move j twos into the converted suffix, consuming j blocks from the left bank. -/
theorem dropMany (j : Nat) (X Y : List Sym) (W : List Bool) :
    Reach base (boundary 3 false (U 6 j++X) (word W++U 2 (j+1)++Y))
      (boundary 3 false X (U 4 j++word W++U 4 j++S 2::Y)) := by
  induction j generalizing W with
  | zero => simpa only [U,List.replicate_zero,List.replicate_succ,List.nil_append,List.append_assoc,List.cons_append] using Reach.refl base (boundary 3 false X (word W++S 2::Y))
  | succ j ih =>
    have h0 := stepAny W (dropPrep (U 2 j++Y)) (U 6 j++X)
    let V := false::(W++[false])
    have h0' : Reach base (boundary 3 false (U 6 (j+1)++X) (word W++U 2 (j+2)++Y))
        (boundary 3 false (U 6 j++X) (word V++U 2 (j+1)++Y)) := by
      simpa only [V,word,word_append,ite_false,Bool.false_eq_true,U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc] using h0
    have h1 := ih V
    have h := Reach.trans h0' h1
    simpa only [V,word,word_append,ite_false,Bool.false_eq_true,U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc,rep_cons] using h

/-- Invoke a C tail rotation once a 2/3 separator is encountered. -/
theorem rotate (V : List Bool) (s : CTail) (X : List Sym) :
    Reach base (boundary 2 true (S 4::X) (S 2::S 3::(Raw140ACWord.word V++cword s)))
      (boundary 1 false (S 4::X) (S 2::S 2::(Raw140ACWord.word V++T (ccarry s)++cword (next s)))) := by
  have h0 := Raw140Framed.execute_sound base true true 3 9 ⟨2,true,[S 4],[S 2,S 3]⟩ ⟨4,true,[S 2,S 4],[S 3]⟩ X (Raw140ACWord.word V++cword s) (by decide +kernel)
  have h1 := Raw140ACWord.scan V (S 4::X) (cword s)
  have h2 := Raw140ACWord.prepC s (Raw140ACWord.bank V++S 4::X)
  have h3 := Raw140ACWord.back V (S 4::X) (T (ccarry s)++cword (next s))
  simp only [Raw140Framed.prim,ite_true,List.cons_append,List.nil_append] at h0
  simpa only [List.append_assoc] using Reach.trans (Reach.trans (Reach.trans ⟨_,h0⟩ h1) h2) h3

/-- Convert the next run of twos and the next 3 separator into the D output. -/
theorem collect (b : Nat) (X Y : List Sym) :
    Reach base (boundary 1 false (S 4::X) (U 2 (b+2)++S 3::Y))
      (boundary 3 false (S 5::X) (U 4 (b+2)++S 2::Y)) := by
  have h0 := stepL base 1 1 true (S 4) (S 5) 5 X (U 2 (b+2)++S 3::Y) (by rfl)
  have h1 := sweepR base 1 (S 2) (S 5) 3 (b+2) (S 5::X) (S 3::Y) (by rfl)
  have h2 := stepR base 1 3 false (S 3) (S 2) 1 (U 5 (b+2)++S 5::X) Y (by rfl)
  have h3 := sweepL base 3 (S 5) (S 4) 3 (b+2) (S 5::X) (S 2::Y) (by rfl)
  simp only [ite_true,Bool.false_eq_true,ite_false] at h0 h2
  exact ⟨_,join (join (join h0 h1) h2) h3⟩

/-- A mixed C token is removed from the residual word while the D prefix is
    retained. The next separator is consumed and replaced by a single 2. -/
theorem cross (b : Nat) (V : List Bool) (s : CTail) (Y : List Sym)
    (h : Raw140ACWord.word V++T (ccarry s)++cword (next s)=S 3::Y) :
    Prepared (S 3::(U 2 b++Raw140ACWord.word V++cword s)) (U 4 (b+2)++S 2::Y) := by
  intro X
  have h0 := rotate (List.replicate b false++V) s X
  simp only [Raw140ACWord.word_append,Raw140ACWord.word_two,List.append_assoc] at h0
  have h0' : Reach base (boundary 2 true (S 4::X) (S 2::S 3::(U 2 b++Raw140ACWord.word V++cword s)))
      (boundary 1 false (S 4::X) (U 2 (b+2)++S 3::Y)) := by
    rw [←List.append_assoc (Raw140ACWord.word V) (T (ccarry s)),h] at h0
    simpa only [U,List.replicate_succ,List.cons_append,List.append_assoc] using h0
  exact Reach.trans h0' (collect b X Y)

#print axioms stepAny
#print axioms dropMany
#print axioms cross
end Raw140CDWord
