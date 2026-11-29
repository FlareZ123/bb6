import Raw140DoubleCore
import Raw14042Counter
import Raw140Framed


namespace Raw140BLConversion
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140VariantTransfer Raw140Double
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] run boundary
set_option linter.unusedSimpArgs false

def BL (R : List Sym) : Prim := boundary 1 false [] R

theorem addOnes (m : Nat) (Y : List Sym) :
    Reach base (BL (U 1 m ++ S 2::S 2::Y)) (BL (U 1 (m+4) ++ Y)) := by
  have h0 := stepL base 1 2 true (S 0) (S 4) 1 [] (U 1 m ++ S 2::S 2::Y) (by rfl)
  have h1 := sweepR base 2 (S 1) (S 6) 3 m [S 4] (S 2::S 2::Y) (by rfl)
  have h2 := stepR base 2 3 true (S 2) (S 6) 7 (U 6 m ++ [S 4]) (S 2::Y) (by rfl)
  have h3 := stepR base 3 1 false (S 2) (S 3) 1 (U 6 (m+1) ++ [S 4]) Y (by rfl)
  have h4 := sweepL base 1 (S 6) (S 2) 3 (m+1) [S 4] (S 3::Y) (by rfl)
  have h5 := stepL base 1 1 true (S 4) (S 5) 5 [] (U 2 (m+1) ++ S 3::Y) (by rfl)
  have h6 := sweepR base 1 (S 2) (S 5) 3 (m+1) [S 5] (S 3::Y) (by rfl)
  have h7 := stepR base 1 3 false (S 3) (S 2) 1 (U 5 (m+2)) Y (by rfl)
  have h8 := sweepL base 3 (S 5) (S 4) 3 (m+2) [] (S 2::Y) (by rfl)
  have h9 := stepL base 3 0 true (S 0) (S 2) 3 [] (U 4 (m+2) ++ S 2::Y) (by rfl)
  have h10 := sweepR base 0 (S 4) (S 3) 3 (m+2) [S 2] (S 2::Y) (by rfl)
  have h11 := stepR base 0 4 false (S 2) (S 1) 3 (U 3 (m+2) ++ [S 2]) Y (by rfl)
  have h12 := sweepL base 4 (S 3) (S 1) 3 (m+2) [S 2] (S 1::Y) (by rfl)
  have h13 := stepL base 4 1 false (S 2) (S 1) 3 [] (U 1 (m+3) ++ Y) (by rfl)
  simp only [Szero,left_zero,ite_true,ite_false,Bool.false_eq_true] at h0 h2 h3 h5 h7 h9 h11 h13
  have h23 := join (by simpa only [U,List.replicate_succ,List.cons_append] using h2) h3
  have h67 : run base ((m+1)*3+1) (boundary 1 true [S 5] (U 2 (m+1) ++ S 3::Y)) = some (boundary 3 false (U 5 (m+2)) (S 2::Y)) := join (by simpa only [U,List.replicate_succ',List.replicate_append_replicate,List.singleton_append] using h6) h7
  have h1213 : run base ((m+2)*3+3) (boundary 4 false (U 3 (m+2) ++ [S 2]) (S 1::Y)) = some (boundary 1 false [] (S 1::(U 1 (m+3) ++ Y))) := join (by simpa only [U,List.replicate_succ',List.append_assoc,List.singleton_append] using h12) h13
  simp only [List.append_nil] at h8
  have h := join (join h0 h1) (join h23 (join h4 (join h5 (join h67 (join h8 (join h9 (join h10 (join h11 h1213))))))))
  exact ⟨_, by simpa only [BL,U,List.replicate_succ,List.cons_append] using h⟩

/-- Exhaust the leading even-length bank of twos without inspecting its suffix. -/
theorem convertTwos (k m : Nat) (Y : List Sym) :
    Reach base (BL (U 1 m ++ U 2 (2*k) ++ Y)) (BL (U 1 (m+4*k) ++ Y)) := by
  induction k generalizing m with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,U,List.replicate_zero,List.append_nil,List.nil_append] using Reach.refl base (BL (U 1 m ++ Y))
  | succ k ih =>
    have h := addOnes m (U 2 (2*k) ++ Y)
    have h' := Reach.trans h (by simpa only [List.append_assoc] using ih (m+4))
    simpa only [show 2*(k+1)=2*k+1+1 by omega,show m+4+4*k=m+4*(k+1) by omega,U,List.replicate_succ,List.cons_append,List.append_assoc] using h'

/-- The two siblings read their distinct hole assignments once, but have the
    same block-level exit. The right suffix and the outer left frame are arbitrary. -/
theorem enter43 (m : Nat) (Y : List Sym) :
    Reach M43 (BL (U 1 m ++ S 3::Y)) (boundary 1 true (S 4::(U 6 m++[S 4])) Y) := by
  have h0 := stepL base 1 2 true (S 0) (S 4) 1 [] (U 1 m ++ S 3::Y) (by rfl)
  have h1 := sweepR base 2 (S 1) (S 6) 3 m [S 4] (S 3::Y) (by rfl)
  have h2 := stepR M43 2 1 true (S 3) (S 4) 3 (U 6 m ++ [S 4]) Y (by rfl)
  simp only [Szero,left_zero,ite_true] at h0 h2
  exact Reach.trans (Reach.ext (fill_extends _ _) ⟨_,join h0 h1⟩) ⟨_,h2⟩

theorem enter74 (m : Nat) (Y : List Sym) :
    Reach M74 (BL (U 1 m ++ S 3::Y)) (boundary 1 true (S 4::(U 6 m++[S 4])) Y) := by
  have h0 := stepL base 1 2 true (S 0) (S 4) 1 [] (U 1 m ++ S 3::Y) (by rfl)
  have h1 := sweepR base 2 (S 1) (S 6) 3 m [S 4] (S 3::Y) (by rfl)
  have h2 := stepR M74 2 1 true (S 3) (S 4) 5 (U 6 m ++ [S 4]) Y (by rfl)
  simp only [Szero,left_zero,ite_true] at h0 h2
  exact Reach.trans (Reach.ext (fill_extends _ _) ⟨_,join h0 h1⟩) ⟨_,h2⟩

#print axioms addOnes
#print axioms convertTwos
#print axioms enter43
#print axioms enter74
end Raw140BLConversion

namespace Raw140CDConversion
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140VariantTransfer Raw140Double
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
attribute [local irreducible] run boundary

theorem forward42 (X : List Sym) (Y : List Sym) : Reach base (boundary 2 true ([S 4]++X) ([S 4,S 2]++Y)) (boundary 2 true ([S 4,S 5]++X) ([S 2]++Y)) := by
  refine ⟨19,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true true 7 19 ⟨2,true,[S 4],[S 4,S 2]⟩ ⟨2,true,[S 4,S 5],[S 2]⟩ X Y (by decide +kernel)

theorem forward62 (X : List Sym) (Y : List Sym) : Reach base (boundary 2 true ([S 4]++X) ([S 6,S 2]++Y)) (boundary 2 true ([S 4,S 4]++X) ([S 2]++Y)) := by
  refine ⟨7,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true true 3 7 ⟨2,true,[S 4],[S 6,S 2]⟩ ⟨2,true,[S 4,S 4],[S 2]⟩ X Y (by decide +kernel)

theorem lift2 (X : List Sym) (Y : List Sym) : Reach base (boundary 3 false ([S 6]++X) ([S 2]++Y)) (boundary 2 true ([S 4]++X) ([S 2]++Y)) := by
  refine ⟨5,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true true 3 5 ⟨3,false,[S 6],[S 2]⟩ ⟨2,true,[S 4],[S 2]⟩ X Y (by decide +kernel)

theorem dropPrepLocal (X : List Sym) (Y : List Sym) : Reach base (boundary 2 true ([S 4]++X) ([S 2,S 2]++Y)) (boundary 3 false ([S 5]++X) ([S 4,S 2]++Y)) := by
  refine ⟨23,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true true 7 23 ⟨2,true,[S 4],[S 2,S 2]⟩ ⟨3,false,[S 5],[S 4,S 2]⟩ X Y (by decide +kernel)

theorem crossEnter (X : List Sym) (Y : List Sym) : Reach base (boundary 2 true ([S 4]++X) ([S 2,S 3]++Y)) (boundary 4 true ([S 2,S 4]++X) ([S 3]++Y)) := by
  refine ⟨9,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true true 3 9 ⟨2,true,[S 4],[S 2,S 3]⟩ ⟨4,true,[S 2,S 4],[S 3]⟩ X Y (by decide +kernel)

theorem seedTail (X : List Sym) (Y : List Sym) : Reach base (boundary 3 false ([S 4]++X) ([S 4]++Y)) (boundary 3 false ([]++X) ([S 4,S 6]++Y)) := by
  refine ⟨15,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true true 5 15 ⟨3,false,[S 4],[S 4]⟩ ⟨3,false,[],[S 4,S 6]⟩ X Y (by decide +kernel)

theorem prep21 (X : List Sym) (Y : List Sym) : Reach base (boundary 2 true ([S 4]++X) ([S 2,S 1]++Y)) (boundary 3 false ([S 5]++X) ([S 0,S 5]++Y)) := by
  refine ⟨25,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true true 7 25 ⟨2,true,[S 4],[S 2,S 1]⟩ ⟨3,false,[S 5],[S 0,S 5]⟩ X Y (by decide +kernel)

theorem prep405 (X : List Sym) : Reach base (boundary 2 true ([S 4]++X) ([S 4,S 0,S 5])) (boundary 3 false ([S 5]++X) ([S 2,S 5,S 4,S 2])) := by
  refine ⟨61,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 21 61 ⟨2,true,[S 4],[S 4,S 0,S 5]⟩ ⟨3,false,[S 5],[S 2,S 5,S 4,S 2]⟩ X [] (by decide +kernel)

theorem prep2542 (X : List Sym) (Y : List Sym) : Reach base (boundary 2 true ([S 4]++X) ([S 2,S 5,S 4,S 2]++Y)) (boundary 3 false ([S 5]++X) ([S 4,S 4,S 6,S 2]++Y)) := by
  refine ⟨33,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true true 11 33 ⟨2,true,[S 4],[S 2,S 5,S 4,S 2]⟩ ⟨3,false,[S 5],[S 4,S 4,S 6,S 2]⟩ X Y (by decide +kernel)

theorem prep23242 (X : List Sym) : Reach base (boundary 2 true ([S 4]++X) ([S 2,S 3,S 2,S 4,S 2])) (boundary 3 false ([S 5]++X) ([S 4,S 4,S 4,S 2,S 2,S 1])) := by
  refine ⟨97,?_⟩
  simpa only [Raw140Framed.prim,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append,List.append_nil] using
    Raw140Framed.execute_sound base true false 33 97 ⟨2,true,[S 4],[S 2,S 3,S 2,S 4,S 2]⟩ ⟨3,false,[S 5],[S 4,S 4,S 4,S 2,S 2,S 1]⟩ X [] (by decide +kernel)

end Raw140CDConversion

namespace Raw140CDConversion
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140VariantTransfer Raw140Double
open Raw14042Counter (CTail cword ccarry next T B)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
attribute [local irreducible] run boundary

/-- A D sweep may stop at a suffix starting with 2, 4, or 6. This interface
    includes both the old mixed-word and the standard D-tail bounces. -/
def Start (Y : List Sym) : Prop := ∃ R, Y = S 2::R ∨ Y = S 4::R ∨ Y = S 6::R

theorem wordStart (W : List Bool) (Y : List Sym) (h : Start Y) : Start (word W++Y) := by
  cases W with
  | nil => exact h
  | cons b W => cases b <;> first | exact ⟨_,Or.inr (Or.inl rfl)⟩ | exact ⟨_,Or.inr (Or.inr rfl)⟩

theorem forwardAny (b : Bool) (X Y : List Sym) (h : Start Y) :
    Reach base (boundary 2 true (S 4::X) (word [b]++Y))
      (boundary 2 true (S 4::(if b then S 4 else S 5)::X) Y) := by
  rcases h with ⟨R,h|h|h⟩ <;> subst Y <;> cases b
  · exact forward42 X R
  · exact forward62 X R
  · exact ⟨_,forward4_4 X R⟩
  · exact ⟨_,forward6_4 X R⟩
  · exact ⟨_,forward4_6 X R⟩
  · exact ⟨_,forward6_6 X R⟩

theorem liftAny (X Y : List Sym) (h : Start Y) :
    Reach base (boundary 3 false (S 6::X) Y) (boundary 2 true (S 4::X) Y) := by
  rcases h with ⟨R,h|h|h⟩ <;> subst Y
  · exact lift2 X R
  · exact ⟨_,lift_4 X R⟩
  · exact ⟨_,lift_6 X R⟩

/-- A suffix transformation can be transported across an arbitrary mixed D prefix. -/
def Prepared (Y Z : List Sym) : Prop := ∀ X, Reach base (boundary 2 true (S 4::X) Y) (boundary 3 false (S 5::X) Z)

theorem bounceWith (W : List Bool) {Y Z : List Sym} (hs : Start Y) (h : Prepared Y Z) (X : List Sym) :
    Reach base (boundary 2 true (S 4::X) (word W++Y))
      (boundary 3 false (S 5::X) (word W++Z)) := by
  induction W generalizing X with
  | nil => exact h X
  | cons b W ih =>
    have h0 := forwardAny b X (word W++Y) (wordStart W Y hs)
    have h1 := ih ((if b then S 4 else S 5)::X)
    cases b
    · exact Reach.trans (Reach.trans h0 h1) ⟨_,reverse4 X (word W++Z)⟩
    · exact Reach.trans (Reach.trans h0 h1) ⟨_,reverse6 X (word W++Z)⟩

theorem stepWith (W : List Bool) {Y Z : List Sym} (hs : Start Y) (h : Prepared Y Z) (X : List Sym) :
    Reach base (boundary 3 false (S 6::X) (word W++Y))
      (boundary 3 false X (S 4::(word W++Z))) := by
  exact Reach.trans (Reach.trans (liftAny X _ (wordStart W Y hs)) (bounceWith W hs h X))
    ⟨_,stepL base 3 3 false (S 5) (S 4) 3 X (word W++Z) (by rfl)⟩

def D (k : Nat) (W : List Bool) (Y : List Sym) : Prim := boundary 3 false (U 6 k++[S 4]) (word W++Y)

theorem stepD (k : Nat) (W : List Bool) {Y Z : List Sym} (hs : Start Y) (h : Prepared Y Z) :
    Reach base (D (k+1) W Y) (D k (false::W) Z) := by
  exact stepWith W hs h (U 6 k++[S 4])

theorem shiftD (k : Nat) (W V : List Bool) (Y : List Sym) : D k (W++V) Y = D k W (word V++Y) := by
  simp only [D,word_append,List.append_assoc]

theorem dropStep (k : Nat) (W : List Bool) (Y : List Sym) :
    Reach base (D (k+1) W (S 2::S 2::Y)) (D k (false::W++[false]) (S 2::Y)) := by
  have h := stepD k W ⟨_,Or.inl rfl⟩ (fun X => dropPrepLocal X Y)
  rw [shiftD]
  exact h

/-- The initial BR pass consumes its leading 2-bank, establishing the
    first mixed D word while preserving the entire residual suffix. -/
theorem seedD (b : Nat) (X Y : List Sym) :
    Reach base (boundary 1 true (S 4::X) (U 2 (b+1)++S 3::Y))
      (boundary 3 false X (S 4::S 6::(U 4 b++S 2::Y))) := by
  have h0 := sweepR base 1 (S 2) (S 5) 3 (b+1) (S 4::X) (S 3::Y) (by rfl)
  have h1 := stepR base 1 3 false (S 3) (S 2) 1 (U 5 (b+1)++S 4::X) Y (by rfl)
  have h2 := sweepL base 3 (S 5) (S 4) 3 (b+1) (S 4::X) (S 2::Y) (by rfl)
  have h3 := seedTail X (U 4 b++S 2::Y)
  exact Reach.trans ⟨_,join h0 (join h1 h2)⟩ h3

/-- The 23 separator launches the verified C counter, rotates its tail,
    and converts all the leading twos in its payload in one D pass. -/
theorem crossRotate (b n : Nat) (s : CTail) (X : List Sym) :
    Reach base (boundary 2 true (S 4::X) (S 2::S 3::(U 2 b++T n++cword s)))
      (boundary 1 false (S 4::X) (U 2 (b+2)++T (n+ccarry s)++cword (next s))) := by
  have h0 := crossEnter X (U 2 b++T n++cword s)
  simp only [List.cons_append,List.nil_append] at h0
  have h1 := Raw14042Counter.scanTwo b (S 4::X) (T n++cword s)
  have h2 := Raw14042Counter.scanTrip n (U 6 b++S 4::X) (cword s)
  have h3 := Raw14042Counter.prep s (B n++U 6 b++S 4::X)
  have h4 := Raw14042Counter.backAll n b (S 4::X) s
  have h := Reach.trans (Reach.trans (Reach.trans (Reach.trans h0 (by simpa only [List.append_assoc] using h1)) h2) (by simpa only [List.append_assoc] using h3)) h4
  simpa only [U,List.replicate_succ,List.cons_append,List.append_assoc,rep_cons] using h

theorem collect (b : Nat) (X Y : List Sym) :
    Reach base (boundary 1 false (S 4::X) (U 2 (b+2)++S 3::Y))
      (boundary 3 false (S 5::X) (U 4 (b+2)++S 2::Y)) := by
  have h0 := stepL base 1 1 true (S 4) (S 5) 5 X (U 2 (b+2)++S 3::Y) (by rfl)
  have h1 := sweepR base 1 (S 2) (S 5) 3 (b+2) (S 5::X) (S 3::Y) (by rfl)
  have h2 := stepR base 1 3 false (S 3) (S 2) 1 (U 5 (b+2)++S 5::X) Y (by rfl)
  have h3 := sweepL base 3 (S 5) (S 4) 3 (b+2) (S 5::X) (S 2::Y) (by rfl)
  exact ⟨_,join (join (join h0 h1) h2) h3⟩

theorem crossTrip (b n : Nat) (s : CTail) :
    Prepared (S 2::S 3::(U 2 b++T (n+1)++cword s))
      (U 4 (b+2)++U 2 3++T (n+ccarry s)++cword (next s)) := by
  intro X
  have h0 := crossRotate b (n+1) s X
  have h1 := collect b X (S 2::S 2::(T (n+ccarry s)++cword (next s)))
  have h0' : Reach base (boundary 2 true (S 4::X) (S 2::S 3::(U 2 b++T (n+1)++cword s)))
      (boundary 1 false (S 4::X) (U 2 (b+2)++S 3::S 2::S 2::(T (n+ccarry s)++cword (next s)))) := by
    simpa only [show n+1+ccarry s=n+ccarry s+1 by omega,T,List.cons_append,List.append_assoc] using h0
  exact Reach.trans h0' (by simpa only [U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc] using h1)

/-- One full three-bank conversion consumes two 322 tokens and increments
    the C-tail counter, adding nine blocks to the converted mixed D word. -/
theorem crossPair (k n : Nat) (W : List Bool) (s : CTail) :
    Reach base (D (k+3) W (U 2 3++T (n+2)++cword s))
      (D k (false::false::false::(W++List.replicate 6 false)) (U 2 3++T (n+ccarry s)++cword (next s))) := by
  have h0 := dropStep (k+2) W (S 2::(T (n+2)++cword s))
  have h1 := dropStep (k+1) (false::W++[false]) (T (n+2)++cword s)
  have h2 := stepD k (false::(false::W++[false])++[false]) ⟨_,Or.inl rfl⟩ (crossTrip 2 n s)
  have h2' : Reach base (D (k+1) (false::(false::W++[false])++[false]) (S 2::(T (n+2)++cword s)))
      (D k (false::false::false::(W++List.replicate 6 false)) (U 2 3++T (n+ccarry s)++cword (next s))) := by
    rw [show (false::false::false::(W++List.replicate 6 false)) = (false::(false::(false::W++[false])++[false]))++List.replicate 4 false by simp [List.cons_append,List.append_assoc,List.replicate_succ]]
    rw [shiftD k _ (List.replicate 4 false),word_four]
    exact h2
  exact Reach.trans h0 (Reach.trans h1 h2')

#print axioms stepWith
#print axioms seedD
#print axioms crossTrip
#print axioms crossPair
end Raw140CDConversion

namespace Raw140CDConversion
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140VariantTransfer Raw140Double
open Raw14042Counter (CTail cword ccarry next T B)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
attribute [local irreducible] run boundary

/-- Normalize the terminal 3242 through the special last C rotation.
    Every following rule is independent of the size and contents of W. -/
theorem end3242 (k : Nat) (W : List Bool) :
    Reach base (D (k+3) W (U 2 3++cword .c3242))
      (D k (false::false::false::(W++List.replicate 5 false)) [S 2,S 2,S 1]) := by
  have h0 := dropStep (k+2) W (S 2::cword .c3242)
  have h1 := dropStep (k+1) (false::W++[false]) (cword .c3242)
  have h2 := stepD k (false::(false::W++[false])++[false]) ⟨_,Or.inl rfl⟩ prep23242
  have h2' : Reach base (D (k+1) (false::(false::W++[false])++[false]) (S 2::cword .c3242))
      (D k (false::false::false::(W++List.replicate 5 false)) [S 2,S 2,S 1]) := by
    rw [show (false::false::false::(W++List.replicate 5 false)) = (false::(false::(false::W++[false])++[false]))++List.replicate 3 false by simp [List.cons_append,List.append_assoc,List.replicate_succ]]
    rw [shiftD k _ (List.replicate 3 false),word_four]
    exact h2
  exact Reach.trans h0 (Reach.trans h1 h2')

theorem end221 (k : Nat) (W : List Bool) :
    Reach base (D (k+4) W [S 2,S 2,S 1])
      (D k (false::false::false::false::(W++List.replicate 2 false)) (tailWord .s62)) := by
  have h0 := dropStep (k+3) W [S 1]
  have h1 := stepD (k+2) (false::W++[false]) ⟨_,Or.inl rfl⟩ (fun X => prep21 X [])
  have h1' : Reach base (D (k+3) (false::W++[false]) [S 2,S 1])
      (D (k+2) (false::(false::W)) [S 4,S 0,S 5]) := by
    have e := shiftD (k+2) (false::false::W) [false] [S 0,S 5]
    exact e ▸ h1
  have h2 := stepD (k+1) (false::false::W) ⟨_,Or.inr (Or.inl rfl)⟩ prep405
  have h3 := stepD k (false::false::false::W) ⟨_,Or.inl rfl⟩ (fun X => prep2542 X [])
  have h3' : Reach base (D (k+1) (false::false::false::W) [S 2,S 5,S 4,S 2])
      (D k (false::false::false::false::(W++List.replicate 2 false)) (tailWord .s62)) := by
    rw [show (false::false::false::false::(W++List.replicate 2 false)) = (false::false::false::false::W)++List.replicate 2 false by simp [List.cons_append]]
    rw [shiftD k _ (List.replicate 2 false),word_four]
    exact h3
  exact Reach.trans h0 (Reach.trans h1' (Reach.trans h2 h3'))

def F (a b : Nat) : List Bool := List.replicate a false++true::List.replicate b false

theorem F_extend (a b m n : Nat) :
    List.replicate m false++F a b++List.replicate n false = F (m+a) (b+n) := by
  simp only [F,List.append_assoc,List.cons_append,List.replicate_append_replicate]
  rw [←List.append_assoc,List.replicate_append_replicate]

theorem pairF (k n a b : Nat) (s : CTail) :
    Reach base (D (k+3) (F a b) (U 2 3++T (n+2)++cword s))
      (D k (F (a+3) (b+6)) (U 2 3++T (n+ccarry s)++cword (next s))) := by
  have h := crossPair k n (F a b) s
  have e := F_extend a b 3 6
  rw [Nat.add_comm 3 a] at e
  rw [←e]
  exact h

theorem endF (k a b : Nat) :
    Reach base (D (k+7) (F a b) (U 2 3++cword .c3242))
      (D k (F (a+7) (b+7)) (tailWord .s62)) := by
  have h0 := end3242 (k+4) (F a b)
  have h1 := end221 k (F (a+3) (b+5))
  have e0 := F_extend a b 3 5
  have e1 := F_extend (a+3) (b+5) 4 2
  rw [Nat.add_comm 3 a] at e0
  rw [show 4+(a+3)=a+7 by omega,show b+5+2=b+7 by omega] at e1
  rw [←e1]
  have h0' : Reach base (D (k+7) (F a b) (U 2 3++cword .c3242))
      (D (k+4) (F (a+3) (b+5)) [S 2,S 2,S 1]) := by
    rw [←e0]
    exact h0
  exact Reach.trans h0' h1

/-- A complete, finite, source-level mixed C-to-D return for the
    first genuine blank-root configuration of both siblings. -/
def rootBL : Prim := Raw140BLConversion.BL (U 2 70++S 3::(U 2 20++T 9++cword .c31))
def rootBR : Prim := boundary 1 true (U 5 284) (S 6::(U 4 50++word (trips 20)++tailWord .s64))

theorem rootDbase : Reach base (boundary 1 true (S 4::(U 6 140++[S 4])) (U 2 20++T 9++cword .c31)) rootBR := by
  have h0 := seedD 19 (U 6 140++[S 4]) (S 2::S 2::(T 8++cword .c31))
  have h0' : Reach base (boundary 1 true (S 4::(U 6 140++[S 4])) (U 2 20++T 9++cword .c31))
      (D 140 (F 1 19) (U 2 3++T 8++cword .c31)) := by
    simp only [D,F,word_append,word_four,word,U,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append] at h0 ⊢
    exact h0
  have h1 := pairF 137 6 1 19 .c31
  have h2 := pairF 134 4 4 25 .c32
  have h3 := pairF 131 2 7 31 .c315
  have h4 := pairF 128 0 10 37 .c325
  have h5 := endF 121 13 43
  have h6 := dIter 121 [S 4] (F 20 50) .s62
  have h7 : Reach base (D 121 (F 20 50) (tailWord .s62))
      (boundary 3 false [S 4] (U 4 141++S 6::(U 4 50++word (trips 20)++tailWord .s64))) := by
    have ht : Raw140Double.turn 121 .s62 = (20,.s64) := rfl
    rw [ht] at h6
    simpa only [D,F,word_append,word_four,word,ite_true,List.append_assoc,List.cons_append,merge] using h6
  have h8 := dEndE 140 (U 4 50++word (trips 20)++tailWord .s64)
  have h9 := eEven 70 1 (S 6::(U 4 50++word (trips 20)++tailWord .s64))
  have h8' : Reach base (boundary 3 false [S 4] (U 4 141++S 6::(U 4 50++word (trips 20)++tailWord .s64))) (E 1 140 (S 6::(U 4 50++word (trips 20)++tailWord .s64))) := dEndE 140 _
  exact Reach.trans h0' (Reach.trans h1 (Reach.trans h2 (Reach.trans h3 (Reach.trans h4 (Reach.trans h5 (Reach.trans h7 (Reach.trans h8' h9)))))))

theorem rootBL43 : Reach M43 rootBL rootBR := by
  have h0 := Raw140BLConversion.convertTwos 35 0 (S 3::(U 2 20++T 9++cword .c31))
  have h1 := Raw140BLConversion.enter43 140 (U 2 20++T 9++cword .c31)
  exact Reach.trans (Reach.ext (fill_extends _ _) h0) (Reach.trans h1 (Reach.ext (fill_extends _ _) rootDbase))
theorem rootBL74 : Reach M74 rootBL rootBR := by
  have h0 := Raw140BLConversion.convertTwos 35 0 (S 3::(U 2 20++T 9++cword .c31))
  have h1 := Raw140BLConversion.enter74 140 (U 2 20++T 9++cword .c31)
  exact Reach.trans (Reach.ext (fill_extends _ _) h0) (Reach.trans h1 (Reach.ext (fill_extends _ _) rootDbase))

#print axioms rootDbase
#print axioms rootBL43
#print axioms rootBL74
end Raw140CDConversion
