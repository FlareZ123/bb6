import Raw140Framed
import Raw140VariantTransfer
import Raw140DoubleCore

namespace Raw140SiblingBSeed
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140VariantTransfer Raw140Double
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] boundary run

/-- The right-hand B-counter consists of (644)^n followed by one of six tails. -/
def counter (n : Nat) (s : Tail) : List Sym := word (trips n) ++ tailWord s

theorem counter_succ (n : Nat) (s : Tail) :
    counter (n+1) s = S 6::S 4::S 4::counter n s := rfl

theorem counter_head (n : Nat) (s : Tail) : ∃ Y, counter n s = S 6::Y := by
  cases n <;> cases s <;> exact ⟨_,rfl⟩

-- Every finite certificate below forbids crossing either arbitrary frame.
private theorem raw31 (X Y : List Sym) :
    run M31 13 (boundary 1 true (S 5::X) (S 6::S 4::S 4::Y)) =
      some (boundary 0 true (S 3::S 3::S 3::S 5::X) Y) :=
  Raw140Framed.execute_sound M31 true true 5 13
    ⟨1,true,[S 5],[S 6,S 4,S 4]⟩ ⟨0,true,[S 3,S 3,S 3,S 5],[]⟩ X Y (by decide +kernel)

private theorem raw46 (X Y : List Sym) :
    run M46 15 (boundary 1 true (S 5::X) (S 6::S 4::S 4::Y)) =
      some (boundary 0 true (S 3::S 3::S 3::S 5::X) Y) :=
  Raw140Framed.execute_sound M46 true true 5 15
    ⟨1,true,[S 5],[S 6,S 4,S 4]⟩ ⟨0,true,[S 3,S 3,S 3,S 5],[]⟩ X Y (by decide +kernel)

private theorem raw85 (X Y : List Sym) :
    run M85 9 (boundary 1 true (S 5::X) (S 6::S 4::S 4::Y)) =
      some (boundary 0 true (S 3::S 3::S 5::S 5::X) Y) :=
  Raw140Framed.execute_sound M85 true true 3 9
    ⟨1,true,[S 5],[S 6,S 4,S 4]⟩ ⟨0,true,[S 3,S 3,S 5,S 5],[]⟩ X Y (by decide +kernel)

private theorem raw35 (X Y : List Sym) :
    Reach M35 (boundary 1 true X (S 6::S 4::S 4::Y))
      (boundary 2 true (S 4::S 1::X) (S 4::Y)) :=
  ⟨_,Raw140Framed.execute_sound M35 true true 4 10
    ⟨1,true,[],[S 6,S 4,S 4]⟩ ⟨2,true,[S 4,S 1],[S 4]⟩ X Y (by decide +kernel)⟩

private theorem end35 (X Y : List Sym) :
    Reach base (boundary 3 false (S 5::S 1::X) (S 4::Y))
      (boundary 0 true (S 3::S 3::S 3::X) Y) :=
  ⟨_,Raw140Framed.execute_sound base true true 4 12
    ⟨3,false,[S 5,S 1],[S 4]⟩ ⟨0,true,[S 3,S 3,S 3],[]⟩ X Y (by decide +kernel)⟩

private theorem raw41 (X Y : List Sym) :
    Reach M41 (boundary 1 true (S 5::X) (S 6::S 4::S 4::S 6::Y))
      (boundary 0 true (S 3::S 3::X) (S 6::S 6::S 6::Y)) :=
  ⟨_,Raw140Framed.execute_sound M41 true true 19 49
    ⟨1,true,[S 5],[S 6,S 4,S 4,S 6]⟩ ⟨0,true,[S 3,S 3],[S 6,S 6,S 6]⟩ X Y (by decide +kernel)⟩

private theorem seed41 (X Y : List Sym) :
    Reach base (boundary 0 true (S 3::S 3::S 5::X) (S 6::S 6::S 6::Y))
      (boundary 2 true (S 4::S 5::S 1::S 3::S 3::X) (S 6::Y)) :=
  ⟨_,Raw140Framed.execute_sound base true true 20 64
    ⟨0,true,[S 3,S 3,S 5],[S 6,S 6,S 6]⟩ ⟨2,true,[S 4,S 5,S 1,S 3,S 3],[S 6]⟩ X Y (by decide +kernel)⟩

private theorem end41 (X Y : List Sym) :
    Reach base (boundary 3 false (S 5::S 5::S 1::X) Y)
      (boundary 0 true (S 3::S 3::S 3::X) Y) :=
  ⟨_,Raw140Framed.execute_sound base true true 5 15
    ⟨3,false,[S 5,S 5,S 1],[]⟩ ⟨0,true,[S 3,S 3,S 3],[]⟩ X Y (by decide +kernel)⟩

private theorem raw45 (X Y : List Sym) :
    Reach M45 (boundary 1 true X (S 6::S 4::S 4::Y))
      (boundary 0 true (S 3::X) (S 6::S 4::Y)) :=
  ⟨_,Raw140Framed.execute_sound M45 true true 3 9
    ⟨1,true,[],[S 6,S 4,S 4]⟩ ⟨0,true,[S 3],[S 6,S 4]⟩ X Y (by decide +kernel)⟩

private theorem drop45 (X Y : List Sym) :
    Reach base (boundary 0 true (S 3::S 5::X) (S 6::S 4::S 6::S 4::S 4::Y))
      (boundary 0 true (S 3::S 3::S 3::X) (S 6::S 6::S 4::S 4::Y)) :=
  ⟨_,Raw140Framed.execute_sound base true true 15 47
    ⟨0,true,[S 3,S 5],[S 6,S 4,S 6,S 4,S 4]⟩ ⟨0,true,[S 3,S 3,S 3],[S 6,S 6,S 4,S 4]⟩ X Y (by decide +kernel)⟩

private theorem seed45 (X Y : List Sym) :
    Reach base (boundary 0 true (S 3::S 3::S 3::S 5::X) (S 6::S 6::S 4::S 4::Y))
      (boundary 2 true (S 4::S 5::S 1::S 3::S 3::S 3::X) (S 4::S 4::Y)) :=
  ⟨_,Raw140Framed.execute_sound base true true 26 86
    ⟨0,true,[S 3,S 3,S 3,S 5],[S 6,S 6,S 4,S 4]⟩ ⟨2,true,[S 4,S 5,S 1,S 3,S 3,S 3],[S 4,S 4]⟩ X Y (by decide +kernel)⟩

private theorem end45 (X Y : List Sym) :
    Reach base (boundary 3 false (S 5::S 5::S 1::X) (S 4::S 4::Y))
      (boundary 0 true (S 3::S 3::S 3::S 3::S 3::X) Y) :=
  ⟨_,Raw140Framed.execute_sound base true true 7 21
    ⟨3,false,[S 5,S 5,S 1],[S 4,S 4]⟩ ⟨0,true,[S 3,S 3,S 3,S 3,S 3],[]⟩ X Y (by decide +kernel)⟩

/-- The two siblings have identical endpoints and a constant two-step offset. -/
theorem start31 (X : List Sym) (n : Nat) (s : Tail) :
    run M31 13 (boundary 1 true (S 5::X) (counter (n+1) s)) =
      some (boundary 0 true (S 3::S 3::S 3::S 5::X) (counter n s)) := raw31 X _

theorem start46 (X : List Sym) (n : Nat) (s : Tail) :
    run M46 15 (boundary 1 true (S 5::X) (counter (n+1) s)) =
      some (boundary 0 true (S 3::S 3::S 3::S 5::X) (counter n s)) := raw46 X _

theorem start85 (X : List Sym) (n : Nat) (s : Tail) :
    run M85 9 (boundary 1 true (S 5::X) (counter (n+1) s)) =
      some (boundary 0 true (S 3::S 3::S 5::S 5::X) (counter n s)) := raw85 X _

/-- The 35 seed consumes a token, rotates the B tail and adds three 3-blocks.
    The entire arbitrarily long middle word is covered by `bounce`. -/
theorem start35 (X : List Sym) (n : Nat) (s : Tail) :
    Reach M35 (boundary 1 true X (counter (n+1) s))
      (boundary 0 true (S 3::S 3::S 3::X) (counter (n+carry s) (rho s))) := by
  have h0 := raw35 X (counter n s)
  have h1 := bounce (false::trips n) s (S 1::X)
  have h2 := end35 X (counter (n+carry s) (rho s))
  simp only [word,ite_false,Bool.false_eq_true,List.cons_append,←word_append,←trips_add, counter] at h1
  exact Reach.trans h0 (Reach.trans (Reach.ext (fill_extends _ _) h1) (Reach.ext (fill_extends _ _) h2))

/-- Sibling 41 enters the common K bank with two fewer 5-blocks. -/
theorem start41 (X : List Sym) (n : Nat) (s : Tail) :
    Reach M41 (boundary 1 true (S 5::S 5::X) (counter (n+1) s))
      (boundary 0 true (S 3::S 3::S 3::S 3::S 3::X) (counter (n+carry s) (rho s))) := by
  obtain ⟨Y,hY⟩ := counter_head n s
  have h0 := raw41 (S 5::X) Y
  have h1 := seed41 X Y
  have h2 := bounce (trips n) s (S 5::S 1::S 3::S 3::X)
  have h3 := end41 (S 3::S 3::X) (counter (n+carry s) (rho s))
  rw [←hY] at h0 h1
  -- The first two leading 6s precede the unchanged counter.
  simp only [←word_append,←trips_add,counter] at h2
  exact Reach.trans h0 (Reach.trans (Reach.ext (fill_extends _ _) h1)
    (Reach.trans (Reach.ext (fill_extends _ _) h2) (Reach.ext (fill_extends _ _) h3)))

/-- Sibling 45 consumes two tokens, rotates the tail and adds eight 3-blocks. -/
theorem start45 (X : List Sym) (n : Nat) (s : Tail) :
    Reach M45 (boundary 1 true (S 5::S 5::X) (counter (n+2) s))
      (boundary 0 true (S 3::S 3::S 3::S 3::S 3::S 3::S 3::S 3::X)
        (counter (n+carry s) (rho s))) := by
  have h0 := raw45 (S 5::S 5::X) (counter (n+1) s)
  have h1 := drop45 (S 5::X) (counter n s)
  have h2 := seed45 X (counter n s)
  have h3 := bounce (false::false::trips n) s (S 5::S 1::S 3::S 3::S 3::X)
  have h4 := end45 (S 3::S 3::S 3::X) (counter (n+carry s) (rho s))
  simp only [word,ite_false,Bool.false_eq_true,List.cons_append,←word_append,←trips_add,counter] at h3
  exact Reach.trans h0 (Reach.trans (Reach.ext (fill_extends _ _) h1)
    (Reach.trans (Reach.ext (fill_extends _ _) h2)
      (Reach.trans (Reach.ext (fill_extends _ _) h3) (Reach.ext (fill_extends _ _) h4))))

#print axioms start31
#print axioms start35
#print axioms start41
#print axioms start45
#print axioms start46
#print axioms start85
end Raw140SiblingBSeed
