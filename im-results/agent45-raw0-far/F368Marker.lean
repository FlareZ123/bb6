import F368PairSweep
namespace F368

-- An exposed marker preceded by two a tokens is erased, independent of
-- the untouched tails (whereas the exposed ac pattern is fatal).
theorem Dmarker_erase (l r : Tape) :
    run 19 (d (pairs [true,true] (cons true l)) r) =
      some (a (pairs [true,true,true] l) r) := rfl

theorem Dmarker_fatal (l r : Tape) :
    run 4 (d (pairs [true] (cons true l)) r) = none := rfl

-- A sequence of pairs of regular G runs may precede a marker arbitrarily.
-- The marker is safely erased if its exposed prefix is aac.
def goodPrefix : List (Nat × Nat) → List Bool
  | [] => []
  | (k,j)::rest => goodData k ++ goodData j ++ goodPrefix rest

def goodPrefixOut : List (Nat × Nat) → List Bool
  | [] => []
  | (k,j)::rest => tripleOut k ++ goodData (j+1) ++ goodPrefixOut rest

def goodPrefixCost : List (Nat × Nat) → Nat
  | [] => 0
  | (k,j)::rest => (8*k + (12*(3*j+2)+20)) + goodPrefixCost rest

theorem DgoodPrefix (xs : List (Nat × Nat)) (l r : Tape) :
    run (goodPrefixCost xs) (d (pairs (goodPrefix xs) l) r) =
      some (d l (emit (goodPrefixOut xs) r)) := by
  induction xs generalizing l r with
  | nil => rfl
  | cons kj rest ih =>
    obtain ⟨k,j⟩ := kj
    simp only [goodPrefix,goodPrefixCost,goodPrefixOut]
    rw [pairs_append,emit_append]
    exact run_comp (DgoodPair k j (pairs (goodPrefix rest) l) r)
      (ih l (emit (tripleOut k ++ goodData (j+1)) r))

-- Whole D-to-A round with arbitrary regular prefix and exposed marker.
-- All regular prefixes are transformed and the marker removed, and the
-- right buffer is restored. No constraint is placed on the unread left tail.
theorem DgoodMarker (xs : List (Nat × Nat)) (l r : Tape) :
    run ((goodPrefixCost xs + 19) + 2*(goodPrefixOut xs).length)
      (d (pairs (goodPrefix xs) (pairs [true,true] (cons true l))) r) =
      some (a (pairs (goodPrefixOut xs) (pairs [true,true,true] l)) r) := by
  exact run_comp
    (run_comp (DgoodPrefix xs (pairs [true,true] (cons true l)) r)
      (Dmarker_erase l (emit (goodPrefixOut xs) r)))
    (Aemit (goodPrefixOut xs) (pairs [true,true,true] l) r)

#print axioms Dmarker_erase
#print axioms DgoodMarker
end F368
