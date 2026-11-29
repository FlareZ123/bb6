import F368Marker
namespace F368

/-- The exposed marker may be preceded by arbitrarily many triple-a blocks.
    This does not require any regularity of the unread left or right tails. -/
theorem DtripleMarker (k : Nat) (l r : Tape) :
    run ((8*k+19)+2*(tripleOut k).length)
      (d (pairs (repeats [true,true,true] k) (pairs [true,true] (cons true l))) r) =
      some (a (pairs (tripleOut k) (pairs [true,true,true] l)) r) := by
  exact run_comp (run_comp
    (Dtriples k (pairs [true,true] (cons true l)) r)
    (Dmarker_erase l (emit (tripleOut k) r)))
    (Aemit (tripleOut k) (pairs [true,true,true] l) r)

/-- All even regular prefixes followed by a^(3k+2)c can safely erase
    their marker in one return, with explicit transformed output. -/
theorem DgoodTripleMarker (xs : List (Nat × Nat)) (k : Nat) (l r : Tape) :
    run ((goodPrefixCost xs+((8*k+19)+2*(tripleOut k).length))+2*(goodPrefixOut xs).length)
      (d (pairs (goodPrefix xs) (pairs (repeats [true,true,true] k) (pairs [true,true] (cons true l)))) r) =
      some (a (pairs (goodPrefixOut xs) (pairs (tripleOut k) (pairs [true,true,true] l))) r) := by
  exact run_comp (run_comp
    (DgoodPrefix xs (pairs (repeats [true,true,true] k) (pairs [true,true] (cons true l))) r)
    (DtripleMarker k l (emit (goodPrefixOut xs) r)))
    (Aemit (goodPrefixOut xs) (pairs (tripleOut k) (pairs [true,true,true] l)) r)

-- If the exposed a-run has length 3k+1 instead, the same triple
-- prefix is consumed before the machine hits the fatal ac pattern.
theorem DtripleMarkerFatal (k : Nat) (l r : Tape) :
    run (8*k+4) (d (pairs (repeats [true,true,true] k) (pairs [true] (cons true l))) r) = none := by
  rw [run_add,Dtriples]
  exact Dmarker_fatal l (emit (tripleOut k) r)

#print axioms DgoodTripleMarker
#print axioms DtripleMarkerFatal
end F368
