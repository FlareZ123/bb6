import F368RunScan
namespace F368

/--
A general run-pair carry law. The first run has length 3k+1, but the
second run is completely arbitrary: it need not be 1 modulo 3. The
first run leaves the carry 101; DRunCarry absorbs that carry into the
second run and increases its length by three.
-/
theorem DRunPairAny (k n : Nat) (l r : Tape) :
    run (8*k + (12*(n+1)+20))
      (d (pairs (goodData k ++ runData n) l) r) =
      some (d l (emit (tripleOut k ++ runData (n+3)) r)) := by
  have h := run_comp
    (Dtriples k (pairs [true,false,true] (pairs (runData n) l)) r)
    (DRunCarry n l (emit (tripleOut k) r))
  simpa [goodData_split, pairs_append, emit_append, List.append_assoc] using h

/--
A finite prefix can be consumed in pairs whenever the first run of
each pair is 1 modulo 3. The second run of each pair is unrestricted.
This is the reusable arithmetic interface for marker-front proofs.
-/
def RunPairPrefix : List (Nat × Nat) → List Nat
  | [] => []
  | (k,n)::xs => (3*k+1)::n::RunPairPrefix xs

def RunPairPrefixOut : List (Nat × Nat) → List Nat
  | [] => []
  | (k,n)::xs => List.replicate k 1 ++ (n+3)::RunPairPrefixOut xs

def RunPairPrefixCost : List (Nat × Nat) → Nat
  | [] => 0
  | (k,n)::xs => (8*k + (12*(n+1)+20)) + RunPairPrefixCost xs

theorem DRunPairPrefix (xs : List (Nat × Nat)) (l r : Tape) :
    run (RunPairPrefixCost xs)
      (d (pairs (runWords (RunPairPrefix xs)) l) r) =
      some (d l (emit (runWords (RunPairPrefixOut xs)) r)) := by
  induction xs generalizing l r with
  | nil => rfl
  | cons kn xs ih =>
    obtain ⟨k,n⟩ := kn
    simp only [RunPairPrefix,RunPairPrefixOut,RunPairPrefixCost]
    rw [runWords_append]
    have h1 := DRunPairAny k n (pairs (runWords (RunPairPrefix xs)) l) r
    have h2 := ih l (emit (runWords (List.replicate k 1 ++ [n+3])) r)
    have h := run_comp h1 h2
    simpa [runWords_append, runWords_ones, emit_append, List.append_assoc] using h

#print axioms DRunPairAny
#print axioms DRunPairPrefix
end F368
