import SweepPumping

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- H081 literal 2, C1 unassigned. -/
def p : PartialMachine := fun
  | (0, false) => some (some ⟨true, true, 1⟩)
  | (0, true) => some (some ⟨false, true, 5⟩)
  | (1, false) => some (some ⟨true, true, 2⟩)
  | (1, true) => some (some ⟨false, false, 1⟩)
  | (2, false) => some (some ⟨false, true, 3⟩)
  | (2, true) => none
  | (3, false) => some (some ⟨false, true, 4⟩)
  | (3, true) => some (some ⟨false, true, 0⟩)
  | (4, false) => some (some ⟨true, false, 4⟩)
  | (4, true) => some (some ⟨false, false, 5⟩)
  | (5, false) => some (some ⟨false, false, 1⟩)
  | (5, true) => some (some ⟨true, false, 5⟩)
  | _ => none

abbrev B (L R : List Bool) : Z0 := ⟨1, false :: L, R⟩

theorem entry : run0 p 1 ⟨0, [], []⟩ = some (B [true] []) := rfl

theorem gap2 (L R : List Bool) :
    run0 p 5 (B L (false :: false :: true :: R)) =
      some (B (true :: L) (false :: false :: R)) := rfl

theorem gap1_pair (L R : List Bool) :
    run0 p 6 (B L (false :: true :: true :: true :: R)) =
      some (B (false :: true :: L) (false :: true :: R)) := rfl

theorem gap1_even_end (L R : List Bool) :
    run0 p 5 (B L (false :: true :: true :: false :: R)) =
      some (B (false :: false :: true :: L) (false :: R)) := rfl

theorem gap1_odd_inner (L R : List Bool) :
    run0 p 6 (B L (false :: true :: false :: true :: R)) =
      some (B (false :: true :: L) (false :: false :: R)) := rfl

theorem gap1_odd_end (L R : List Bool) :
    run0 p 4 (B L (false :: true :: false :: false :: R)) =
      some (B (true :: false :: false :: true :: L) R) := by rfl

theorem gap2_run (n : Nat) (L R : List Bool) :
    run0 p (5*n) (B L (false :: false :: List.replicate n true ++ R)) =
      some (B (List.replicate n true ++ L) (false :: false :: R)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (gap2 L (List.replicate n true ++ R)) (ih (true :: L))
    rw [Nat.mul_succ, Nat.add_comm (5*n) 5]
    change run0 p (5 + 5*n) (B L (false :: false :: true :: (List.replicate n true ++ R))) =
      some (B (List.replicate (n+1) true ++ L) (false :: false :: R))
    rw [List.replicate_succ', List.append_assoc]
    exact h

def pairs : Nat → List Bool
  | 0 => []
  | k+1 => false :: true :: pairs k

theorem pairs_snoc (k : Nat) : pairs (k+1) = pairs k ++ [false,true] := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pairs, List.cons_append] at *; rw [← ih]

theorem gap1_pairs (k : Nat) (L R : List Bool) :
    run0 p (6*k) (B L (false :: List.replicate (2*k+1) true ++ R)) =
      some (B (pairs k ++ L) (false :: true :: R)) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h := join0 (gap1_pair L (List.replicate (2*k) true ++ R)) (ih (false :: true :: L))
    rw [Nat.mul_succ, Nat.add_comm (6*k) 6]
    rw [show 2*(k+1)+1 = (2*k)+1+1+1 by omega]
    change run0 p (6+6*k) (B L (false :: true :: true :: true :: (List.replicate (2*k) true ++ R))) = _
    rw [pairs_snoc, List.append_assoc]
    exact h

theorem gap1_even_run (k : Nat) (L R : List Bool) :
    run0 p (6*k+5) (B L (false :: List.replicate (2*k+2) true ++ false :: R)) =
      some (B (false :: false :: true :: (pairs k ++ L)) (false :: R)) := by
  have h0 := gap1_pairs k L (true :: false :: R)
  have h1 := gap1_even_end (pairs k ++ L) R
  have h := join0 h0 h1
  rw [show 2*k+2 = (2*k+1)+1 by omega, List.replicate_succ']
  change run0 p (6*k+5) (B L (false :: ((List.replicate (2*k+1) true ++ [true]) ++ (false :: R)))) = _
  rw [List.append_assoc]
  exact h

theorem gap1_odd_inner_run (k m : Nat) (L R : List Bool) :
    run0 p (6*k+6+5*m)
      (B L (false :: (List.replicate (2*k+1) true ++ (false :: (List.replicate (m+1) true ++ R))))) =
      some (B (List.replicate m true ++ false :: true :: (pairs k ++ L)) (false :: false :: R)) := by
  have h0 := gap1_pairs k L (false :: List.replicate (m+1) true ++ R)
  have h1 := gap1_odd_inner (pairs k ++ L) (List.replicate m true ++ R)
  have h2 := gap2_run m (false :: true :: (pairs k ++ L)) R
  exact join0 (join0 h0 h1) h2

theorem gap1_odd_end_run (k : Nat) (L R : List Bool) :
    run0 p (6*k+4) (B L (false :: List.replicate (2*k+1) true ++ false :: false :: R)) =
      some (B (true :: false :: false :: true :: (pairs k ++ L)) R) := by
  exact join0 (gap1_pairs k L (false :: false :: R)) (gap1_odd_end (pairs k ++ L) R)

theorem reset_begin (L R : List Bool) :
    run0 p 7 (B L (false :: false :: false :: R)) =
      some ⟨5, L, false :: true :: true :: true :: R⟩ := rfl

theorem scanF (n : Nat) (L R : List Bool) :
    run0 p n ⟨5,List.replicate n true ++ L,R⟩ =
      some ⟨5,L,List.replicate n true ++ R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    change run0 p n ⟨5,List.replicate n true ++ L,true :: R⟩ = _
    rw [List.replicate_succ', List.append_assoc]
    exact ih (true :: R)

theorem scanB (n : Nat) (L R : List Bool) :
    run0 p n ⟨1,List.replicate n true ++ L,R⟩ =
      some ⟨1,L,List.replicate n false ++ R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    change run0 p n ⟨1,List.replicate n true ++ L,false :: R⟩ = _
    rw [List.replicate_succ', List.append_assoc]
    exact ih (false :: R)

theorem reset (i j : Nat) (L R : List Bool) :
    run0 p (8+i+j)
      (B (List.replicate i true ++ false :: (List.replicate j true ++ false :: L))
        (false :: false :: false :: R)) =
    some (B L (List.replicate (j+1) false ++ List.replicate i true ++
      [false,true,true,true] ++ R)) := by
  have h0 := reset_begin (List.replicate i true ++ false :: (List.replicate j true ++ false :: L)) R
  have h1 := scanF i (false :: (List.replicate j true ++ false :: L)) (false :: true :: true :: true :: R)
  have h2 : run0 p 1 ⟨5,false :: (List.replicate j true ++ false :: L),List.replicate i true ++ false :: true :: true :: true :: R⟩ =
    some ⟨1,List.replicate j true ++ false :: L,false :: (List.replicate i true ++ false :: true :: true :: true :: R)⟩ := rfl
  have h3 := scanB j (false :: L) (false :: (List.replicate i true ++ false :: true :: true :: true :: R))
  have h := join0 (join0 (join0 h0 h1) h2) h3
  rw [show 8+i+j=7+i+1+j by omega]
  rw [List.replicate_succ', List.append_assoc]
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

#print axioms entry
#print axioms gap2_run
#print axioms gap1_even_run
#print axioms gap1_odd_inner_run
#print axioms gap1_odd_end_run
#print axioms reset

end BB6Coverage.Agent47H081
