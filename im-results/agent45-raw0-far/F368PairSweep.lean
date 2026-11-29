import F368Macro
namespace F368

/-! Pair-data notation, with the nearest physical cell first.
    Input bit x denotes the pair 0x.  An output bit x is buffered on the
    right as (!x)1, in reversed pair order.  The final A sweep converts
    the buffer back to pair data. -/
def pairs : List Bool → Tape → Tape
  | [],t => t
  | b::bs,t => pre [false,b] (pairs bs t)

def emit (xs : List Bool) (r : Tape) : Tape :=
  xs.foldl (fun t b => pre [!b,true] t) r

theorem pairs_append (xs ys : List Bool) (l : Tape) :
    pairs (xs++ys) l = pairs xs (pairs ys l) := by
  induction xs <;> simp [pairs, *]

theorem emit_append (xs ys : List Bool) (r : Tape) :
    emit (xs++ys) r = emit ys (emit xs r) := by simp [emit,List.foldl_append]

theorem Aemit (xs : List Bool) (l r : Tape) :
    run (2*xs.length) (a l (emit xs r)) = some (a (pairs xs l) r) := by
  induction xs generalizing l r with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons,Nat.mul_succ]
    rw [run_add]
    change (run (2*bs.length) (a l (emit bs (pre [!b,true] r)))).bind (run 2) = _
    rw [ih]
    cases b <;> rfl

-- 11x consumes three data bits and emits 101.
theorem Dpair11 (l r : Tape) (x : Bool) :
    run (if x then 8 else 10) (d (pairs [true,true,x] l) r) = some (d l (emit [true,false,true] r)) := by
  cases x <;> rfl

-- 10x consumes one net data bit, emits 1, and toggles x.
theorem Dpair10 (l r : Tape) (x : Bool) :
    run 12 (d (pairs [true,false,x] l) r) = some (d (pairs [true,!x] l) (emit [true] r)) := by
  cases x <;> rfl

-- 0x turns, introducing a possible parity defect x=1 at the boundary.
theorem Dpair0 (l r : Tape) (x : Bool) :
    run 7 (d (pairs [false,x] l) r) = some (a (pairs [true,true] (cons x l)) r) := by
  cases x <;> rfl

-- Carry through an arbitrarily long run of ones, with arbitrary unread tails.
theorem Dcarry_ones (n : Nat) (l r : Tape) :
    run (12*n) (d (pairs ([true,false] ++ List.replicate n true) l) r) =
      some (d (pairs [true,false] l) (emit (List.replicate n true) r)) := by
  induction n generalizing l r with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (12*n) 12,run_add]
    change (run 12 (d (pairs [true,false,true] (pairs (List.replicate n true) l)) r)).bind (run (12*n)) = _
    rw [Dpair10]
    change run (12*n) (d (pairs [true,false] (pairs (List.replicate n true) l)) (emit [true] r)) = _
    rw [← pairs_append,ih]
    rfl

-- The carry ends at the next zero-one token.
theorem Dcarry_end (l r : Tape) :
    run 20 (d (pairs [true,false] (pairs [false,true] l)) r) = some (d l (emit [true,true,false,true] r)) := rfl

theorem run_comp {n m : Nat} {c e f : Config} (h1 : run n c = some e) (h2 : run m e = some f) : run (n+m) c = some f := by
  rw [run_add,h1]
  exact h2

theorem Dcarry (n : Nat) (l r : Tape) :
    run (12*n+20) (d (pairs ([true,false] ++ List.replicate n true ++ [false,true]) l) r) =
      some (d l (emit (List.replicate n true ++ [true,true,false,true]) r)) := by
  have h := run_comp (Dcarry_ones n (pairs [false,true] l) r) (Dcarry_end l (emit (List.replicate n true) r))
  rw [← pairs_append, ← emit_append] at h
  exact h

def tripleOut (k : Nat) : List Bool := repeats [true,false,true] k

theorem replicate_three (k : Nat) : List.replicate (3*k) true = repeats [true,true,true] k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm (3*k) 3]
    simp only [List.replicate_succ,repeats,List.flatten_cons] at *
    -- replicate (3+3*k) reduces after rewriting addition in the other order
    rw [show 3+3*k = (3*k)+1+1+1 by omega]
    simp only [List.replicate_succ,List.cons_append]
    exact congrArg (fun xs => true::true::true::xs) ih

theorem Dtriples (k : Nat) (l r : Tape) :
    run (8*k) (d (pairs (repeats [true,true,true] k) l) r) = some (d l (emit (tripleOut k) r)) := by
  induction k generalizing l r with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm (8*k) 8]
    exact run_comp (Dpair11 (pairs (repeats [true,true,true] k) l) r true) (ih l (emit [true,false,true] r))

theorem replicate_append (x : Bool) (m n : Nat) :
    List.replicate (m+n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih]; rfl

-- A regular run is a^(3k+1)b in token notation a=01, b=0001.
def goodData (k : Nat) : List Bool := List.replicate (3*k+1) true ++ [false,true]

theorem goodData_split (k : Nat) : goodData k = repeats [true,true,true] k ++ [true,false,true] := by
  unfold goodData
  rw [replicate_append true (3*k) 1,replicate_three]
  simp [List.append_assoc]

theorem carryInput (j : Nat) : [true,false,true] ++ goodData j =
    [true,false] ++ List.replicate (3*j+2) true ++ [false,true] := by
  unfold goodData
  rw [show 3*j+2 = (3*j+1)+1 by omega,List.replicate_succ]
  rfl

theorem carryOutput (j : Nat) : List.replicate (3*j+2) true ++ [true,true,false,true] = goodData (j+1) := by
  unfold goodData
  rw [show 3*(j+1)+1 = (3*j+2)+2 by omega,replicate_append true (3*j+2) 2]
  simp [List.append_assoc]

-- Two arbitrary regular runs scan without consulting either unread tail.
-- Their emitted data consists of k short regular runs and one longer regular run.
theorem DgoodPair (k j : Nat) (l r : Tape) :
    run (8*k + (12*(3*j+2)+20)) (d (pairs (goodData k ++ goodData j) l) r) =
      some (d l (emit (tripleOut k ++ goodData (j+1)) r)) := by
  have h1 := Dtriples k (pairs ([true,false,true] ++ goodData j) l) r
  have h2 := Dcarry (3*j+2) l (emit (tripleOut k) r)
  rw [← carryInput,carryOutput] at h2
  have h := run_comp h1 h2
  rw [← pairs_append,← List.append_assoc,← goodData_split,← emit_append] at h
  exact h

#print axioms Aemit
#print axioms DgoodPair
end F368
