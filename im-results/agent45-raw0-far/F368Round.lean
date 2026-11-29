import F368PairSweep
namespace F368

-- A right-end return has no additional buffered data on the right.
-- Finite pair-aligned left tapes always admit one complete safe return.
-- The output need not be pair-aligned; Dpair0 may leave a single odd bit.

theorem pair_zero_blank : pairs [false] blank = blank := by
  funext i
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

theorem pairs_pad (xs : List Bool) (n : Nat) :
    pairs (xs ++ List.replicate n false) blank = pairs xs blank := by
  rw [pairs_append]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    change pre [false,false] (pairs (List.replicate n false) blank) = blank
    rw [ih]
    exact pair_zero_blank

def DReturn (xs : List Bool) : Prop :=
  ∀ r : Tape, ∃ (n : Nat) (l : Tape), 0 < n ∧
    run n (d (pairs xs blank) r) = some (a l r)

-- If a D move consumes a prefix, buffers output, and continues with
-- a shorter pair list, the recursive A return leaves that buffer intact;
-- Aemit then restores the emitted prefix, leaving the original right tail.
theorem DReturn_lift {xs ys : List Bool} {out : List Bool} {c : Nat}
    (h : ∀ r : Tape, run c (d (pairs xs blank) r) =
      some (d (pairs ys blank) (emit out r))) (hc : 0 < c)
    (ih : DReturn ys) : DReturn xs := by
  intro r
  obtain ⟨n,l,hn,hr⟩ := ih (emit out r)
  exact ⟨(c+n)+2*out.length, pairs out l, by omega,
    run_comp (run_comp (h r) hr) (Aemit out l r)⟩

theorem DReturn_short0 (xs : List Bool) (x : Bool) : DReturn (false::x::xs) := by
  intro r
  exact ⟨7,pairs [true,true] (cons x (pairs xs blank)),by decide,Dpair0 (pairs xs blank) r x⟩

theorem DReturn_nil : DReturn [] := by
  intro r
  refine ⟨7,pairs [true,true] (cons false blank),by decide,?_⟩
  have h := Dpair0 blank r false
  change run 7 (d (pairs ([false,false] : List Bool) blank) r) = _ at h
  rw [show ([false,false] : List Bool) = [] ++ List.replicate 2 false by rfl, pairs_pad] at h
  exact h

theorem DReturn_single (x : Bool) : DReturn [x] := by
  cases x with
  | false =>
    intro r
    have h := DReturn_nil r
    rw [pair_zero_blank]
    exact h
  | true =>
    apply DReturn_lift (ys := [true,true]) (out := [true]) (c := 12)
    · intro r
      have h := Dpair10 blank r false
      change run 12 (d (pairs ([true,false,false] : List Bool) blank) r) = _ at h
      rw [show ([true,false,false] : List Bool) = [true] ++ List.replicate 2 false by rfl,pairs_pad] at h
      exact h
    · decide
    · -- 11 with a padded zero emits 101, then the empty tape turns.
      apply DReturn_lift (ys := []) (out := [true,false,true]) (c := 10)
      · intro r
        have h := Dpair11 blank r false
        change run 10 (d (pairs ([true,true,false] : List Bool) blank) r) = _ at h
        rw [show ([true,true,false] : List Bool) = [true,true] ++ List.replicate 1 false by rfl,pairs_pad] at h
        exact h
      · decide
      · exact DReturn_nil

theorem DReturn_double (x y : Bool) : DReturn [x,y] := by
  cases x with
  | false => exact DReturn_short0 [] y
  | true =>
    cases y with
    | false =>
      -- 10 with padded zero has the same continuation as the singleton.
      intro r
      obtain ⟨n,l,hn,h⟩ := DReturn_single true r
      refine ⟨n,l,hn,?_⟩
      rw [show ([true,false] : List Bool) = [true] ++ List.replicate 1 false by rfl, pairs_pad]
      exact h
    | true =>
      apply DReturn_lift (ys := []) (out := [true,false,true]) (c := 10)
      · intro r
        have h := Dpair11 blank r false
        change run 10 (d (pairs ([true,true,false] : List Bool) blank) r) = _ at h
        rw [show ([true,true,false] : List Bool) = [true,true] ++ List.replicate 1 false by rfl,pairs_pad] at h
        exact h
      · decide
      · exact DReturn_nil

theorem DReturn_all (xs : List Bool) : DReturn xs := by
  cases xs with
  | nil => exact DReturn_nil
  | cons x xs =>
    cases xs with
    | nil => exact DReturn_single x
    | cons y xs =>
      cases xs with
      | nil => exact DReturn_double x y
      | cons z zs =>
        cases x with
        | false => exact DReturn_short0 (z::zs) y
        | true =>
          cases y with
          | false =>
            apply DReturn_lift (ys := true::(!z)::zs) (out := [true]) (c := 12)
            · intro r
              exact Dpair10 (pairs zs blank) r z
            · decide
            · exact DReturn_all (true::(!z)::zs)
          | true =>
            apply DReturn_lift (ys := zs) (out := [true,false,true]) (c := if z then 8 else 10)
            · intro r
              exact Dpair11 (pairs zs blank) r z
            · cases z <;> decide
            · exact DReturn_all zs
termination_by xs.length

-- Actual A-at-right-end configurations with finite pair data can always
-- make a positive-time return to A at the right end, without hitting D1.
theorem pair_aligned_round (xs : List Bool) : ∃ (n : Nat) (l : Tape),
    0 < n ∧ run n (a (pairs xs blank) blank) = some (a l blank) := by
  obtain ⟨n,l,hn,h⟩ := DReturn_all xs blank
  have hstart : run 4 (a (pairs xs blank) blank) = some (d (pairs xs blank) blank) := by
    have hzero : cons false blank = blank := by funext i; cases i <;> rfl
    have h := A00 (pairs xs blank) blank
    change run 4 (a (pairs xs blank) (cons false (cons false blank))) = some (d (pairs xs blank) (cons false blank)) at h
    simp only [hzero] at h
    exact h
  exact ⟨4+n,l,by omega,run_comp hstart h⟩

#print axioms DReturn_all
#print axioms pair_aligned_round
end F368
