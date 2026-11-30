import CarryStream

namespace Agent27.G16

/-! Exact causal factorization of an entire input word across a fixed
ordinary prefix and a dynamically expanding upper stack. No nonhalting
assumption is required for the local arithmetic model. The theorem
preserves every original top-event time, including a possible hit. -/

def LastPositive (s : List Nat) : Prop :=
  ∃ pre a, s = pre ++ [a] ∧ 0 < a

theorem lp_nil : ¬ LastPositive [] := by
  rintro ⟨pre,a,h,ha⟩
  have hh := congrArg List.length h
  simp at hh

theorem lp_single (a : Nat) (ha : 0<a) : LastPositive [a] :=
  ⟨[],a,rfl,ha⟩

theorem lp_single_pos (a : Nat) (h : LastPositive [a]) : 0<a := by
  rcases h with ⟨pre,b,h,hb⟩
  cases pre with
  | nil =>
    have he : a=b := by simpa using h
    omega
  | cons p ps =>
    have hh := congrArg List.length h
    simp at hh

theorem lp_cons (a : Nat) {s : List Nat} (h : LastPositive s) :
    LastPositive (a::s) := by
  rcases h with ⟨pre,b,h,hb⟩
  exact ⟨a::pre,b,by simp [h],hb⟩

theorem lp_tail (a b : Nat) (xs : List Nat)
    (h : LastPositive (a::b::xs)) : LastPositive (b::xs) := by
  rcases h with ⟨pre,c,h,hc⟩
  cases pre with
  | nil => simp at h
  | cons p ps =>
    exact ⟨ps,c,(List.cons.inj h).2,hc⟩

theorem lp_append (pre s : List Nat) (h : LastPositive s) :
    LastPositive (pre++s) := by
  induction pre with
  | nil => exact h
  | cons a pre ih => exact lp_cons a ih

theorem top_lastPositive (fuel p : Nat) (hf : 0<fuel) :
    LastPositive (top fuel p) := by
  induction fuel generalizing p with
  | zero => omega
  | succ fuel ih =>
    by_cases he : p%2=0
    · simp only [top,if_pos he]
      cases fuel with
      | zero => exact lp_single _ (by omega)
      | succ f => exact lp_cons _ (ih _ (by omega))
    · simp only [top,if_neg he]
      exact lp_cons _ (lp_single _ (by omega))

theorem carrySource_lp (r : Nat) (s : List Nat) (hs : LastPositive s) :
    LastPositive (carrySource r s) := by
  induction s generalizing r with
  | nil => exact False.elim (lp_nil hs)
  | cons a xs ih =>
    cases xs with
    | nil =>
      have ha := lp_single_pos a hs
      by_cases he : r%2=0
      · simp only [carrySource,if_pos he]
        exact lp_cons _ (top_lastPositive _ _ (by omega))
      · simp only [carrySource,if_neg he]
        exact lp_cons _ (lp_single _ (by omega))
    | cons b xs =>
      have ht := lp_tail a b xs hs
      by_cases he : r%2=0
      · simp only [carrySource,if_pos he]
        exact lp_cons _ (ih _ ht)
      · simp only [carrySource,if_neg he]
        cases xs with
        | nil =>
          have hb := lp_single_pos b ht
          exact lp_cons _ (lp_single _ (by omega))
        | cons c ys =>
          exact lp_cons _ (lp_cons _ (lp_tail b c ys ht))

theorem drive_lp (s : List Nat) (e : Signal) (hs : LastPositive s) :
    LastPositive (drive e s).1 := by
  cases s with
  | nil => exact False.elim (lp_nil hs)
  | cons a xs =>
    cases e with
    | quiet => exact hs
    | add n =>
      cases xs with
      | nil =>
        have ha := lp_single_pos a hs
        exact lp_single _ (by omega)
      | cons b ys => exact lp_cons _ (lp_tail a b ys hs)
    | carry c =>
      cases xs with
      | nil =>
        have ha := lp_single_pos a hs
        exact top_lastPositive _ _ (by omega)
      | cons b ys =>
        exact carrySource_lp _ _ (lp_tail a b ys hs)

def runDrive : List Nat → List Signal → List Nat × List (Option Nat)
  | s, [] => (s, [])
  | s, e::es =>
    let d := drive e s
    let r := runDrive d.1 es
    (r.1, d.2 :: r.2)

def runBlock : List Nat → List Signal → List Nat × List Signal
  | [], w => ([],w)
  | a::as, w =>
    let r := runOrd a w
    let z := runBlock as r.2
    (r.1::z.1,z.2)

theorem runDrive_cons (a : Nat) (s : List Nat) (w : List Signal)
    (hs : LastPositive s) :
    runDrive (a::s) w =
      ((runOrd a w).1 :: (runDrive s (runOrd a w).2).1,
        (runDrive s (runOrd a w).2).2) := by
  induction w generalizing a s with
  | nil => rfl
  | cons e es ih =>
    cases s with
    | nil => exact False.elim (lp_nil hs)
    | cons b xs =>
      have hp := drive_lp (b::xs) (ordinary a e).2 hs
      simp only [runDrive,drive_cons,runOrd]
      rw [ih _ _ hp]

theorem runDrive_prefix (pre s : List Nat) (w : List Signal)
    (hs : LastPositive s) :
    runDrive (pre++s) w =
      ((runBlock pre w).1 ++ (runDrive s (runBlock pre w).2).1,
        (runDrive s (runBlock pre w).2).2) := by
  induction pre generalizing w with
  | nil => rfl
  | cons a pre ih =>
    simp only [List.cons_append,runBlock]
    rw [runDrive_cons a (pre++s) w (lp_append pre s hs),
      ih (runOrd a w).2]
    rfl

theorem runDrive_trace (s : List Nat) (w : List Signal) :
    (runDrive s w).2 = traceTop s w := by
  induction w generalizing s with
  | nil => rfl
  | cons e es ih => simp [runDrive,traceTop,ih]

theorem traceTop_prefix (pre s : List Nat) (w : List Signal)
    (hs : LastPositive s) :
    traceTop (pre++s) w = traceTop s (runBlock pre w).2 := by
  rw [← runDrive_trace,runDrive_prefix pre s w hs]
  exact runDrive_trace _ _

end Agent27.G16

#print axioms Agent27.G16.runDrive_prefix
#print axioms Agent27.G16.traceTop_prefix
