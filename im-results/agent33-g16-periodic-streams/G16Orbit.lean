import G16Repeat

namespace G16

def PowHit (p : Nat) : Prop := ∃ k : Nat, p+2 = 2^k

/-- Fast top expansion stops safely at the power-of-two case or fuel
    exhaustion. On a successful return it agrees with the source top. -/
def topSafe : Nat → Nat → Option (List Nat)
  | 0, _ => none
  | n+1, p =>
    if p=0 then none
    else if p%2=0 then (topSafe n (p/2-1)).map ((p/2+1)::·)
    else some [(p+1)/2+3,(p+1)/2]

theorem topSafe_sound (fuel p F : Nat) (xs : List Nat) (hf : p≤F)
    (h : topSafe fuel p = some xs) : top F p = xs ∧ xs ≠ [] ∧ ¬PowHit p := by
  induction fuel generalizing p F xs with
  | zero => simp [topSafe] at h
  | succ fuel ih =>
    by_cases hp : p=0
    · simp [topSafe,hp] at h
    · cases F with
      | zero => omega
      | succ F =>
        by_cases he : p%2=0
        · simp only [topSafe,ite_eq_right hp,ite_eq_left he] at h
          cases ht : topSafe fuel (p/2-1) with
          | none => simp [ht] at h
          | some ys =>
            simp [ht] at h
            subst xs
            have hs := ih (p/2-1) F ys (by omega) ht
            refine ⟨by simp [top,he,hs.1],by simp,?_⟩
            intro ⟨k,hk⟩
            cases k with
            | zero => simp at hk
            | succ k =>
              apply hs.2.2
              refine ⟨k,?_⟩
              rw [Nat.pow_succ] at hk
              omega
        · simp [topSafe,hp,he] at h
          subst xs
          refine ⟨by simp [top,he],by simp,?_⟩
          intro ⟨k,hk⟩
          cases k with
          | zero => simp at hk
          | succ k => rw [Nat.pow_succ] at hk; omega

/-- The checker will prove that every top observation is a nonhit and
    every intermediate suffix remains nonempty. -/
def Safe : List Nat → List (Option Signal) → Prop
  | xs, [] => xs ≠ []
  | xs, s::w => xs ≠ [] ∧
    (∀ p, (network s xs).2 = some p → ¬PowHit p) ∧
    Safe (network s xs).1 w

theorem safe_nonempty (xs : List Nat) (w : List (Option Signal)) (h : Safe xs w) : xs ≠ [] := by
  cases w with
  | nil => exact h
  | cons s w => exact h.1

/-- One internal run can be evaluated independently of the entire dynamic
    suffix above it. The suffix proof includes nonemptiness at each step. -/
theorem safe_cons (x : Nat) (xs : List Nat) (w : List (Option Signal))
    (h : Safe xs (block x w).2) : Safe (x::xs) w := by
  induction w generalizing x xs with
  | nil => simp [Safe]
  | cons s w ih =>
    cases ht : trans x s with
    | mk y o =>
      have hn := safe_nonempty xs (block x (s::w)).2 h
      cases xs with
      | nil => contradiction
      | cons a as =>
        simp only [block,ht,Prod.snd] at h
        change Safe (a::as) (o::(block y w).2) at h
        have hr : Safe (network o (a::as)).1 (block y w).2 := h.2.2
        have hi := ih y (network o (a::as)).1 hr
        simp only [Safe,network,ht,Prod.fst,Prod.snd]
        -- network's recursive result is shared by both coordinates.
        cases he : network o (a::as) with
        | mk ys p =>
          change (x::a::as ≠ []) ∧ (∀ q, p=some q → ¬PowHit q) ∧ Safe (y::ys) w
          exact ⟨by simp,by intro q hq; exact h.2.1 q (by rw [he]; exact hq),by simpa [he] using hi⟩

/-- No active signal can produce a top event or alter singleton length. -/
theorem safe_passive (x : Nat) (w : List (Option Signal))
    (h : ∀ s ∈ w, active s = false) : Safe [x] w := by
  induction w generalizing x with
  | nil => simp [Safe]
  | cons s w ih =>
    have hs := h s (by simp)
    have hw : ∀ t ∈ w, active t = false := by intro t ht; exact h t (by simp [ht])
    cases s with
    | none => simp [Safe,network,ih _ hw]
    | some s =>
      cases s with
      | active u => simp [active] at hs
      | passive v => simp [Safe,network,ih _ hw]

/-- A passive prefix changes the top run by exactly its passive mass, then
    the active event is expanded through the verified topSafe result. -/
theorem safe_top (x u fuel : Nat) (pre post : List (Option Signal)) (ys : List Nat)
    (hpre : ∀ s ∈ pre, active s = false)
    (hys : topSafe fuel (x+(pre.map passiveMass).sum+u) = some ys)
    (hpost : Safe ys post) : Safe [x] (pre ++ some (.active u)::post) := by
  induction pre generalizing x with
  | nil =>
    have hs := topSafe_sound fuel (x+u) (x+u) ys (by omega) (by simpa using hys)
    simp only [List.nil_append,Safe,network,Prod.fst,Prod.snd]
    refine ⟨by simp,?_,?_⟩
    · intro p hp; simp at hp; subst p; exact hs.2.2
    · rw [hs.1]; exact hpost
  | cons s pre ih =>
    have hs := hpre s (by simp)
    have ht : ∀ t ∈ pre, active t = false := by intro t hm; exact hpre t (by simp [hm])
    cases s with
    | none =>
      have hi := ih x ht (by simpa [passiveMass] using hys)
      simp [Safe,network,hi]
    | some s =>
      cases s with
      | active u => simp [active] at hs
      | passive v =>
        have hi := ih (x+v) ht (by simpa [passiveMass,Nat.add_assoc] using hys)
        simp [Safe,network,hi]

end G16
