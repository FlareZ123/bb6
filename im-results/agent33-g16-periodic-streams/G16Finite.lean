import G16Check

namespace G16

theorem top_nonempty (fuel p : Nat) (h : fuel > 0) : top fuel p ≠ [] := by
  cases fuel with
  | zero => omega
  | succ f => by_cases hp : p%2=0 <;> simp [top,hp]

theorem network_nonempty (s : Option Signal) (xs : List Nat) (hx : xs ≠ [])
    (h : ∀ p, (network s xs).2 = some p → ¬PowHit p) : (network s xs).1 ≠ [] := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | cons y ys => simp [network]
    | nil =>
      cases s with
      | none => simp [network]
      | some s =>
        cases s with
        | passive v => simp [network]
        | active u =>
          have hh := h (x+u) (by simp [network])
          have hp : x+u>0 := by
            by_cases h0 : x+u=0
            · exfalso; exact hh ⟨1,by simp [h0]⟩
            · omega
          exact top_nonempty (x+u) (x+u) hp

theorem network_two (s : Option Signal) (x y : Nat) (ys : List Nat)
    (h : ∀ p, (network s (x::y::ys)).2 = some p → ¬PowHit p) :
    ∃ a b bs, (network s (x::y::ys)).1 = a::b::bs := by
  cases ht : trans x s with
  | mk z o =>
    have hn : (network o (y::ys)).1 ≠ [] := network_nonempty o (y::ys) (by simp) (by
      intro p hp; apply h p; simpa [network,ht] using hp)
    cases he : (network o (y::ys)).1 with
    | nil => contradiction
    | cons b bs => exact ⟨z,b,bs,by simp [network,ht,he]⟩

/-- Source orbit, with zero at the initial common stack. -/
def orbit (xs : List Nat) : Nat → List Nat
  | 0 => xs
  | n+1 => orbit (step xs) n

theorem safe_source (n : Nat) (xs : List Nat) (htwo : ∃ x y ys, xs = x::y::ys)
    (hs : Safe xs (List.replicate n (some (.active 4)))) :
    ∀ k < n, ∀ p, topP (orbit xs k) = some p → ¬PowHit p := by
  induction n generalizing xs with
  | zero => intro k hk; omega
  | succ n ih =>
    obtain ⟨x,y,ys,rfl⟩ := htwo
    rw [List.replicate_succ] at hs
    change _ ∧ (∀ p, (network (some (.active 4)) (x::y::ys)).2 = some p → ¬PowHit p) ∧ _ at hs
    have h2 := network_two (some (.active 4)) x y ys hs.2.1
    rw [network_step] at hs h2
    intro k hk p hp
    cases k with
    | zero => exact hs.2.1 p hp
    | succ k => exact ih (step (x::y::ys)) h2 hs.2.2 k (by omega) p hp

theorem finite_nonhit (n repeatFuel topFuel fuel : Nat)
    (h : checkRWord repeatFuel topFuel fuel [9,10] (initialWord n) = true) :
    ∀ k < n, ∀ p, topP (orbit [9,10] k) = some p → ¬PowHit p := by
  have hs := checkRWord_sound repeatFuel topFuel fuel [9,10] (initialWord n) h
  rw [initialWord_dense] at hs
  exact safe_source n [9,10] ⟨9,10,[],rfl⟩ hs

end G16
