import Lean

set_option maxHeartbeats 0
namespace BB6.Agent3ExcursionCounter

structure BConfig where
  leftEntry : Bool
  state : Nat
  left : List Nat
  right : List Nat
  deriving Repr, DecidableEq

-- R enters a word from its right boundary (head is on the left of the cut).
-- L enters from the left boundary (head is on the right of the cut).
def R (q : Nat) (l r : List Nat) : BConfig := ⟨false,q,l,r⟩
def L (q : Nat) (l r : List Nat) : BConfig := ⟨true,q,l,r⟩

/-- Local rules, to be interpreted by the original machine semantics. Left
    stack is nearest-first, right stack is left-to-right. The local rules
    inspect one or two blocks; their other stack arguments are arbitrary. -/
inductive Path : BConfig → BConfig → Prop where
  | trans {a b c} : Path a b → Path b c → Path a c
  | rd3 (l r) : Path (R 3 (3::l) r) (L 2 (3::l) r)
  | rd22 (l r) : Path (R 3 (2::2::l) r) (L 1 (1::2::l) r)
  | rd32 (l r) : Path (R 3 (2::3::l) r) (L 1 (1::3::l) r)
  | rd1 (l r) : Path (R 3 (1::l) r) (R 3 l (0::r))
  | ra2 (l r) : Path (R 0 (2::l) r) (R 0 l (0::r))
  | re1 (l r) : Path (R 4 (1::l) r) (L 2 (3::l) r)
  | lb0 (l r) : Path (L 1 l (0::r)) (R 4 l (2::r))
  | lb1 (l r) : Path (L 1 l (1::r)) (R 3 l (1::r))
  | lb2 (l r) : Path (L 1 l (2::r)) (L 1 (1::l) r)
  | lb3 (l r) : Path (L 1 l (3::r)) (R 3 l (3::r))
  | lc0 (l r) : Path (L 2 l (0::r)) (R 3 l (1::r))
  | lc1 (l r) : Path (L 2 l (1::r)) (L 2 (2::l) r)
  | lc2 (l r) : Path (L 2 l (2::r)) (R 3 l (3::r))
  | lc3 (l r) : Path (L 2 l (3::r)) (R 0 l (2::r))
  | ra13 (l r) : Path (R 0 (3::1::l) r) (L 2 (2::3::l) r)
  | ra23 (l r) : Path (R 0 (3::2::l) r) (L 1 (1::2::l) r)
  | ra33 (l r) : Path (R 0 (3::3::l) r) (L 1 (1::3::l) r)
  | blank : Path (L 0 [] []) (L 2 [3] [])
  | grow (l) : Path (L 2 l []) (R 3 l [1])

infixr:55 " ~> " => Path

def fill (b : Nat) : Nat → List Nat → List Nat
  | 0, xs => xs
  | n+1, xs => b :: fill b n xs

@[simp] theorem fill_zero (b : Nat) (xs : List Nat) : fill b 0 xs = xs := rfl
@[simp] theorem fill_succ (b n : Nat) (xs : List Nat) : fill b (n+1) xs = b :: fill b n xs := rfl

def canon (n : Nat) (l : List Nat) := fill 2 n (3::l)

structure Bank (N : Nat) : Prop where
  dz : ∀ j l r, j+1 ≤ N → R 3 (fill 1 j (3::l)) r ~> L 2 (canon j l) r
  ds : ∀ m j l r, m+j+2 ≤ N →
    R 3 (fill 1 j (canon (m+1) l)) r ~> L 1 (fill 1 (j+1) (canon m l)) r
  a1 : ∀ k l r, k+2 ≤ N → R 0 (fill 2 k (3::1::l)) r ~> L 2 (canon (k+1) l) r
  ag : ∀ k b l r, b=2 ∨ b=3 → k+2 ≤ N →
    R 0 (fill 2 k (3::b::l)) r ~> L 1 (fill 1 (k+1) (b::l)) r

/-- A complete finite D-cycle with an outer restart block 1 or 3. -/
theorem cycle_aux {N} (B : Bank N) (m j : Nat) (l r : List Nat) (b : Nat)
    (hb : b=1 ∨ b=3) (hn : m+j+1 ≤ N) :
    R 3 (fill 1 j (canon m l)) (b::r) ~> L 2 (canon (m+j) l) (b::r) := by
  induction m generalizing j with
  | zero => simpa [canon] using B.dz j l (b::r) (by omega)
  | succ m ih =>
    have h₁ := B.ds m j l (b::r) (by omega)
    have h₂ : L 1 (fill 1 (j+1) (canon m l)) (b::r) ~>
        R 3 (fill 1 (j+1) (canon m l)) (b::r) := by
      rcases hb with rfl|rfl
      · exact Path.lb1 _ _
      · exact Path.lb3 _ _
    have h₃ := ih (j+1) (by omega)
    have e : m+(j+1) = m+1+j := by omega
    rw [e] at h₃
    exact h₁.trans (h₂.trans h₃)

theorem cycle {N} (B : Bank N) (m : Nat) (l r : List Nat) (b : Nat)
    (hb : b=1 ∨ b=3) (hn : m+1 ≤ N) :
    R 3 (canon m l) (b::r) ~> L 2 (canon m l) (b::r) := by
  simpa using cycle_aux B m 0 l r b hb (by omega)

/-- Recovery from a sentinel 3. The prefix ends in b=2 or 3 followed by
    r ones; the sentinel is followed by s twos and the outer block is 2. -/
theorem recover {N} (B : Bank N) (r s b : Nat) (l tail : List Nat)
    (hb : b=2 ∨ b=3) (hn : r+s+2 ≤ N) :
    R 0 (canon s (fill 1 r (b::l))) (2::tail) ~>
      L 1 (fill 1 (r+s+2) (b::l)) tail := by
  induction r generalizing s with
  | zero =>
    have h₁ := B.ag s b l (2::tail) hb (by omega)
    have h₂ := Path.lb2 (fill 1 (s+1) (b::l)) tail
    simpa [canon, Nat.zero_add] using h₁.trans h₂
  | succ r ih =>
    have h₁ := B.a1 s (fill 1 r (b::l)) (2::tail) (by omega)
    have h₂ := Path.lc2 (canon (s+1) (fill 1 r (b::l))) tail
    have h₃ := cycle B (s+1) (fill 1 r (b::l)) tail 3 (Or.inr rfl) (by omega)
    have h₄ := Path.lc3 (canon (s+1) (fill 1 r (b::l))) tail
    have h₅ := ih (s+1) (by omega)
    have hstart : R 0 (canon s (fill 1 (r+1) (b::l))) (2::tail) =
        R 0 (fill 2 s (3::1::fill 1 r (b::l))) (2::tail) := rfl
    rw [hstart]
    have e : r+(s+1)+2 = (r+1)+s+2 := by omega
    rw [e] at h₅
    exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))

/-- B returns from a prefix ending in 1 with outer block 0. The local
    E/C/D/C sequence establishes the recovery entry. -/
theorem start_recover {N} (B : Bank N) (r b : Nat) (l tail : List Nat)
    (hb : b=2 ∨ b=3) (hn : r+2 ≤ N) :
    L 1 (fill 1 (r+1) (b::l)) (0::tail) ~>
      L 1 (fill 1 (r+2) (b::l)) tail := by
  have h₁ := Path.lb0 (fill 1 (r+1) (b::l)) tail
  have h₂ := Path.re1 (fill 1 r (b::l)) (2::tail)
  have h₃ := Path.lc2 (3::fill 1 r (b::l)) tail
  have h₄ := Path.rd3 (fill 1 r (b::l)) (3::tail)
  have h₅ := Path.lc3 (3::fill 1 r (b::l)) tail
  have h₆ := recover B r 0 b l tail hb (by omega)
  simpa [canon] using h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans h₆))))

theorem bank (N : Nat) : Bank N := by
  induction N with
  | zero =>
    constructor <;> intros <;> omega
  | succ N ih =>
    constructor
    · intro j l r hj
      cases j with
      | zero => exact Path.rd3 l r
      | succ j =>
        have h₁ := Path.rd1 (fill 1 j (3::l)) r
        have h₂ := ih.dz j l (0::r) (by omega)
        have h₃ := Path.lc0 (canon j l) r
        have h₄ := cycle ih j l r 1 (Or.inl rfl) (by omega)
        have h₅ := Path.lc1 (canon j l) r
        exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))
    · intro m j l r hj
      cases j with
      | zero =>
        cases m with
        | zero => exact Path.rd32 l r
        | succ m => exact Path.rd22 (canon m l) r
      | succ j =>
        have h₁ := Path.rd1 (fill 1 j (canon (m+1) l)) r
        have h₂ := ih.ds m j l (0::r) (by omega)
        cases m with
        | zero =>
          have h₃ := start_recover ih j 3 l r (Or.inr rfl) (by omega)
          exact h₁.trans (h₂.trans h₃)
        | succ m =>
          have h₃ := start_recover ih j 2 (canon m l) r (Or.inl rfl) (by omega)
          exact h₁.trans (h₂.trans h₃)
    · intro k l r hk
      cases k with
      | zero => exact Path.ra13 l r
      | succ k =>
        have h₁ := Path.ra2 (fill 2 k (3::1::l)) r
        have h₂ := ih.a1 k l (0::r) (by omega)
        have h₃ := Path.lc0 (canon (k+1) l) r
        have h₄ := cycle ih (k+1) l r 1 (Or.inl rfl) (by omega)
        have h₅ := Path.lc1 (canon (k+1) l) r
        exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))
    · intro k b l r hb hk
      cases k with
      | zero =>
        rcases hb with rfl|rfl
        · exact Path.ra23 l r
        · exact Path.ra33 l r
      | succ k =>
        have h₁ := Path.ra2 (fill 2 k (3::b::l)) r
        have h₂ := ih.ag k b l (0::r) hb (by omega)
        have h₃ := start_recover ih k b l r hb (by omega)
        exact h₁.trans (h₂.trans h₃)

/-- The original blank root reaches the first canonical checkpoint. -/
theorem root : L 0 [] [] ~> L 2 (canon 0 []) [] := Path.blank

/-- A finite, positive-length path from each canonical checkpoint to the next. -/
theorem grow_canon (n : Nat) : L 2 (canon n []) [] ~> L 2 (canon (n+1) []) [] := by
  exact (Path.grow _).trans ((cycle (bank (n+1)) n [] [] 1 (Or.inl rfl) (by omega)).trans (Path.lc1 _ _))

#print axioms bank
#print axioms grow_canon
end BB6.Agent3ExcursionCounter
