import G16Period

namespace G16CarryMultiplicity

abbrev Mask := Fin 32

def bit (b : Mask) (r : Nat) : Nat := b.val / 2^r % 2
def card (b : Mask) : Nat := bit b 0 + bit b 1 + bit b 2 + bit b 3 + bit b 4

def weight (p : Bool) (b : Mask) : Nat :=
  if p then bit b 1 + bit b 3 else bit b 0 + bit b 2 + bit b 4

def image (p : Bool) (b : Mask) : Mask :=
  ⟨(if p then 4*bit b 0 + bit b 1 + 8*bit b 2 + 2*bit b 3 + 16*bit b 4
    else bit b 0 + 8*bit b 1 + 2*bit b 2 + 16*bit b 3 + 4*bit b 4) % 32,
    Nat.mod_lt _ (by decide)⟩

def pot2 (b : Mask) : Nat :=
  if b.val = 3 then 2 else if b.val = 5 ∨ b.val = 9 ∨ b.val = 6 then 1 else 0

def pot4 (b : Mask) : Nat :=
  if b.val = 15 then 2 else if b.val = 23 ∨ b.val = 27 then 1 else 0

theorem image_card : ∀ (p : Bool) (b : Mask), card (image p b) = card b := by
  decide +kernel

theorem two_edge : ∀ (p : Bool) (b : Mask), card b = 2 →
    2*weight p b + pot2 b ≤ 3 + pot2 (image p b) := by
  decide +kernel

theorem four_edge : ∀ (p : Bool) (b : Mask), card b = 4 →
    2*weight p b + pot4 b ≤ 5 + pot4 (image p b) := by
  decide +kernel

def run : List Bool → Mask → Mask × Nat
  | [], b => (b,0)
  | p::ps, b =>
    let t := run ps (image p b)
    (t.1, weight p b + t.2)

theorem run_bound (t c : Nat) (pot : Mask → Nat)
    (hedge : ∀ p b, card b = t → 2*weight p b + pot b ≤ c+pot (image p b))
    (ps : List Bool) (b : Mask) (hb : card b = t) :
    2*(run ps b).2 + pot b ≤ c*ps.length + pot (run ps b).1 := by
  induction ps generalizing b with
  | nil => simp [run]
  | cons p ps ih =>
    have hcard : card (image p b) = t := (image_card p b).trans hb
    have h1 := hedge p b hb
    have h2 := ih (image p b) hcard
    simp only [run, List.length_cons, Nat.mul_succ]
    omega

theorem two_closed (ps : List Bool) (b : Mask) (hb : card b = 2)
    (hc : (run ps b).1 = b) : 2*(run ps b).2 ≤ 3*ps.length := by
  have h := run_bound 2 3 pot2 two_edge ps b hb
  rw [hc] at h
  omega

theorem four_closed (ps : List Bool) (b : Mask) (hb : card b = 4)
    (hc : (run ps b).1 = b) : 2*(run ps b).2 ≤ 5*ps.length := by
  have h := run_bound 4 5 pot4 four_edge ps b hb
  rw [hc] at h
  omega

theorem full_image : ∀ p : Bool, image p (31 : Mask) = 31 := by decide +kernel
theorem full_weight : ∀ p : Bool, weight p (31 : Mask) = (if p then 2 else 3) := by decide +kernel

def oddCount : List Bool → Nat
  | [] => 0
  | p::ps => (if p then 1 else 0) + oddCount ps

theorem full_exact (ps : List Bool) :
    (run ps (31 : Mask)).1 = 31 ∧ (run ps (31 : Mask)).2 + oddCount ps = 3*ps.length := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    simp only [run, full_image, full_weight, oddCount, List.length_cons, ih.1]
    cases p <;> simp <;> omega

theorem five_nonzero_odd (ps : List Bool) (h : 0 < oddCount ps) :
    (run ps (31 : Mask)).2 + 1 ≤ 3*ps.length := by
  have hh := (full_exact ps).2
  omega

/-- The arithmetic five-state envelope uses a two-letter rank permutation. -/
def minimum (s l : Nat) : Nat := (l+s+1)/2+2
def rankImage (s l r : Nat) : Nat := (3*r+2*((l+s)%2))%5

theorem envelope_step (s l r : Nat) (hr : r < 5) :
    G16Period.active s (l+r) = minimum s l + rankImage s l r := by
  unfold G16Period.active minimum rankImage
  have h : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> split <;> omega

theorem carry_parity (s l r : Nat) :
    (l+r+s)%2=0 ↔ (r+(l+s)%2)%2=0 := by omega

#print axioms image_card
#print axioms two_edge
#print axioms four_edge
#print axioms two_closed
#print axioms four_closed
#print axioms five_nonzero_odd
#print axioms envelope_step
#print axioms carry_parity

end G16CarryMultiplicity
