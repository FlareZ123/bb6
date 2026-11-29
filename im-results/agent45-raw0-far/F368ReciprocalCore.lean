import Std
namespace F368.ReciprocalCore

def leBits : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat ^^^ (leBits bs <<< 1)

def px (p : Bool) : List Bool → List Bool
  | [] => []
  | b::bs => (p ^^ b) :: px (p ^^ b) bs

def parity : Bool → List Bool → Bool
  | p, [] => p
  | p, b::bs => parity (p ^^ b) bs

def mulY (n : Nat) : Nat := n ^^^ (n <<< 1)

theorem leBits_append (u v : List Bool) :
    leBits (u++v) = leBits u ^^^ (leBits v <<< u.length) := by
  induction u with
  | nil => simp [leBits]
  | cons b bs ih =>
    simp only [List.cons_append, leBits, ih, Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, List.length_cons]
    ac_rfl

theorem px_length (p : Bool) (w : List Bool) : (px p w).length = w.length := by
  induction w generalizing p with
  | nil => rfl
  | cons b bs ih => simp [px, ih]

theorem mulY_xor (a b : Nat) : mulY (a ^^^ b) = mulY a ^^^ mulY b := by
  simp only [mulY, Nat.shiftLeft_xor_distrib]
  ac_rfl

theorem mulY_shift (a k : Nat) : mulY (a <<< k) = mulY a <<< k := by
  simp only [mulY, Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add]
  rw [Nat.add_comm k 1]

theorem bit_xor (p b : Bool) : (p ^^ b).toNat = p.toNat ^^^ b.toNat := by
  cases p <;> cases b <;> rfl

theorem bit_mul (p : Bool) : mulY p.toNat = p.toNat ^^^ (p.toNat <<< 1) := rfl

/-- Exact telescoping derivative of the inclusive prefix XOR. -/
theorem px_derivative (p : Bool) (w : List Bool) :
    mulY (leBits (px p w)) =
      leBits w ^^^ p.toNat ^^^ ((parity p w).toNat <<< w.length) := by
  induction w generalizing p with
  | nil => cases p <;> rfl
  | cons b bs ih =>
    simp only [px, leBits, mulY_xor, mulY_shift, ih, parity, List.length_cons, bit_mul,
      Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, bit_xor]
    cases p <;> cases b <;> simp [← Nat.xor_assoc] <;> ac_nf <;> simp [← Nat.xor_assoc]

def powY : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => mulY (powY n a)

theorem powY_xor (n a b : Nat) : powY n (a ^^^ b) = powY n a ^^^ powY n b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [powY, ih, mulY_xor]

theorem powY_shift (n a k : Nat) : powY n (a <<< k) = powY n a <<< k := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [powY, ih, mulY_shift]

theorem powY_add (m n a : Nat) : powY (m+n) a = powY m (powY n a) := by
  induction m with
  | zero => simp [powY]
  | succ m ih => rw [Nat.succ_add]; simp [powY, ih]

theorem powY_dyadic (k a : Nat) : powY (2^k) a = a ^^^ (a <<< (2^k)) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, show 2^k*2=2^k+2^k by omega, powY_add, ih, ih]
    rw [Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add]
    rw [Nat.xor_assoc, ← Nat.xor_assoc (a <<< 2^k), Nat.xor_self, Nat.zero_xor]

/-- Equality of low coefficients, witnessed by a shifted XOR difference. -/
def Agree (k a b : Nat) : Prop := ∃ c, a = b ^^^ (c <<< k)

theorem agree_refl (k a : Nat) : Agree k a a := ⟨0, by simp⟩

theorem agree_symm {k a b : Nat} (h : Agree k a b) : Agree k b a := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c, by simp [Nat.xor_assoc]⟩

theorem agree_trans {k a b c : Nat} (h : Agree k a b) (h' : Agree k b c) : Agree k a c := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := h'
  exact ⟨y ^^^ x, by rw [Nat.shiftLeft_xor_distrib, Nat.xor_assoc]⟩

theorem agree_mono {k l a b : Nat} (hkl : k ≤ l) (h : Agree l a b) : Agree k a b := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c <<< (l-k), by rw [← Nat.shiftLeft_add, show l-k+k=l by omega]⟩

theorem agree_powY {k a b : Nat} (h : Agree k a b) (n : Nat) : Agree k (powY n a) (powY n b) := by
  obtain ⟨c,rfl⟩ := h
  exact ⟨powY n c, by rw [powY_xor, powY_shift]⟩

theorem agree_testBit {k a b i : Nat} (h : Agree k a b) (hi : i < k) : a.testBit i = b.testBit i := by
  obtain ⟨c,rfl⟩ := h
  rw [Nat.testBit_xor,Nat.testBit_shiftLeft]
  simp [show ¬ k ≤ i by omega]

theorem agree_mulY_cancel {k a b : Nat} (h : Agree k (mulY a) (mulY b)) :
    ∀ i, i < k → a.testBit i = b.testBit i := by
  intro i
  induction i with
  | zero =>
    intro hi
    have hh := agree_testBit h hi
    simpa [mulY, Nat.testBit_xor, Nat.testBit_shiftLeft] using hh
  | succ i ih =>
    intro hi
    have hh := agree_testBit h hi
    have he := ih (by omega)
    simp only [mulY, Nat.testBit_xor, Nat.testBit_shiftLeft] at hh
    simp [show 1 ≤ i+1 by omega, he] at hh
    exact hh

#print axioms px_derivative
#print axioms powY_dyadic
#print axioms agree_mulY_cancel
end F368.ReciprocalCore
