import F368PolyDynamics
namespace F368
namespace Batch

/-- Exact composition of the proof-connected polynomial return evaluator. -/
theorem polyAdvance_add {S : Type} (T : SuffixRule S) (n k P : Nat) (s : S) :
    polyAdvance T (n+k) P s =
      (polyAdvance T n P s).bind (fun a =>
        (polyAdvance T k a.code a.suffix).map (fun b =>
          {b with exponent := a.exponent + b.exponent})) := by
  induction n generalizing P s with
  | zero => simp [polyAdvance]
  | succ n ih =>
    rw [Nat.succ_add, polyAdvance, polyAdvance]
    cases h : polyStep T P s with
    | none => rfl
    | some a =>
      simp only [Option.bind_some]
      rw [ih]
      cases h' : polyAdvance T n a.code a.suffix with
      | none => rfl
      | some b =>
        simp only [Option.bind_some, Option.map_some]
        cases h'' : polyAdvance T k b.code b.suffix with
        | none => rfl
        | some c => simp [Nat.add_assoc]

/-- Divide-and-conquer evaluation. The first n decisions need only P;
    the omitted X^n H component is transported as z^E H in one shift. -/
theorem polyAdvance_split {S : Type} (T : SuffixRule S) (n k P H : Nat) (s : S) :
    polyAdvance T (n+k) (P ^^^ mulXPow n H) s =
      (polyAdvance T n P s).bind (fun a =>
        (polyAdvance T k (a.code ^^^ (H <<< a.exponent)) a.suffix).map
          (fun b => {b with exponent := a.exponent + b.exponent})) := by
  rw [polyAdvance_add]
  have hp := polyAdvance_perturb T n 0 P H s
  simp only [Nat.add_zero, mulXPow] at hp
  rw [hp]
  cases h : polyAdvance T n P s <;> rfl

/-- The finite geometric XOR fold with 2^r shifted terms. -/
def foldShift (k : Nat) : Nat → Nat → Nat
  | 0, n => n
  | r+1, n => let a := foldShift k r n; a ^^^ (a >>> (k * 2^r))

theorem foldShift_telescopes (k r n : Nat) :
    foldShift k r n ^^^ (foldShift k r n >>> k) = n ^^^ (n >>> (k*2^r)) := by
  induction r with
  | zero => simp [foldShift]
  | succ r ih =>
    let a := foldShift k r n
    let m := k * 2^r
    have h : a ^^^ (a >>> k) = n ^^^ (n >>> m) := ih
    change (a ^^^ (a >>> m)) ^^^ ((a ^^^ (a >>> m)) >>> k) =
      n ^^^ (n >>> (k*2^(r+1)))
    rw [Nat.shiftRight_xor_distrib]
    have he : (a >>> m) >>> k = (a >>> k) >>> m := by
      rw [← Nat.shiftRight_add, ← Nat.shiftRight_add, Nat.add_comm m k]
    rw [he]
    calc
      _ = (a ^^^ (a >>> k)) ^^^ ((a >>> m) ^^^ ((a >>> k) >>> m)) := by ac_rfl
      _ = (a ^^^ (a >>> k)) ^^^ ((a ^^^ (a >>> k)) >>> m) := by rw [Nat.shiftRight_xor_distrib]
      _ = (n ^^^ (n >>> m)) ^^^ ((n ^^^ (n >>> m)) >>> m) := by rw [h]
      _ = n ^^^ (n >>> (m+m)) := by
        rw [Nat.shiftRight_xor_distrib, ← Nat.shiftRight_add]
        rw [Nat.xor_assoc, ← Nat.xor_assoc (n >>> m), Nat.xor_self, Nat.zero_xor]
      _ = _ := by
        have hm : m+m = k*2^(r+1) := by
          simp only [m, Nat.pow_succ, Nat.mul_two, Nat.mul_add]
        rw [hm]

def highPart (k r P : Nat) : Nat := foldShift k r (P >>> k)

def lowPart (k r P : Nat) : Nat :=
  P ^^^ highPart k r P ^^^ (highPart k r P <<< k)

theorem lowPart_reconstruct (k r P : Nat) :
    lowPart k r P ^^^ (highPart k r P ^^^ (highPart k r P <<< k)) = P := by
  unfold lowPart
  calc
    _ = P ^^^ ((highPart k r P ^^^ (highPart k r P <<< k)) ^^^
      (highPart k r P ^^^ (highPart k r P <<< k))) := by ac_rfl
    _ = P := by rw [Nat.xor_self, Nat.xor_zero]

/-- Once the geometric shift reaches past the leading coefficient, the
    remainder has degree less than k. -/
theorem lowPart_small (k r P : Nat) (h : (P >>> k) >>> (k*2^r) = 0) :
    lowPart k r P >>> k = 0 := by
  have hh := foldShift_telescopes k r (P >>> k)
  rw [h, Nat.xor_zero] at hh
  change highPart k r P ^^^ (highPart k r P >>> k) = P >>> k at hh
  unfold lowPart
  rw [Nat.shiftRight_xor_distrib, Nat.shiftRight_xor_distrib, Nat.shiftLeft_shiftRight]
  rw [Nat.xor_assoc, Nat.xor_comm (highPart k r P >>> k), hh, Nat.xor_self]

/-- A dyadic split in z-coordinate uses the sparse polynomial
    X^(2^j)=1+z^(2^j), requiring only shifts and XORs. -/
theorem polyAdvance_dyadic_split {S : Type} (T : SuffixRule S)
    (j r k P : Nat) (s : S) :
    polyAdvance T (2^j+k) P s =
      (polyAdvance T (2^j) (lowPart (2^j) r P) s).bind (fun a =>
        (polyAdvance T k (a.code ^^^ (highPart (2^j) r P <<< a.exponent)) a.suffix).map
          (fun b => {b with exponent := a.exponent + b.exponent})) := by
  have h : lowPart (2^j) r P ^^^ mulXPow (2^j) (highPart (2^j) r P) = P := by
    rw [mulXPow_dyadic, lowPart_reconstruct]
  calc
    _ = polyAdvance T (2^j+k)
        (lowPart (2^j) r P ^^^ mulXPow (2^j) (highPart (2^j) r P)) s := by rw [h]
    _ = _ := polyAdvance_split T (2^j) k _ _ s

#print axioms polyAdvance_add
#print axioms polyAdvance_split
#print axioms foldShift_telescopes
#print axioms lowPart_reconstruct
#print axioms lowPart_small
#print axioms polyAdvance_dyadic_split
end Batch
end F368
