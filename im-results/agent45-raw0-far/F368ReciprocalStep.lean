import F368ReciprocalCore
namespace F368.ReciprocalCore

def recip (w : List Bool) : Nat := leBits (true::w)

theorem recip_append (w v : List Bool) : recip (w++v) = recip w ^^^ (leBits v <<< (w.length+1)) := by
  change leBits ((true::w)++v) = _
  rw [leBits_append]
  rfl

theorem leBits_replicate_false (n : Nat) : leBits (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, leBits, ih]

theorem leBits_all_false (v : List Bool) (h : ∀ x ∈ v, x = false) : leBits v = 0 := by
  induction v with
  | nil => rfl
  | cons b bs ih =>
    have hb := h b (by simp)
    have ht : ∀ x ∈ bs, x = false := fun x hx => h x (by simp [hx])
    simp [leBits,hb,ih ht]

theorem recip_derivative (w : List Bool) :
    mulY (recip (px true w)) = recip w ^^^ ((parity true w).toNat <<< (w.length+1)) := by
  have h := px_derivative false (true::w)
  simpa [px,parity,recip] using h

theorem recip_clean (w v : List Bool) (h : parity true w = true) :
    Agree (w.length+1) (mulY (recip (px true w ++ v))) (recip w) := by
  rw [recip_append,mulY_xor,recip_derivative,mulY_shift,px_length,h]
  refine ⟨1 ^^^ mulY (leBits v), ?_⟩
  rw [Nat.shiftLeft_xor_distrib, Nat.xor_assoc]
  rfl

theorem recip_pending (w u v : List Bool) (h : parity true w = false)
    (hs : u++[false] = px true w) (hv : ∀ x ∈ v, x = false) :
    mulY (recip (u++v)) = recip w := by
  have he : recip (u++v) = recip u := by
    rw [recip_append,leBits_all_false v hv]; simp
  have hz : recip (u++[false]) = recip u := by
    rw [recip_append]; simp [leBits]
  rw [he, ← hz, hs, recip_derivative, h]
  simp

/-- The source scanner transforms the existing prefix by inclusive XOR;
    any output extension starts after the old degree. -/
def SafeWordStep (w u : List Bool) : Prop := ∃ v, u = px true w ++ v

theorem safeWordStep_length {w u : List Bool} (h : SafeWordStep w u) : w.length ≤ u.length := by
  obtain ⟨v,rfl⟩ := h
  simp [px_length]

theorem safeWordStep_address {w u : List Bool} (h : SafeWordStep w u) (n : Nat) :
    Agree (w.length+1) (powY (n+1) (recip u)) (powY n (recip w)) := by
  obtain ⟨v,rfl⟩ := h
  have he : Agree (w.length+1) (mulY (recip (px true w ++ v))) (recip w) := by
    rw [recip_append,mulY_xor,recip_derivative,mulY_shift,px_length]
    refine ⟨(parity true w).toNat ^^^ mulY (leBits v), ?_⟩
    rw [Nat.shiftLeft_xor_distrib, Nat.xor_assoc]
  rw [powY_add]
  exact agree_powY he n

inductive WordPath : Nat → List Bool → List Bool → Prop where
  | nil (w : List Bool) : WordPath 0 w w
  | cons {n : Nat} {w u v : List Bool} : SafeWordStep w u → WordPath n u v → WordPath (n+1) w v

theorem wordPath_length {n : Nat} {w v : List Bool} (h : WordPath n w v) : w.length ≤ v.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons h _ ih => exact Nat.le_trans (safeWordStep_length h) ih

theorem wordPath_address {n : Nat} {w v : List Bool} (h : WordPath n w v) (j : Nat) :
    Agree (w.length+1) (powY (j+n) (recip v)) (powY j (recip w)) := by
  induction h generalizing j with
  | nil w => simpa using agree_refl (w.length+1) (powY j (recip w))
  | cons hstep hpath ih =>
    have hle := safeWordStep_length hstep
    have hp := agree_mono (Nat.succ_le_succ hle) (ih (j+1))
    have h := agree_trans hp (safeWordStep_address hstep j)
    simpa [Nat.add_assoc,Nat.add_comm 1] using h

theorem wordPath_dyadic {k : Nat} {w v : List Bool} (h : WordPath (2^k) w v)
    (i : Nat) (hi : i < w.length+1) (hk : i < 2^k) :
    (recip v).testBit i = (recip w).testBit i := by
  have ha := wordPath_address h 0
  simp only [Nat.zero_add,powY] at ha
  rw [powY_dyadic] at ha
  have hh := agree_testBit ha hi
  rw [Nat.testBit_xor,Nat.testBit_shiftLeft] at hh
  simpa [show ¬ 2^k ≤ i by omega] using hh

#print axioms recip_clean
#print axioms recip_pending
#print axioms wordPath_address
#print axioms wordPath_dyadic
end F368.ReciprocalCore
