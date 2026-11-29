import F368RunPackedWitness
import F368ExactExcursion
namespace F368.Grammar.RunPacked
open F368.ExactExcursion
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- The bit mask identifies intentionally excluded clean exits. Pending
    transitions are checked even when the clean exit at that depth is skipped. -/
def checkSelective (a : Array RW) (mask : Nat) : Nat → List Nat → RW → Bool
  | _,[],_ => false
  | r,[i],s => mask.testBit r || checkDAt a i s
  | r,i::j::js,s => (mask.testBit r || checkDAt a i s) &&
      match checkP s with
      | none => false
      | some t => checkSelective a mask (r+1) (j::js) t

theorem checkSelective_sound {a : Array RW} {mask : Nat} {r : Nat}
    {ts : List Nat} {s : RW} (h : checkSelective a mask r ts s = true)
    (k : Nat) (hk : k < ts.length) (ha : mask.testBit (r+k) = false) :
    ExactSafe a.toList packedRule k s := by
  induction ts generalizing r k s with
  | nil => simp at hk
  | cons i js ih =>
    cases js with
    | nil =>
      have hk0 : k = 0 := by simp at hk; omega
      subst k
      simp only [Nat.add_zero] at ha
      simp [checkSelective,ha] at h
      exact checkDAt_sound h
    | cons j js =>
      simp only [checkSelective,Bool.and_eq_true] at h
      cases k with
      | zero =>
        have hc := h.1
        simp only [Nat.add_zero] at ha
        simp [ha] at hc
        exact checkDAt_sound hc
      | succ k =>
        have hp := h.2
        split at hp
        · contradiction
        · rename_i t ht
          obtain ⟨v,hv,hz⟩ := checkP_rule ht
          refine ⟨t,v,hv,hz,ih hp k ?_ ?_⟩
          · simp at hk ⊢; omega
          · rwa [show r+1+k=r+(k+1) by omega]

def unpack10 : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,c => (c % 1024)::unpack10 n (c / 1024)

theorem unpack10_length (n c : Nat) : (unpack10 n c).length=n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [unpack10,ih]

#print axioms checkSelective_sound
end F368.Grammar.RunPacked
