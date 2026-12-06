import H013RootClose

namespace H013Separator
open Mode

/-- Credit c is the shadow reserve of the original pending-token ledger.
The actual latent reserve has a second margin for a live local register. -/
def CreditMargin (B c q : Nat) : Prop :=
  2*c≤B+1 ∧ (1<q → c+q≤B)

theorem CreditMargin.le {B c q : Nat} (h : CreditMargin B c q) (hc : 0<c) :
    c≤B := by have H := h.1; omega

theorem CreditMargin.close {B c q : Nat} (h : CreditMargin B c q)
    (hc : 0<c) (h : 1<q ∨ 1<c) :
    (if q=1 then 2 else q)≤B := by
  rename_i hmargin
  by_cases hq : q=1
  · rw [if_pos hq]
    have H := hmargin.1
    omega
  · rw [if_neg hq]
    by_cases hq' : 1<q
    · have H := hmargin.2 hq'
      omega
    · omega

theorem CreditMargin.counter {B c q p : Nat} (h : CreditMargin B c q)
    (hc : 0<p*(c-1)) :
    CreditMargin (p*(B-1)) (p*(c-1)) (p*q) := by
  have hc' : 2≤c := by
    by_cases ht : c≤1
    · have hz : c-1=0 := by omega
      simp [hz] at hc
    · omega
  have H := h.1
  have he : 2*(c-1)≤B-1 := by omega
  have H' := Nat.mul_le_mul_left p he
  rw [← Nat.mul_assoc,Nat.mul_comm p 2,Nat.mul_assoc] at H'
  refine ⟨by omega,?_⟩
  intro hq
  by_cases hq' : 1<q
  · have H := h.2 hq'
    have hh : c-1+q≤B-1 := by omega
    simpa [Nat.mul_add] using Nat.mul_le_mul_left p hh
  · have hh : c-1+q≤B-1 := by omega
    simpa [Nat.mul_add] using Nat.mul_le_mul_left p hh

theorem CreditMargin.pass {B c q : Nat} (h : CreditMargin B c q)
    (hc : 0<c-1) : CreditMargin (B-1) (c-1) q := by
  refine ⟨?_,?_⟩
  · have H := h.1; omega
  · intro hq
    have H := h.2 hq
    omega

theorem CreditMargin.ceil_half {B c q : Nat} (h : CreditMargin B c q)
    (hd : IsDyadic q) : CreditMargin (B/2) (c/2) ((q+1)/2) := by
  have H := h.1
  refine ⟨by omega,?_⟩
  intro hq
  have hq' : 1<q := by omega
  have Hb := h.2 hq'
  obtain ⟨k,hk⟩ := hd
  cases k with
  | zero => simp at hk; omega
  | succ k =>
    rw [Nat.pow_succ] at hk
    omega

theorem CreditMargin.floor_half {B c q : Nat} (h : CreditMargin B c q)
    (hd : IsDyadic q) (hq : 1<q) :
    CreditMargin (B/2) (c/2) (q/2) := by
  obtain ⟨k,hk⟩ := hd
  cases k with
  | zero => simp at hk; omega
  | succ k =>
    rw [Nat.pow_succ] at hk
    have he : (q+1)/2=q/2 := by omega
    rw [← he]
    exact h.ceil_half ⟨k+1,by simpa [Nat.pow_succ] using hk⟩

/-- One low zero bit almost doubles the exact capacity. The loss is at
most one, and occurs only when converting a doubler or a pass. -/
theorem pad_size_twice_sub_one (fs : List ExtendedFrame) (bs : List Bool)
    (hw : 0<bs.length) (hb : bval bs%2=0) :
    2*extendedSize fs bs≤extendedSize (padFrames 0 fs) (padBottom 0 fs bs)+1 := by
  cases fs with
  | nil =>
    let cs := false::bs
    have h1 := extendedSize_nil_even bs hw hb
    have h2 := extendedSize_nil_even cs (by simp [cs]) (by simp [cs,bval])
    have hv : bval cs=2*bval bs := by simp [cs,bval]
    have hl : 2^cs.length=2^bs.length*2 := by simp [cs,Nat.pow_succ]
    rw [hv,hl] at h2
    change 2*extendedSize [] bs≤extendedSize [] cs+1
    omega
  | cons f rest =>
    cases f with
    | counter xs =>
      have h1 := extendedSize_counter xs rest bs
      have h2 := extendedSize_counter (false::xs) rest bs
      simp only [List.length_cons,Nat.pow_succ,bval,Bool.toNat_false,Nat.zero_add] at h2
      change 2*extendedSize (.counter xs::rest) bs≤extendedSize (.counter (false::xs)::rest) bs+1
      rw [show 2^xs.length*2*extendedSize rest bs=2*(2^xs.length*extendedSize rest bs) by ac_rfl] at h2
      omega
    | sealed xs =>
      have h1 := extendedSize_sealed xs rest bs
      have h2 := extendedSize_sealed (false::xs) rest bs
      simp only [List.length_cons,Nat.pow_succ,bval,Bool.toNat_false,Nat.zero_add] at h2
      change 2*extendedSize (.sealed xs::rest) bs≤extendedSize (.sealed (false::xs)::rest) bs+1
      rw [show 2^xs.length*2*extendedSize rest bs=2*(2^xs.length*extendedSize rest bs) by ac_rfl] at h2
      omega
    | double =>
      rw [extendedSize_double]
      have h := extendedSize_counter [] rest bs
      simp [bval] at h
      change 2*((extendedSize rest bs+1)/2)≤extendedSize (.counter []::rest) bs+1
      omega
    | pass =>
      rw [extendedSize_pass]
      have h := extendedSize_sealed [true] rest bs
      simp [bval] at h
      change 2*extendedSize rest bs≤extendedSize (.sealed [true]::rest) bs+1
      omega

theorem pad_fresh_twice_sub_one (fs : List ExtendedFrame) (bs : List Bool)
    (hw : 0<bs.length) :
    2*freshReserve fs bs≤freshReserve (padFrames 0 fs) (padBottom 0 fs bs)+1 := by
  cases fs with
  | nil =>
    simp only [padFrames,padBottom,List.replicate_succ,List.replicate_zero,List.nil_append,
      List.cons_append,freshReserve,List.map_nil,reserveCapacity,List.length_cons,List.length_append,
      List.length_nil,Nat.zero_add]
    change 2*2^(bs.length-1)≤2^bs.length+1
    have hl : 2^bs.length=2^(bs.length-1)*2 := by
      exact (congrArg (fun x : Nat => 2^x) (show bs.length=bs.length-1+1 by omega)).trans (Nat.pow_succ 2 (bs.length-1))
    rw [hl]
    omega
  | cons f rest =>
    cases f with
    | counter xs =>
      simp only [padFrames,padBottom,List.replicate_succ,List.replicate_zero,List.nil_append,
        List.cons_append,freshReserve_cons,ExtendedFrame.kind,FrameKind.reserve,List.length_cons,
        Nat.pow_succ]
      rw [show 2^xs.length*2*(freshReserve rest bs-1)=2*(2^xs.length*(freshReserve rest bs-1)) by ac_rfl]
      omega
    | sealed xs =>
      simp only [padFrames,padBottom,List.replicate_succ,List.replicate_zero,List.nil_append,
        List.cons_append,freshReserve_cons,ExtendedFrame.kind,FrameKind.reserve,List.length_cons,
        Nat.pow_succ]
      rw [show 2^xs.length*2*(freshReserve rest bs-1)=2*(2^xs.length*(freshReserve rest bs-1)) by ac_rfl]
      omega
    | double =>
      simp [padFrames,padBottom,freshReserve_cons,ExtendedFrame.kind,FrameKind.reserve]
      omega
    | pass =>
      simp [padFrames,padBottom,freshReserve_cons,ExtendedFrame.kind,FrameKind.reserve]

#print axioms CreditMargin.counter
#print axioms CreditMargin.ceil_half
#print axioms pad_size_twice_sub_one
#print axioms pad_fresh_twice_sub_one
end H013Separator
