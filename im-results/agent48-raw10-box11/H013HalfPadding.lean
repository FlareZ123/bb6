import H013TransientActivation

namespace H013Separator
open Mode

/-- Prefix zeros to the low binary phase, absorbing the new cells into
the first stable frame. A doubler becomes a counter; a pass becomes a
sealed counter with its highest bit set. -/
def padFrames (n : Nat) (fs : List ExtendedFrame) : List ExtendedFrame :=
  match fs with
  | [] => []
  | .counter xs::rest => .counter (List.replicate (n+1) false++xs)::rest
  | .sealed xs::rest => .sealed (List.replicate (n+1) false++xs)::rest
  | .double::rest => .counter (List.replicate n false)::rest
  | .pass::rest => .sealed (List.replicate n false++[true])::rest

def padBottom (n : Nat) (fs : List ExtendedFrame) (bs : List Bool) : List Bool :=
  match fs with
  | [] => List.replicate (n+1) false++bs
  | _::_ => bs

theorem padBottom_length (n : Nat) (fs : List ExtendedFrame) (bs : List Bool) :
    bs.length≤(padBottom n fs bs).length := by
  cases fs <;> simp [padBottom]

theorem padBottom_even (n : Nat) (fs : List ExtendedFrame) (bs : List Bool)
    (hb : bval bs%2=0) : bval (padBottom n fs bs)%2=0 := by
  cases fs with
  | nil => simp [padBottom,List.replicate_succ,bval]
  | cons f fs => simpa [padBottom] using hb

private theorem pad_bits_append (xs ys : List Bool) :
    bitsL (xs++ys)=bitsL xs++bitsL ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [bitsL,ih]

private theorem pad_sealBits (n : Nat) (b : Bool) (xs : List Bool) :
    sealBits (List.replicate n false++b::xs)=List.replicate n 4++sealBits (b::xs) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have H : sealBits (false::(List.replicate n false++b::xs)) =
        4::sealBits (List.replicate n false++b::xs) := by
      cases n <;> rfl
    change sealBits (false::(List.replicate n false++b::xs)) =
      4::(List.replicate n 4++sealBits (b::xs))
    rw [H,ih]

private theorem pad_four (n : Nat) (L : List Nat) :
    4::(List.replicate n 4++L)=List.replicate n 4++4::L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append]
    rw [ih]

theorem pad_word (n : Nat) (fs : List ExtendedFrame) (bs : List Bool) (T : List Nat) :
    extendedWord (padFrames n fs) (1::(bitsL (padBottom n fs bs)++T)) =
    1::(List.replicate (n+1) 4++(extendedWord fs (1::(bitsL bs++T))).tail) := by
  cases fs with
  | nil => simp [padFrames,padBottom,extendedWord,pad_bits_append,bits_zeros,List.append_assoc]
  | cons f fs =>
    let L := extendedWord fs (1::(bitsL bs++T))
    cases f with
    | counter xs =>
      change counterBlock (List.replicate (n+1) false++xs) L =
        1::(List.replicate (n+1) 4++(counterBlock xs L).tail)
      simp only [counterBlock,List.tail_cons,pad_bits_append,bits_zeros,List.append_assoc]
      rw [pad_four]
    | sealed xs =>
      cases xs with
      | nil =>
        change sealBlock (List.replicate (n+1) false++[]) L =
          1::(List.replicate (n+1) 4++5::L)
        rw [List.append_nil,sealBlock_zero_word]
      | cons b xs =>
        change 1::4::(sealBits (List.replicate (n+1) false++b::xs)++L) =
          1::(List.replicate (n+1) 4++4::(sealBits (b::xs)++L))
        rw [pad_sealBits,List.append_assoc,pad_four]
    | double =>
      change counterBlock (List.replicate n false) L =
        1::(List.replicate (n+1) 4++0::L)
      exact counterBlock_zero_word n L
    | pass =>
      change sealBlock (List.replicate n false++[true]) L =
        1::(List.replicate (n+1) 4++0::1::L)
      cases n with
      | zero => rfl
      | succ n =>
        change 1::4::(sealBits (List.replicate (n+1) false++[true])++L) =
          1::(List.replicate (n+2) 4++0::1::L)
        rw [pad_sealBits (n+1) true []]
        simp [sealBits,List.replicate_succ,List.append_assoc]

theorem extendedSize_nil_even (bs : List Bool) (hw : 0<bs.length)
    (hb : bval bs%2=0) :
    2*extendedSize [] bs+bval bs=2^bs.length := by
  let z := extendedSafeLimit [] bs
  have h1 := (extendedSafeLimit_iff [] bs z).2 (Nat.le_refl _)
  have h2 : ¬ bval bs+2*extendedDemand [] (z+1)<2^bs.length := by
    intro h
    have H := (extendedSafeLimit_iff [] bs (z+1)).1 h
    omega
  change bval bs+2*z<2^bs.length at h1
  change ¬ bval bs+2*(z+1)<2^bs.length at h2
  have he : 2^bs.length=2^(bs.length-1)*2 := by
    exact (congrArg (fun x : Nat => 2^x) (show bs.length=bs.length-1+1 by omega)).trans (Nat.pow_succ 2 (bs.length-1))
  change 2*(z+1)+bval bs=2^bs.length
  omega

private theorem pad_scale (p s x a b q : Nat)
    (ha : a+x=p*s) (hb : b+q*x=q*p*s) : b=q*a := by
  have H := congrArg (fun z : Nat => q*z) ha
  simp only [Nat.mul_add,← Nat.mul_assoc] at H
  omega

/-- The extra prefix never decreases phase-sensitive F capacity, and
in fact multiplies it by at least 2^n for n+1 inserted zero cells. -/
theorem pad_size_ge (n : Nat) (fs : List ExtendedFrame) (bs : List Bool)
    (hw : 0<bs.length) (hb : bval bs%2=0) :
    2^n*extendedSize fs bs≤extendedSize (padFrames n fs) (padBottom n fs bs) := by
  have hp (s : Nat) : 2^n*s≤2^(n+1)*s := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right s (by omega)
  cases fs with
  | nil =>
    let cs := List.replicate (n+1) false++bs
    have h1 := extendedSize_nil_even bs hw hb
    have h2 := extendedSize_nil_even cs (by simp [cs] <;> omega) (by simp [cs,List.replicate_succ,bval])
    have hv : bval cs=2^(n+1)*bval bs := by simp [cs,bval_append,bval_zeros]
    have hl : 2^cs.length=2^(n+1)*2^bs.length := by simp [cs,Nat.pow_add]
    rw [hv,hl] at h2
    have H := congrArg (fun z : Nat => 2^(n+1)*z) h1
    simp only [Nat.mul_add] at H
    rw [show 2^(n+1)*(2*extendedSize [] bs)=2*(2^(n+1)*extendedSize [] bs) by ac_rfl] at H
    change 2^n*extendedSize [] bs≤extendedSize [] cs
    have he := hp (extendedSize [] bs)
    omega
  | cons f rest =>
    cases f with
    | counter xs =>
      have h1 := extendedSize_counter xs rest bs
      have h2 := extendedSize_counter (List.replicate (n+1) false++xs) rest bs
      simp only [List.length_append,List.length_replicate,Nat.pow_add,bval_append,bval_zeros,
        Nat.zero_add] at h2
      have H := pad_scale _ _ _ _ _ _ h1 h2
      simpa [padFrames,padBottom,H,Nat.pow_succ] using hp (extendedSize (.counter xs::rest) bs)
    | sealed xs =>
      have h1 := extendedSize_sealed xs rest bs
      have h2 := extendedSize_sealed (List.replicate (n+1) false++xs) rest bs
      simp only [List.length_append,List.length_replicate,Nat.pow_add,bval_append,bval_zeros,
        Nat.zero_add] at h2
      have H := pad_scale _ _ _ _ _ _ h1 h2
      simpa [padFrames,padBottom,H,Nat.pow_succ] using hp (extendedSize (.sealed xs::rest) bs)
    | double =>
      have h1 := extendedSize_double rest bs
      have h2 := extendedSize_counter (List.replicate n false) rest bs
      simp only [List.length_replicate,bval_zeros,Nat.add_zero] at h2
      simp only [padFrames,padBottom,h2,h1]
      have h : 0<extendedSize rest bs := by simp [extendedSize]
      exact Nat.mul_le_mul_left _ (by omega)
    | pass =>
      have h2 := extendedSize_sealed (List.replicate n false++[true]) rest bs
      simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,
        bval_append,bval_zeros,bval,Nat.zero_add,Nat.mul_one,Nat.pow_succ,Bool.toNat_true,Nat.mul_zero,Nat.add_zero] at h2
      have hs : 0<extendedSize rest bs := by simp [extendedSize]
      have h3 := Nat.mul_le_mul_left (2^n) (show extendedSize rest bs+1≤2*extendedSize rest bs by omega)
      rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc] at h3
      simp only [padFrames,padBottom,extendedSize_pass]
      omega

/-- Same lower bound on structural reserve, not just immediate capacity. -/
theorem pad_fresh_ge (n : Nat) (fs : List ExtendedFrame) (bs : List Bool)
    (hw : 0<bs.length) :
    2^n*freshReserve fs bs≤freshReserve (padFrames n fs) (padBottom n fs bs) := by
  have hp (s : Nat) : 2^n*s≤2^(n+1)*s := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right s (by omega)
  cases fs with
  | nil =>
    simp only [padFrames,padBottom,freshReserve,List.map_nil,
      reserveCapacity,List.length_append,List.length_replicate]
    rw [show n+1+bs.length-1=n+1+(bs.length-1) by omega,Nat.pow_add]
    exact hp _
  | cons f rest =>
    cases f with
    | counter xs =>
      simp only [padFrames,padBottom,freshReserve_cons,
        ExtendedFrame.kind,FrameKind.reserve,List.length_append,List.length_replicate,Nat.pow_add,
        Nat.mul_assoc]
      simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc] using hp (2^xs.length*(freshReserve rest bs-1))
    | sealed xs =>
      simp only [padFrames,padBottom,freshReserve_cons,
        ExtendedFrame.kind,FrameKind.reserve,List.length_append,List.length_replicate,Nat.pow_add,
        Nat.mul_assoc]
      simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc] using hp (2^xs.length*(freshReserve rest bs-1))
    | double =>
      simp only [padFrames,padBottom,freshReserve_cons,
        ExtendedFrame.kind,FrameKind.reserve,List.length_replicate]
      exact Nat.mul_le_mul_left _ (by omega)
    | pass =>
      simp only [padFrames,padBottom,freshReserve_cons,
        ExtendedFrame.kind,FrameKind.reserve,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
      exact hp _

#print axioms pad_word
#print axioms pad_size_ge
#print axioms pad_fresh_ge
end H013Separator
