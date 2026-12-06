import H013StableRecovery

namespace H013Separator
open Mode

/-- Arithmetic evaluation of one frame on a positive inner capacity. -/
def ExtendedFrame.actual (f : ExtendedFrame) (s : Nat) : Nat :=
  match f with
  | .counter xs | .sealed xs => 2^xs.length*s-bval xs
  | .double => (s+1)/2
  | .pass => s

theorem extendedSize_cons_actual (f : ExtendedFrame) (fs : List ExtendedFrame) (bs : List Bool) :
    extendedSize (f::fs) bs=f.actual (extendedSize fs bs) := by
  cases f with
  | counter xs =>
    have H := extendedSize_counter xs fs bs
    simp only [ExtendedFrame.actual]; omega
  | sealed xs =>
    have H := extendedSize_sealed xs fs bs
    simp only [ExtendedFrame.actual]; omega
  | double => exact extendedSize_double fs bs
  | pass => exact extendedSize_pass fs bs

/-- A dormant transient has two separate capacities. Its local binary
width determines the ordinary service before activation. Its latent
capacity is the capacity of the stable network after the activation,
including the exact tail debit. -/
structure DormantSpec where
  d : ActivationKind
  bits : List Bool

def DormantSpec.word (x : DormantSpec) (W : List Nat) : List Nat :=
  1::bitsL x.bits++x.d.delimiter++W

def DormantSpec.futureSize (x : DormantSpec) (s : Nat) : Nat :=
  (x.d.frame x.bits).actual (s-x.d.demand)

def DormantSpec.futureFresh (x : DormantSpec) (s : Nat) : Nat :=
  (x.d.frame x.bits).kind.reserve s

def DormantSpec.budget (x : DormantSpec) (fs : List ExtendedFrame) (bs : List Bool) : Nat :=
  min (x.futureSize (extendedSize fs bs)) (x.futureFresh (freshReserve fs bs))

def DormantSpec.frontier (x : DormantSpec) : RecoveryMode :=
  if bval x.bits%2=0 then .c0 else .e

theorem DormantSpec.word_good (x : DormantSpec) {W : List Nat} (h : GoodWord W) :
    GoodWord (x.word W) := by
  unfold DormantSpec.word
  apply good_one
  simpa [List.append_assoc] using good_append (bits_good x.bits) (x.d.good h)

theorem ExtendedFrame.actual_zero (f : ExtendedFrame) : f.actual 0=0 := by
  cases f <;> simp [ExtendedFrame.actual]

theorem DormantSpec.budget_demands (x : DormantSpec) (fs : List ExtendedFrame) (bs : List Bool)
    (h : 0<x.budget fs bs) : x.d.demand<extendedSize fs bs := by
  by_cases hn : x.d.demand<extendedSize fs bs
  · exact hn
  · have he : extendedSize fs bs-x.d.demand=0 := by omega
    simp [DormantSpec.budget,DormantSpec.futureSize,he,ExtendedFrame.actual_zero] at h

/-- The activation itself is an exact stable-state transition; the
outer frames are returned as pending tokens with their original kinds,
while the far bottom retains its width and parity. Both post-activation
capacities are given by closed arithmetic expressions. -/
theorem dormant_activate (x : DormantSpec) (outer fs : List ExtendedFrame)
    (bs : List Bool) (T U : List Nat) (hT : GoodWord T)
    (hw : 0<x.bits.length)
    (hbad : 2^x.bits.length≤bval x.bits+2*extendedDemand outer 1)
    (hf : x.d.demand<extendedSize fs bs) :
    ∃ (gs : List ExtendedFrame) (cs : List Bool) (ts : List ExtendedToken) (K : Nat),
      cs.length=bs.length ∧ bval cs%2=bval bs%2 ∧
      (ts.map ExtendedToken.kind).reverse=outer.map ExtendedFrame.kind ∧
      extendedSize gs cs=x.futureSize (extendedSize fs bs) ∧
      freshReserve gs cs=x.futureFresh (freshReserve fs bs) ∧
      0<K ∧
      Path K ⟨D,extendedWord outer (x.word (extendedWord fs (1::(bitsL bs++T)))),U⟩
        (offer (recoveryState x.frontier (extendedWord gs (1::(bitsL cs++T))))
          ((ts.map ExtendedToken.word).flatten++U)) := by
  have hsafe := (extendedSafeLimit_iff fs bs x.d.demand).2
    (by unfold extendedSize at hf; omega)
  obtain ⟨us,cs,k,hu,hl,hv,hk,ht⟩ := extended_binary_range fs x.d.demand bs T hT hsafe
  let L := extendedWord fs (1::(bitsL bs++T))
  let M := extendedWord us (1::(bitsL cs++T))
  have hg : GoodWord L := extended_good fs (good_one (good_append (bits_good bs) hT))
  obtain ⟨ts,j,hkind,hpos,hpath⟩ := extended_activation outer x.bits x.d U hw hbad ht hg
  have hcap := hu.capacity_sub hl hv
  have hs : extendedSize us cs=extendedSize fs bs-x.d.demand := by
    unfold extendedSize
    omega
  refine ⟨x.d.frame x.bits::us,cs,ts,j,hl,by omega,hkind,?_,?_,hpos,?_⟩
  · rw [extendedSize_cons_actual,hs]; rfl
  · rw [freshReserve_cons,hu.freshReserve_eq hl]; rfl
  · have hword : extendedWord [x.d.frame x.bits] M = extendedWord (x.d.frame x.bits::us) (1::(bitsL cs++T)) := by
      cases x.d.frame x.bits <;> rfl
    rw [show M = extendedWord us (1::(bitsL cs++T)) by rfl] at hword
    by_cases he : bval x.bits%2=0
    · simpa [DormantSpec.word,DormantSpec.frontier,activationState,recoveryState,
        he,offer,L,M,List.append_assoc,hword] using hpath
    · simpa [DormantSpec.word,DormantSpec.frontier,activationState,recoveryState,
        he,offer,L,M,List.append_assoc,hword] using hpath

/-- Ordinary service changes the local phase but not the latent
activation resource, even through arbitrary outer mixed-radix frames. -/
theorem dormant_ordinary (x : DormantSpec) (outer fs : List ExtendedFrame)
    (bs : List Bool) (T : List Nat) (hT : GoodWord T) (r : Nat)
    (hf : bval x.bits+2*extendedDemand outer r<2^x.bits.length) :
    ∃ (gs : List ExtendedFrame) (ys : List Bool) (K : Nat),
      ys.length=x.bits.length ∧ bval ys%2=bval x.bits%2 ∧
      gs.map ExtendedFrame.kind=outer.map ExtendedFrame.kind ∧
      ({d:=x.d,bits:=ys} : DormantSpec).budget fs bs=x.budget fs bs ∧
      FIter r K
        (extendedWord outer (x.word (extendedWord fs (1::(bitsL bs++T)))))
        (extendedWord gs (({d:=x.d,bits:=ys} : DormantSpec).word
          (extendedWord fs (1::(bitsL bs++T))))) := by
  let W := extendedWord fs (1::(bitsL bs++T))
  have hg : GoodWord W := extended_good fs (good_one (good_append (bits_good bs) hT))
  obtain ⟨gs,ys,k,hu,hl,hv,hk,ht⟩ :=
    extended_binary_range outer r x.bits (x.d.delimiter++W) (x.d.good hg) hf
  have he : bval ys%2=bval x.bits%2 := by omega
  refine ⟨gs,ys,k,hl,he,hu.same_kind,?_,?_⟩
  · simp [DormantSpec.budget,DormantSpec.futureSize,DormantSpec.futureFresh,
      ActivationKind.frame,hl,he]
  · simpa [DormantSpec.word,W,List.append_assoc] using ht

def DormantSpec.outerBudget (x : DormantSpec) (outer fs : List ExtendedFrame) (bs : List Bool) : Nat :=
  reserveCapacity (outer.map ExtendedFrame.kind) (x.budget fs bs)

theorem dormant_activate_budget (x : DormantSpec) (outer fs : List ExtendedFrame)
    (bs : List Bool) (T U : List Nat) (hT : GoodWord T)
    (hw : 0<x.bits.length)
    (hbad : 2^x.bits.length≤bval x.bits+2*extendedDemand outer 1)
    (hfit : 0<x.outerBudget outer fs bs) :
    ∃ gs cs ts K,
      cs.length=bs.length ∧ bval cs%2=bval bs%2 ∧
      tokenReserve ts (min (extendedSize gs cs) (freshReserve gs cs))=
        x.outerBudget outer fs bs ∧
      0<K ∧ Path K ⟨D,extendedWord outer (x.word (extendedWord fs (1::(bitsL bs++T)))),U⟩
        (offer (recoveryState x.frontier (extendedWord gs (1::(bitsL cs++T))))
          ((ts.map ExtendedToken.word).flatten++U)) := by
  have hb : 0<x.budget fs bs := by
    by_cases hn : 0<x.budget fs bs
    · exact hn
    · have hz : x.budget fs bs=0 := by omega
      simp [DormantSpec.outerBudget,hz,reserveCapacity_zero] at hfit
  obtain ⟨gs,cs,ts,k,hl,hp,hkind,hs,hr,hpos,hpath⟩ :=
    dormant_activate x outer fs bs T U hT hw hbad (x.budget_demands fs bs hb)
  refine ⟨gs,cs,ts,k,hl,hp,?_,hpos,hpath⟩
  simp [tokenReserve,hkind,hs,hr,DormantSpec.outerBudget,DormantSpec.budget]

#print axioms dormant_activate
#print axioms dormant_ordinary
#print axioms dormant_activate_budget
end H013Separator
