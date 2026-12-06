import H013DormantBudget

namespace H013Separator
open Mode

/-- All five E tokens create exactly one dormant transient above the
ordinary stable suffix. The suffix is not modified until activation. -/
def ExtendedToken.eDormant : ExtendedToken → DormantSpec
  | .counter n => ⟨.bare,List.replicate (n+2) false⟩
  | .sealed n => ⟨.one,List.replicate (n+1) false⟩
  | .second => ⟨.bare,[false]⟩
  | .first => ⟨.bare,[true]⟩
  | .pass => ⟨.one,[true]⟩

theorem E_dormant_create (t : ExtendedToken) (L : List Nat) (hg : GoodWord L) :
    ∃ K, 0<K ∧ 0<t.eDormant.bits.length ∧
      Feed K ⟨E,L,[]⟩ t.word ⟨F,t.eDormant.word L,[]⟩ := by
  cases t with
  | counter n =>
    refine ⟨7+6*(n+1),by omega,by simp [ExtendedToken.eDormant],?_⟩
    simpa [counter_token_word,ExtendedToken.eDormant,DormantSpec.word,ActivationKind.delimiter,bits_zeros]
      using E_recover_ones (n+1) L hg
  | sealed n =>
    refine ⟨10+6*n,by omega,by simp [ExtendedToken.eDormant],?_⟩
    simpa [ExtendedToken.eDormant,DormantSpec.word,ActivationKind.delimiter,bits_zeros,List.append_assoc]
      using E_recover_sealed n L hg
  | second =>
    exact ⟨7,by decide,by decide,by simpa [ExtendedToken.eDormant,DormantSpec.word,
      ActivationKind.delimiter,bitsL,ExtendedToken.word,pairs] using E_recover_ones 0 L hg⟩
  | first =>
    exact ⟨17,by decide,by decide,by simpa [ExtendedToken.eDormant,DormantSpec.word,
      ActivationKind.delimiter,bitsL,ExtendedToken.word] using E_recover_first L hg⟩
  | pass =>
    exact ⟨20,by decide,by decide,by simpa [ExtendedToken.eDormant,DormantSpec.word,
      ActivationKind.delimiter,bitsL] using E_recover_pass L hg⟩

private theorem pow_succ_ge (n : Nat) : 2^n≤2^(n+1) := by
  rw [Nat.pow_succ]; omega

theorem E_dormant_size (t : ExtendedToken) (s : Nat) (hs : 2≤s) :
    t.kind.reserve s≤t.eDormant.futureSize s := by
  cases t with
  | counter n =>
    simp [ExtendedToken.eDormant,DormantSpec.futureSize,ActivationKind.frame,
      ActivationKind.evenFrame,ActivationKind.demand,ExtendedFrame.actual,ExtendedToken.kind,
      FrameKind.reserve,bval_zeros,List.length_replicate]
    exact Nat.mul_le_mul_right _ (pow_succ_ge n)
  | sealed n =>
    simp [ExtendedToken.eDormant,DormantSpec.futureSize,ActivationKind.frame,
      ActivationKind.evenFrame,ActivationKind.demand,ExtendedFrame.actual,ExtendedToken.kind,
      FrameKind.reserve,bval_zeros,List.length_replicate]
    exact Nat.mul_le_mul_right _ (pow_succ_ge n)
  | second =>
    simp [ExtendedToken.eDormant,DormantSpec.futureSize,ActivationKind.frame,
      ActivationKind.evenFrame,ActivationKind.demand,ExtendedFrame.actual,ExtendedToken.kind,
      FrameKind.reserve,bval]; omega
  | first =>
    simp [ExtendedToken.eDormant,DormantSpec.futureSize,ActivationKind.frame,
      ActivationKind.oddFrame,ActivationKind.demand,ExtendedFrame.actual,ExtendedToken.kind,
      FrameKind.reserve,bval]; omega
  | pass =>
    simp [ExtendedToken.eDormant,DormantSpec.futureSize,ActivationKind.frame,
      ActivationKind.oddFrame,ActivationKind.demand,ExtendedFrame.actual,ExtendedToken.kind,
      FrameKind.reserve,bval]

theorem E_dormant_fresh (t : ExtendedToken) (s : Nat) :
    t.kind.reserve s≤t.eDormant.futureFresh s := by
  cases t with
  | counter n =>
    simp [ExtendedToken.eDormant,DormantSpec.futureFresh,ActivationKind.frame,
      ActivationKind.evenFrame,ExtendedFrame.kind,ExtendedToken.kind,FrameKind.reserve,
      bval_zeros,List.length_replicate]
    exact Nat.mul_le_mul_right _ (pow_succ_ge n)
  | sealed n =>
    simp [ExtendedToken.eDormant,DormantSpec.futureFresh,ActivationKind.frame,
      ActivationKind.evenFrame,ExtendedFrame.kind,ExtendedToken.kind,FrameKind.reserve,
      bval_zeros,List.length_replicate]
    exact Nat.mul_le_mul_right _ (pow_succ_ge n)
  | second =>
    simp [ExtendedToken.eDormant,DormantSpec.futureFresh,ActivationKind.frame,
      ActivationKind.evenFrame,ExtendedFrame.kind,ExtendedToken.kind,FrameKind.reserve,bval]
    omega
  | first =>
    simp [ExtendedToken.eDormant,DormantSpec.futureFresh,ActivationKind.frame,
      ActivationKind.oddFrame,ExtendedFrame.kind,ExtendedToken.kind,FrameKind.reserve,bval]
  | pass =>
    simp [ExtendedToken.eDormant,DormantSpec.futureFresh,ActivationKind.frame,
      ActivationKind.oddFrame,ExtendedFrame.kind,ExtendedToken.kind,FrameKind.reserve,bval]

theorem E_dormant_budget (t : ExtendedToken) (fs : List ExtendedFrame) (bs : List Bool)
    (h : 0<t.kind.reserve (min (extendedSize fs bs) (freshReserve fs bs))) :
    t.kind.reserve (min (extendedSize fs bs) (freshReserve fs bs))≤t.eDormant.budget fs bs := by
  have hs := frame_reserve_pos_ge_two t.kind h
  have h1 := E_dormant_size t (extendedSize fs bs) (by omega)
  have h2 := E_dormant_fresh t (freshReserve fs bs)
  exact Nat.le_min.mpr ⟨Nat.le_trans (t.kind.reserve_mono (Nat.min_le_left _ _)) h1,
    Nat.le_trans (t.kind.reserve_mono (Nat.min_le_right _ _)) h2⟩

def f2SealDormant (n : Nat) : DormantSpec := ⟨.two,List.replicate (n+1) false⟩
def f2PassDormant : DormantSpec := ⟨.two,[true]⟩

theorem F2_seal_dormant (n : Nat) (L : List Nat) (hg : GoodWord L) :
    Feed (13+6*n) ⟨F,L,[2]⟩ (ExtendedToken.sealed n).word
      ⟨F,(f2SealDormant n).word L,[]⟩ := by
  simpa [f2SealDormant,DormantSpec.word,ActivationKind.delimiter,bits_zeros,List.append_assoc]
    using F2_recover_sealed n L hg

theorem F2_pass_dormant (L : List Nat) (hg : GoodWord L) :
    Feed 23 ⟨F,L,[2]⟩ ExtendedToken.pass.word
      ⟨F,f2PassDormant.word L,[]⟩ := by
  simpa [f2PassDormant,DormantSpec.word,ActivationKind.delimiter,bitsL] using F2_recover_pass L hg

theorem F2_seal_budget (n : Nat) (fs : List ExtendedFrame) (bs : List Bool) :
    (FrameKind.sealed n).reserve (min (extendedSize fs bs) (freshReserve fs bs))≤
      (f2SealDormant n).budget fs bs := by
  have h1 := Nat.min_le_left (extendedSize fs bs) (freshReserve fs bs)
  have h2 := Nat.min_le_right (extendedSize fs bs) (freshReserve fs bs)
  unfold DormantSpec.budget
  apply Nat.le_min.mpr
  simp only [f2SealDormant,DormantSpec.futureSize,DormantSpec.futureFresh,ActivationKind.frame,
    bval_zeros,Nat.zero_mod,if_true,List.length_replicate,Nat.add_sub_cancel,
    ActivationKind.evenFrame,ActivationKind.demand,ExtendedFrame.actual,ExtendedFrame.kind,
    FrameKind.reserve,Nat.sub_zero]
  constructor
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.sub_le _ _) h1))
      (Nat.mul_le_mul_right _ (pow_succ_ge n))
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h2 _))
      (Nat.mul_le_mul_right _ (pow_succ_ge n))

theorem F2_pass_budget (fs : List ExtendedFrame) (bs : List Bool) :
    FrameKind.pass.reserve (min (extendedSize fs bs) (freshReserve fs bs))≤
      f2PassDormant.budget fs bs := by
  simp [f2PassDormant,DormantSpec.budget,DormantSpec.futureSize,DormantSpec.futureFresh,
    ActivationKind.frame,ActivationKind.oddFrame,ActivationKind.demand,ExtendedFrame.actual,
    ExtendedFrame.kind,FrameKind.reserve,bval]
  omega

#print axioms E_dormant_create
#print axioms E_dormant_budget
#print axioms F2_seal_budget
#print axioms F2_pass_budget
end H013Separator
