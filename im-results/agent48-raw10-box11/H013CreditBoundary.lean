import H013ShadowRoot

namespace H013Separator
open Mode

theorem reserve_A_ordinary_positive (fs : List ExtendedFrame) (bs : List Bool)
    (h : ReserveInvariant fs bs) (hf : 1<extendedSize fs bs) :
    ∃ gs cs K, 0<K ∧ ReserveInvariant gs cs ∧
      extendedSize gs cs=extendedSize fs bs/2 ∧
      Path K ⟨A,4::extendedWord fs (1::bitsL bs),[]⟩
        ⟨A,4::extendedWord gs (1::bitsL cs),[]⟩ := by
  obtain ⟨hw,he,hr⟩ := h
  have hfit : bval bs+2*extendedDemand fs 1<2^bs.length :=
    (extendedSafeLimit_iff fs bs 1).2 (by unfold extendedSize at hf; omega)
  obtain ⟨fs',cs,k,hu,hl,hv,hk,hiter⟩ :=
    extended_binary_range fs 1 bs [] (by simp [GoodWord]) hfit
  have hsub := hu.capacity_sub hl hv
  have hc : extendedSize (.double::fs') cs=extendedSize fs bs/2 := by
    rw [extendedSize_double]
    unfold extendedSize
    omega
  have hinv : ReserveInvariant (.double::fs') cs := by
    refine ⟨by omega,by omega,?_⟩
    rw [hc]
    simp only [List.map_cons,ExtendedFrame.kind,reserveCapacity,FrameKind.reserve,hu.same_kind,hl]
    omega
  have hg := extended_good fs (good_append (L := [1]) (by simp [GoodWord,allowed]) (bits_good bs))
  have H := A_pair_of_FIter 0 k (by simpa using hiter) hg
  exact ⟨.double::fs',cs,15+21*2^0+k,by omega,hinv,hc,by simpa [aWord,pairs,extendedWord] using H⟩


def closeWord : List Nat := [1,1,2,1]

/-- Every recognized configuration is either an A4 root or a
well-budgeted recovery with an explicit continuation stack. -/
inductive CreditRegion : State → Prop where
  | stable (fs : List ExtendedFrame) (bs : List Bool) :
      ReserveInvariant fs bs →
      CreditRegion ⟨A,4::extendedWord fs (1::bitsL bs),[]⟩
  | dormant (outer fs : List ExtendedFrame) (x : DormantSpec) (bs : List Bool) :
      ShadowRootInvariant outer fs x bs →
      CreditRegion ⟨A,4::dormantRootWord outer fs x bs,[]⟩
  | recover (s : RecoveryShape) (ts : List ExtendedToken) (c : Nat) :
      s.valid → s.powered → s.credit c → 0<tokenReserve ts c →
      CreditRegion (offer (s.state []) ((ts.map ExtendedToken.word).flatten++closeWord))

/-- The remaining obstruction types are terminal, not arbitrary
intermediate control states. They are necessary boundaries of this
particular invariant, not asserted halting configurations. -/
inductive CreditBoundary : State → Prop where
  | c0 (fs : List ExtendedFrame) (bs : List Bool) :
      (RecoveryShape.stable .c0 fs bs).valid →
      0<(RecoveryShape.stable .c0 fs bs).budget →
      CreditBoundary (offer ((RecoveryShape.stable .c0 fs bs).state []) closeWord)
  | eUnit (fs : List ExtendedFrame) (bs : List Bool) :
      (RecoveryShape.stable .e fs bs).valid →
      (RecoveryShape.stable .e fs bs).budget=1 →
      CreditBoundary (offer ((RecoveryShape.stable .e fs bs).state []) closeWord)
  | dormantUnit (outer fs : List ExtendedFrame) (x : DormantSpec) (bs : List Bool) :
      (RecoveryShape.dormant outer x fs bs).valid →
      extendedSize outer x.bits=1 → x.rootShadow outer fs bs=1 →
      CreditBoundary (offer ((RecoveryShape.dormant outer x fs bs).state []) closeWord)
  | oddDormant (outer fs : List ExtendedFrame) (x : DormantSpec) (bs : List Bool) :
      (RecoveryShape.dormant outer x fs bs).valid →
      IsDyadic (extendedSize outer x.bits) →
      x.frontier=.e → 1<extendedSize outer x.bits →
      x.rootShadow outer fs bs<extendedSize outer x.bits →
      CreditBoundary (offer ((RecoveryShape.dormant outer x fs bs).state []) closeWord)

theorem dormant_shadow_boundary (outer fs : List ExtendedFrame) (x : DormantSpec)
    (bs : List Bool) (c : Nat) (hv : (RecoveryShape.dormant outer x fs bs).valid)
    (hd : IsDyadic (extendedSize outer x.bits))
    (hc : (RecoveryShape.dormant outer x fs bs).credit c) (hp : 0<c)
    (hn : ¬ 2*((extendedSize outer x.bits+1)/2)≤x.rootShadow outer fs bs) :
    CreditBoundary (offer ((RecoveryShape.dormant outer x fs bs).state []) closeWord) := by
  have H := RecoveryShape.credit_shadow outer fs x bs c hc
  by_cases hq : extendedSize outer x.bits=1
  · exact .dormantUnit outer fs x bs hv hq (by rw [hq] at hn; omega)
  · have hpos : 0<extendedSize outer x.bits := by unfold extendedSize; omega
    have hq' : 1<extendedSize outer x.bits := by omega
    have hround : 2*((extendedSize outer x.bits+1)/2)=extendedSize outer x.bits := by
      obtain ⟨k,hk⟩ := hd
      cases k with
      | zero => simp at hk; contradiction
      | succ k => rw [hk,Nat.pow_succ]; omega
    rw [hround] at hn
    have hodd : x.frontier=.e := by
      by_cases he : bval x.bits%2=0
      · obtain ⟨c0,heq,hb,hm⟩ := hc
        have hdom := hm.2 hq'
        have hsh : x.rootShadow outer fs bs=x.outerBudget outer fs bs := by
          simp [DormantSpec.rootShadow,DormantSpec.rootCredit,DormantSpec.frontier,he,DormantSpec.outerBudget]
        omega
      · simp [DormantSpec.frontier,he]
    exact .oddDormant outer fs x bs hv hd hodd hq' (by omega)

/-- A positive, source-faithful successor always exists unless the
computation is at one of the explicit unresolved terminal frontiers. -/
theorem credit_region_step {s : State} (h : CreditRegion s) :
    CreditBoundary s ∨ ∃ t K, 0<K ∧ Path K s t ∧ CreditRegion t := by
  cases h with
  | stable fs bs hi =>
    by_cases hf : 1<extendedSize fs bs
    · obtain ⟨gs,cs,k,hk,hv,hs,hpath⟩ := reserve_A_ordinary_positive fs bs hi hf
      exact Or.inr ⟨_,k,hk,hpath,.stable gs cs hv⟩
    · have hq : extendedSize fs bs=1 := by unfold extendedSize at *; omega
      obtain ⟨cs,ts,k,hzero,hw,he,hfit,hpos,hpath⟩ := stable_A_enter_recovery fs bs hi hq
      let v := RecoveryShape.stable .c0 [] cs
      let c := min (extendedSize [] cs) (freshReserve [] cs)
      have hv : v.valid := ⟨hw,he⟩
      have hc : v.credit c := ⟨Nat.le_refl _,by simp⟩
      refine Or.inr ⟨_,k,hpos,?_,.recover v ts c hv trivial hc hfit⟩
      simpa [v,RecoveryShape.state,closeWord] using hpath
  | dormant outer fs x bs hi =>
    by_cases hf : 1<extendedSize outer x.bits
    · obtain ⟨gs,y,k,hk,hv,hpath⟩ := shadow_A_ordinary outer fs x bs hi hf
      exact Or.inr ⟨_,k,hk,hpath,.dormant gs fs y bs hv⟩
    · have hq : extendedSize outer x.bits=1 := by unfold extendedSize at *; omega
      obtain ⟨v,ts,c,k,hk,hv,hd,hc,hfit,hpath⟩ := shadow_A_activate outer fs x bs hi hq
      exact Or.inr ⟨_,k,hk,by simpa [closeWord] using hpath,.recover v ts c hv hd hc hfit⟩
  | recover v ts c hv hd hc hfit =>
    cases ts with
    | cons t ts =>
      obtain ⟨w,us,c',k,hk,hw,hpow,hcr,heq,hpath⟩ :=
        recovery_progress_credit v t ts [] closeWord (by simp [GoodWord]) hv hd c hc hfit
      exact Or.inr ⟨_,k,hk,hpath,.recover w us c' hw hpow hcr (heq ▸ hfit)⟩
    | nil =>
      have hp : 0<c := by simpa [tokenReserve,reserveCapacity] using hfit
      have hb := RecoveryShape.credit_le hc hp
      cases v with
      | stable q fs bs =>
        cases q with
        | c0 =>
          exact Or.inl (by simpa using CreditBoundary.c0 fs bs hv (by omega))
        | e =>
          by_cases hB : 2≤(RecoveryShape.stable .e fs bs).budget
          · obtain ⟨hroot,hpath⟩ := shadow_E_close fs bs hv hB
            exact Or.inr ⟨_,13,by decide,by simpa [closeWord] using hpath,.dormant [] fs eCloseDormant bs hroot⟩
          · exact Or.inl (by simpa using CreditBoundary.eUnit fs bs hv (by omega))
        | f2 =>
          obtain ⟨hroot,hpath⟩ := stable_F2_close_invariant fs bs hv (by omega)
          exact Or.inr ⟨_,16,by decide,by simpa [closeWord] using hpath,.stable (.sealed []::fs) bs hroot⟩
        | f =>
          obtain ⟨hroot,hpath⟩ := stable_F_close_invariant fs bs hv (by omega)
          exact Or.inr ⟨_,13,by decide,by simpa [closeWord] using hpath,.stable (.double::fs) bs hroot⟩
      | dormant outer x fs bs =>
        by_cases hm : 2*((extendedSize outer x.bits+1)/2)≤x.rootShadow outer fs bs
        · obtain ⟨hroot,hpath⟩ := shadow_F_close outer fs x bs hv.1 hv.2.1 hv.2.2 hd hm
          exact Or.inr ⟨_,13,by decide,by simpa [closeWord] using hpath,.dormant (.double::outer) fs x bs hroot⟩
        · exact Or.inl (by simpa using dormant_shadow_boundary outer fs x bs c hv hd hc hp hm)

/-- Induction on the *primitive* halt clock does not need a bound on
the recovery stack or on the number of nested activations. -/
theorem credit_halt_boundary (n : Nat) (s : State) (hi : Inv s) (hreg : CreditRegion s)
    (hh : RawHalt n (decode s)) :
    ∃ k t, k≤n ∧ Path k s t ∧ CreditBoundary t := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    rcases credit_region_step hreg with hbad | ⟨t,K,hK,hpath,ht⟩
    · exact ⟨0,s,by omega,.nil _,hbad⟩
    · obtain ⟨hi',hrun⟩ := path_sound hi hpath
      obtain ⟨hKn,hhalt⟩ := rawHalt_after hh hrun
      obtain ⟨k,v,hk,hp,hb⟩ := ih (n-K) (by omega) t hi' ht hhalt
      exact ⟨K+k,v,by omega,path_append hpath hp,hb⟩

def firstCreditRoot : State :=
  ⟨A,4::extendedWord [.double] (1::bitsL [false,true,false,false]),[]⟩

theorem firstCreditRoot_region : CreditRegion firstCreditRoot :=
  .stable [.double] [false,true,false,false] (by
    refine ⟨by decide,by decide,?_⟩
    decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem firstCreditRoot_run : run 432 (decode start)=some (decode firstCreditRoot) := by decide

theorem firstCreditRoot_inv : Inv firstCreditRoot := by
  refine ⟨by simp [firstCreditRoot],?_⟩
  exact good_append (L := [4]) (by simp [GoodWord,allowed]) (extended_good [.double] (good_one (bits_good [false,true,false,false])))

/-- Every possible blank-tape halt must cross one of the four explicit
credit boundaries after the certified 432-step startup. This is a
reduction of H013, not yet its nonhalting certificate. -/
theorem blank_halt_credit_boundary (n : Nat) (hh : RawHalt n (decode start)) :
    ∃ k t, k≤n ∧ run k (decode start)=some (decode t) ∧ CreditBoundary t := by
  obtain ⟨hkn,hhalt⟩ := rawHalt_after hh firstCreditRoot_run
  obtain ⟨k,t,hk,hpath,hbad⟩ := credit_halt_boundary (n-432) firstCreditRoot
    firstCreditRoot_inv firstCreditRoot_region hhalt
  have hrun := (path_sound firstCreditRoot_inv hpath).2
  refine ⟨432+k,t,by omega,?_,hbad⟩
  rw [run_add,firstCreditRoot_run]
  exact hrun

#print axioms credit_region_step
#print axioms credit_halt_boundary
#print axioms firstCreditRoot_run
#print axioms blank_halt_credit_boundary
end H013Separator
