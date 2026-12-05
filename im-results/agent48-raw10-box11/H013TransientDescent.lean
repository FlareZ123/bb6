import H013ExtendedDescent

namespace H013Separator
open Mode

/-- B and D scan alike, including at a zero-length descent. -/
theorem Path.startB_general {k L U M V q}
    (h : Path k ⟨D,L,U⟩ ⟨q,M,V⟩) (hq : q=D ∨ q=B) :
    ∃ q', (q'=D ∨ q'=B) ∧ Path k ⟨B,L,U⟩ ⟨q',M,V⟩ := by
  cases h with
  | nil => exact ⟨B,Or.inr rfl,.nil _⟩
  | cons hs hr => exact ⟨q,hq,.cons hs hr⟩

/-- Descend through the network to the first bottom carry failure,
without making any assumption about the untouched suffix or its reply. -/
theorem extended_descent_aux (n : Nat) (frames : List ExtendedFrame)
    (bs : List Bool) (T U : List Nat) (hT : GoodWord T) (hn : frames.length≤n)
    (hbad : 2^bs.length≤bval bs+2*extendedDemand frames 1) :
    ∃ (ts : List ExtendedToken) (ds : List Bool) (K : Nat) (q : Mode),
      (ts.map ExtendedToken.kind).reverse=frames.map ExtendedFrame.kind ∧
      ds.length=bs.length ∧ bval ds%2=bval bs%2 ∧ 2^ds.length≤bval ds+2 ∧
      (q=D ∨ q=B) ∧
      Path K ⟨D,extendedWord frames (1::bitsL bs++T),U⟩
        ⟨q,1::bitsL ds++T,(ts.map ExtendedToken.word).flatten++U⟩ := by
  induction n generalizing frames bs U with
  | zero =>
    have he : frames=[] := List.length_eq_zero_iff.mp (by omega)
    subst frames
    exact ⟨[],bs,0,D,rfl,rfl,rfl,by simpa [extendedDemand,extendedRadix,radixDemand] using hbad,Or.inl rfl,.nil _⟩
  | succ n ih =>
    cases frames with
    | nil =>
      exact ⟨[],bs,0,D,rfl,rfl,rfl,by simpa [extendedDemand,extendedRadix,radixDemand] using hbad,Or.inl rfl,.nil _⟩
    | cons f rest =>
      have hr : rest.length≤n := by simpa using hn
      cases f with
      | counter xs =>
        have hx := bval_bound xs
        have hp : 0<2^xs.length := Nat.pow_pos (by decide)
        by_cases hfit : bval xs+1<2^xs.length
        · change 2^bs.length≤bval bs+2*extendedDemand rest ((bval xs+1)/2^xs.length) at hbad
          rw [Nat.div_eq_of_lt hfit,extendedDemand_zero] at hbad
          have hb := bval_bound bs
          omega
        · have hm : bval xs+1=2^xs.length := by omega
          have he : xs=List.replicate xs.length true := bval_injective_length
            (by simp) (by have H := bval_ones xs.length; omega)
          have hbad' : 2^bs.length≤bval bs+2*extendedDemand rest 1 := by
            change 2^bs.length≤bval bs+2*extendedDemand rest ((bval xs+1)/2^xs.length) at hbad
            simpa [hm,Nat.div_self hp] using hbad
          let tok := ExtendedToken.counter xs.length
          obtain ⟨ts,ds,K,q,hk,hl,hpar,hmax,hq,hpath⟩ := ih rest bs (tok.word++U) hr hbad'
          have henter : Path (19+4*xs.length)
              ⟨D,counterBlock xs (extendedWord rest (1::bitsL bs++T)),U⟩
              ⟨D,extendedWord rest (1::bitsL bs++T),tok.word++U⟩ := by
            rw [he]
            simpa [tok,ExtendedToken.word,List.append_assoc] using counterBlock_enter xs.length (extendedWord rest (1::bitsL bs++T)) U
          refine ⟨ts++[tok],ds,19+4*xs.length+K,q,?_,hl,hpar,hmax,hq,?_⟩
          · simp [tok,ExtendedToken.kind,ExtendedFrame.kind,hk]
          · simpa [extendedWord,List.append_assoc] using path_append henter hpath
      | sealed xs =>
        have hx := bval_bound xs
        have hp : 0<2^xs.length := Nat.pow_pos (by decide)
        by_cases hfit : bval xs+1<2^xs.length
        · change 2^bs.length≤bval bs+2*extendedDemand rest ((bval xs+1)/2^xs.length) at hbad
          rw [Nat.div_eq_of_lt hfit,extendedDemand_zero] at hbad
          have hb := bval_bound bs
          omega
        · have hm : bval xs+1=2^xs.length := by omega
          have he : xs=List.replicate xs.length true := bval_injective_length
            (by simp) (by have H := bval_ones xs.length; omega)
          have hbad' : 2^bs.length≤bval bs+2*extendedDemand rest 1 := by
            change 2^bs.length≤bval bs+2*extendedDemand rest ((bval xs+1)/2^xs.length) at hbad
            simpa [hm,Nat.div_self hp] using hbad
          let tok := ExtendedToken.sealed xs.length
          obtain ⟨ts,ds,K,q,hk,hl,hpar,hmax,hq,hpath⟩ := ih rest bs (tok.word++U) hr hbad'
          have henter : Path (18+4*xs.length)
              ⟨D,sealBlock xs (extendedWord rest (1::bitsL bs++T)),U⟩
              ⟨B,extendedWord rest (1::bitsL bs++T),tok.word++U⟩ := by
            rw [he]
            simpa [tok,ExtendedToken.word,List.append_assoc] using sealBlock_enter xs.length (extendedWord rest (1::bitsL bs++T)) U
          obtain ⟨q',hq',hpath'⟩ := hpath.startB_general hq
          refine ⟨ts++[tok],ds,18+4*xs.length+K,q',?_,hl,hpar,hmax,hq',?_⟩
          · simp [tok,ExtendedToken.kind,ExtendedFrame.kind,hk]
          · simpa [extendedWord,List.append_assoc] using path_append henter hpath'
      | pass =>
        have hbad' : 2^bs.length≤bval bs+2*extendedDemand rest 1 := hbad
        let tok := ExtendedToken.pass
        obtain ⟨ts,ds,K,q,hk,hl,hpar,hmax,hq,hpath⟩ := ih rest bs (tok.word++U) hr hbad'
        have henter : Path 8 ⟨D,1::0::1::extendedWord rest (1::bitsL bs++T),U⟩
            ⟨B,extendedWord rest (1::bitsL bs++T),tok.word++U⟩ := pass_enter _ _
        obtain ⟨q',hq',hpath'⟩ := hpath.startB_general hq
        refine ⟨ts++[tok],ds,8+K,q',?_,hl,hpar,hmax,hq',?_⟩
        · simp [tok,ExtendedToken.kind,ExtendedFrame.kind,hk]
        · simpa [extendedWord,List.append_assoc] using path_append henter hpath'
      | double =>
        let L := extendedWord rest (1::bitsL bs++T)
        have henter : Path 5 ⟨D,1::0::L,U⟩ ⟨D,L,1::2::U⟩ := by
          simpa [pairs] using pair_scan 1 L U
        by_cases hf : bval bs+2*extendedDemand rest 1<2^bs.length
        · obtain ⟨rest',cs,k,hu,hl,hv,hk,hiter⟩ :=
            extended_binary_range rest 1 bs T hT hf
          have hgood : GoodWord (1::bitsL bs++T) :=
            good_append (L := [1]) (by simp [GoodWord,allowed]) (good_append (bits_good bs) hT)
          have hrun := (hiter.one.sound (inv_D _ (extended_good rest hgood)) (1::2::U)).2
          let M := extendedWord rest' (1::bitsL cs++T)
          have hp : Path k ⟨D,L,1::2::U⟩ ⟨F,M,1::2::U⟩ := by
            simpa [L,M,offer] using hrun
          have hs := hu.demand_add 1
          have hb' : 2^cs.length≤bval cs+2*extendedDemand rest' 1 := by
            rw [hl,hv]
            change 2^bs.length≤bval bs+2*extendedDemand rest (2*1) at hbad
            rw [show 2*1=1+1 by decide,hs] at hbad
            omega
          have hr' : rest'.length≤n := by rw [hu.same_length]; exact hr
          obtain ⟨ts,ds,K,q,hkind,hds,hpar,hmax,hq,hpath⟩ := ih rest' cs (1::1::0::U) hr' hb'
          have H := path_append (path_append (path_append henter hp) (F12_enter M U)) hpath
          refine ⟨ts++[.second],ds,5+k+9+K,q,?_,by omega,by omega,hmax,hq,?_⟩
          · simp [ExtendedToken.kind,ExtendedFrame.kind,hkind,hu.same_kind]
          · simpa [extendedWord,ExtendedToken.word,List.append_assoc,L] using H
        · obtain ⟨ts,ds,K,q,hkind,hl,hpar,hmax,hq,hpath⟩ := ih rest bs (1::2::U) hr (by omega)
          refine ⟨ts++[.first],ds,5+K,q,?_,hl,hpar,hmax,hq,?_⟩
          · simp [ExtendedToken.kind,ExtendedFrame.kind,hkind]
          · simpa [extendedWord,ExtendedToken.word,List.append_assoc,L] using path_append henter hpath


theorem extended_descent (frames : List ExtendedFrame) (bs : List Bool)
    (T U : List Nat) (hT : GoodWord T)
    (hbad : 2^bs.length≤bval bs+2*extendedDemand frames 1) :
    ∃ (ts : List ExtendedToken) (ds : List Bool) (K : Nat) (q : Mode),
      (ts.map ExtendedToken.kind).reverse=frames.map ExtendedFrame.kind ∧
      ds.length=bs.length ∧ bval ds%2=bval bs%2 ∧ 2^ds.length≤bval ds+2 ∧
      (q=D ∨ q=B) ∧
      Path K ⟨D,extendedWord frames (1::bitsL bs++T),U⟩
        ⟨q,1::bitsL ds++T,(ts.map ExtendedToken.word).flatten++U⟩ :=
  extended_descent_aux frames.length frames bs T U hT (Nat.le_refl _) hbad

#print axioms extended_descent

end H013Separator
