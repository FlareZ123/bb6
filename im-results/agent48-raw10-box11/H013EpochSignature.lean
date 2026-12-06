import H013ExceptionSignature

namespace H013Separator
open Mode

/-- Newly added A4 doublers contribute the low bits of the original
capacity, least significant first: zero is first child, one is second. -/
def aExceptionBits : Nat → Nat → List ExtendedToken
  | _,0 => []
  | s,n+1 => (if s%2=0 then .first else .second)::aExceptionBits (s/2) n

theorem A_ordinary_signature (fs : List ExtendedFrame) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T) (hf : 1<extendedSize fs bs) :
    ∃ gs cs K, 0<K ∧ cs.length=bs.length ∧ bval cs%2=bval bs%2 ∧
      extendedSize gs cs=extendedSize fs bs/2 ∧
      exceptionSignature gs cs=exceptionSignature fs bs++aExceptionBits (extendedSize fs bs) 1 ∧
      Path K ⟨A,4::extendedWord fs (1::(bitsL bs++T)),[]⟩
        ⟨A,4::extendedWord gs (1::(bitsL cs++T)),[]⟩ := by
  have hfit : bval bs+2*extendedDemand fs 1<2^bs.length :=
    (extendedSafeLimit_iff fs bs 1).2 (by unfold extendedSize at hf; omega)
  obtain ⟨us,cs,k,hu,hl,hv,hk,hiter⟩ :=
    extended_binary_range fs 1 bs T hT hfit
  have hsize : extendedSize us cs+1=extendedSize fs bs := by
    have H := hu.capacity_sub hl hv
    unfold extendedSize
    omega
  have hsig := hu.exceptionSignature_eq hl hv
  have hg := extended_good fs (good_one (good_append (bits_good bs) hT))
  have H := A_pair_of_FIter 0 k (by simpa using hiter) hg
  refine ⟨.double::us,cs,15+21*2^0+k,by omega,hl,by omega,?_,?_,?_⟩
  · rw [extendedSize_double]
    omega
  · have hp : (extendedSize us cs%2=0) ↔ ¬ (extendedSize fs bs%2=0) := by omega
    by_cases h : extendedSize fs bs%2=0
    · have h' : ¬ extendedSize us cs%2=0 := by omega
      simp [exceptionSignature,hsig,aExceptionBits,h,h']
    · have h' : extendedSize us cs%2=0 := by omega
      simp [exceptionSignature,hsig,aExceptionBits,h,h']
  · simpa [aWord,pairs,extendedWord] using H

/-- Execute n ordinary A4 pairs, with exact signature and remaining
capacity. The width and parity of the local bottom are unchanged. -/
theorem A_range_signature (n : Nat) (fs : List ExtendedFrame) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T) (hf : 2^n≤extendedSize fs bs) :
    ∃ gs cs K, cs.length=bs.length ∧ bval cs%2=bval bs%2 ∧
      extendedSize gs cs=extendedSize fs bs/2^n ∧
      exceptionSignature gs cs=exceptionSignature fs bs++aExceptionBits (extendedSize fs bs) n ∧
      Path K ⟨A,4::extendedWord fs (1::(bitsL bs++T)),[]⟩
        ⟨A,4::extendedWord gs (1::(bitsL cs++T)),[]⟩ := by
  induction n generalizing fs bs with
  | zero =>
    exact ⟨fs,bs,0,rfl,rfl,by simp,by simp [aExceptionBits],.nil _⟩
  | succ n ih =>
    have hpow := Nat.two_pow_pos n
    have h2 : 1<extendedSize fs bs := by rw [Nat.pow_succ] at hf; omega
    obtain ⟨us,ds,k,hk,hl,hp,hsize,hsig,hpath⟩ := A_ordinary_signature fs bs T hT h2
    have hf' : 2^n≤extendedSize us ds := by rw [hsize]; rw [Nat.pow_succ] at hf; omega
    obtain ⟨gs,cs,j,hl',hp',hs',ht',hp''⟩ := ih us ds hf'
    refine ⟨gs,cs,k+j,by omega,by omega,?_,?_,path_append hpath hp''⟩
    · rw [hs',hsize,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm 2]
    · rw [ht',hsig,hsize,aExceptionBits,aExceptionBits,List.append_assoc]
      rfl

/-- From a saturated stable A4 root, the authentic reset continuation
is the full signature, rather than an arbitrary list with the same kinds. -/
theorem stable_A_exact_reset (fs : List ExtendedFrame) (bs : List Bool)
    (hw : 0<bs.length) (he : bval bs%2=0) (hs : extendedSize fs bs=1) :
    ∃ K, 0<K ∧ Path K ⟨A,4::extendedWord fs (1::bitsL bs),[]⟩
      (offer (recoveryState .c0 (extendedWord [] (1::bitsL (List.replicate (bs.length+1) false))))
        (((exceptionSignature fs bs).map ExtendedToken.word).flatten++closeWord)) := by
  have hbad : 2^bs.length≤bval bs+2*extendedDemand fs 1 := by
    by_cases hsafe : bval bs+2*extendedDemand fs 1<2^bs.length
    · have H := (extendedSafeLimit_iff fs bs 1).1 hsafe
      unfold extendedSize at hs
      omega
    · omega
  obtain ⟨ts,ds,k,q,ht,hl,hp,hmax,hq,hpath⟩ :=
    extended_descent_signature fs bs [] closeWord (by simp [GoodWord]) hbad
  have hd : 0<ds.length := by omega
  have hde : bval ds%2=0 := by omega
  let V := (ts.map ExtendedToken.word).flatten++closeWord
  obtain ⟨j,hp'⟩ := even_bottom_exception ds V hd hde hmax
  have hp'' : Path j ⟨q,1::bitsL ds,V⟩ ⟨C,List.replicate (ds.length+1) 4,0::V⟩ := by
    rcases hq with rfl|rfl
    · exact hp'
    · exact hp'.startB_of_C
  let W := extendedWord fs (1::bitsL bs)
  have hstart := path_append (A4_return W) (A100_sweep 0 W)
  have hdesc : Path k ⟨D,W,closeWord⟩ ⟨q,1::bitsL ds,V⟩ := by
    simpa [W,V] using hpath
  refine ⟨23+k+j,by omega,?_⟩
  have H := path_append (path_append hstart hdesc) hp''
  rw [hl] at H
  simpa [W,V,ht,offer,recoveryState,extendedWord,bits_zeros,closeWord,Nat.add_assoc] using H

/-- The entire A4 epoch up to the C0 reset has a fixed token list
computed from the starting phases, followed by the binary low bits of
the starting capacity. This is a source theorem for all widths/depths. -/
theorem stable_A_epoch_exact_tokens (fs : List ExtendedFrame) (bs : List Bool)
    (hw : 0<bs.length) (he : bval bs%2=0)
    (n : Nat) (hn : 2^n≤extendedSize fs bs)
    (hn' : extendedSize fs bs<2^(n+1)) :
    ∃ K, 0<K ∧ Path K ⟨A,4::extendedWord fs (1::bitsL bs),[]⟩
      (offer (recoveryState .c0 (extendedWord [] (1::bitsL (List.replicate (bs.length+1) false))))
        ((((exceptionSignature fs bs++aExceptionBits (extendedSize fs bs) n)).map ExtendedToken.word).flatten++closeWord)) := by
  obtain ⟨gs,cs,k,hl,hp,hsize,hsig,hpath⟩ := A_range_signature n fs bs [] (by simp [GoodWord]) hn
  have hs : extendedSize gs cs=1 := by
    rw [hsize]
    have hpow := Nat.two_pow_pos n
    rw [Nat.pow_succ] at hn'
    have hdiv := (Nat.div_lt_iff_lt_mul hpow).2 (show extendedSize fs bs<2*2^n by omega)
    have hdiv' := (Nat.le_div_iff_mul_le hpow).2 (show 1*2^n≤extendedSize fs bs by simpa using hn)
    omega
  obtain ⟨j,hj,hreset⟩ := stable_A_exact_reset gs cs (by omega) (by omega) hs
  rw [hl,hsig] at hreset
  exact ⟨k+j,by omega,path_append (by simpa using hpath) hreset⟩

#print axioms A_ordinary_signature
#print axioms A_range_signature
#print axioms stable_A_exact_reset
#print axioms stable_A_epoch_exact_tokens
end H013Separator
