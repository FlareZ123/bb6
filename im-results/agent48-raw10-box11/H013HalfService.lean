import H013FreshReserve

namespace H013Separator
open Mode

/-- Two C replies are the internal implementation of a stable F service.
This direction is not true for an arbitrary word returning F: the ordinary
extended grammar is essential. -/
private theorem half_pair {i j L M N}
    (h : OpenRun i ⟨D,L,[]⟩ ⟨C,M,[]⟩)
    (g : OpenRun j ⟨D,M,[]⟩ ⟨C,N,[]⟩) :
    NormIter Reply.c 2 (i+j) L N := by
  simpa [Reply.state] using
    (NormIter.cons (r := Reply.c) h (.cons g (.nil N)))

theorem extended_head_one (fs : List ExtendedFrame) (L : List Nat) :
    extendedWord fs (1::L)=1::(extendedWord fs (1::L)).tail := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    cases f with
    | counter xs => rfl
    | sealed xs => cases xs <;> rfl
    | double => rfl
    | pass => rfl

theorem extended_half_good (fs : List ExtendedFrame) {L : List Nat}
    (h : GoodWord L) : GoodWord (extendedWord fs (1::L)).tail := by
  have H := extended_good fs (good_one h)
  rw [extended_head_one fs L] at H
  intro d hd
  exact H d (List.mem_cons_of_mem _ hd)

private theorem half_counter_step {bs cs a} (hb : bump bs=some (a,cs))
    {L : List Nat} (hi : GoodWord L) :
    NormIter Reply.c 2 (20+10*a) (counterBlock bs L).tail (counterBlock cs L).tail := by
  have h0 := good_append (L := [0]) (by simp [GoodWord,allowed]) hi
  have hg := good_append (bits_good bs) h0
  have h1 := binary_carry 0 (bitsL bs++0::L) hg
  have h2 := D_zero_power_C 1 (5+10*a) (bump_open_tail hb (0::L) h0) hg
  have H := half_pair h1 h2
  rw [show 20+10*a=(5+10*0)+(10*1+(5+10*a)) by omega]
  simpa [counterBlock,pairs,List.append_assoc] using H

private theorem half_counter_wrap (n : Nat) {k L M}
    (h : OpenRun k ⟨D,L,[]⟩ ⟨F,M,[]⟩) (hi : GoodWord L) :
    NormIter Reply.c 2 (19+10*n+k)
      (counterBlock (List.replicate n true) L).tail
      (counterBlock (List.replicate n false) M).tail := by
  have h0 := good_append (L := [0]) (by simp [GoodWord,allowed]) hi
  have h1 := binary_carry 0 (pairs 0 0 n++0::L) (good_pairs_zero n _ h0)
  have h2 := D_zero_power_C (n+1) (4+k) (D0_lift_F h hi) h0
  have H := half_pair h1 h2
  rw [show 19+10*n+k=(5+10*0)+(10*(n+1)+(4+k)) by omega]
  simpa [counterBlock,bits_ones,bits_zeros,pairs,List.replicate_succ] using H

private theorem half_sealed_step {bs cs a} (hb : bump bs=some (a,cs))
    {L : List Nat} (hi : GoodWord L) :
    NormIter Reply.c 2 (20+10*a) (sealBlock bs L).tail (sealBlock cs L).tail := by
  have hl := (bump_spec hb).1
  cases bs with
  | nil => simp [bump] at hb
  | cons b bs =>
    cases cs with
    | nil => simp at hl
    | cons c cs =>
      have hg := good_append (sealBits_good (b::bs)) hi
      have h1 := binary_carry 0 (sealBits (b::bs)++L) hg
      have h2 := D_zero_power_C 1 (5+10*a) (bump_seal_open hb L hi) hg
      have H := half_pair h1 h2
      rw [show 20+10*a=(5+10*0)+(10*1+(5+10*a)) by omega]
      simpa [sealBlock,pairs,List.append_assoc] using H

private theorem half_sealed_wrap (n : Nat) {k L M}
    (h : OpenRun k ⟨D,L,[]⟩ ⟨F,M,[]⟩) (hi : GoodWord L) :
    NormIter Reply.c 2 (15+10*n+k)
      (sealBlock (List.replicate n true) L).tail
      (sealBlock (List.replicate n false) M).tail := by
  cases n with
  | zero =>
    have h1 : OpenRun 5 ⟨D,5::L,[]⟩ ⟨C,0::1::L,[]⟩ :=
      .step (by simp [Frontier]) rfl (.stop (Or.inl (by simp [Frontier])))
    have H := half_pair h1 (D01_lift_F h hi)
    rw [show 15+10*0+k=5+(10+k) by omega]
    simpa [sealBlock] using H
  | succ n =>
    have h0 := good_append (L := [0,1]) (by simp [GoodWord,allowed]) hi
    have h1 := binary_carry 0 (pairs 0 0 n++0::1::L) (good_pairs_zero n _ h0)
    have h2 := D_zero_power_C (n+1) (10+k) (D01_lift_F h hi) h0
    have H := half_pair h1 h2
    rw [show 15+10*(n+1)+k=(5+10*0)+(10*(n+1)+(10+k)) by omega]
    simp only [List.replicate_succ,sealBlock,List.tail_cons]
    have ho := sealBits_ones n
    have hz := sealBits_zeros n
    rw [List.replicate_succ] at ho hz
    rw [ho,hz]
    simpa [pairs,List.append_assoc,List.replicate_succ] using H

/-- Half-service of one ordinary/ sealed counter frame, for exactly the
same tail demand and phase update as its stable F service. -/
theorem half_counter_once (sealed : Bool) (bs : List Bool) {k L M}
    (ht : FIter ((bval bs+1)/2^bs.length) k L M) (hi : GoodWord L) :
    ∃ cs K, cs.length=bs.length ∧ bval cs=(bval bs+1)%2^bs.length ∧
      NormIter Reply.c 2 K
        ((if sealed then sealBlock bs L else counterBlock bs L).tail)
        ((if sealed then sealBlock cs M else counterBlock cs M).tail) := by
  by_cases hfit : bval bs+1<2^bs.length
  · rw [Nat.div_eq_of_lt hfit] at ht
    cases ht
    obtain ⟨a,cs,hb⟩ := bump_exists hfit
    obtain ⟨hl,hv,hp⟩ := bump_spec hb
    refine ⟨cs,20+10*a,hl,by rw [Nat.mod_eq_of_lt hfit,hv],?_⟩
    cases sealed
    · simpa using half_counter_step hb hi
    · simpa using half_sealed_step hb hi
  · have hm : bval bs+1=2^bs.length := by have H := bval_bound bs; omega
    rw [hm,Nat.div_self (Nat.pow_pos (by decide))] at ht
    have hb : bs=List.replicate bs.length true := bval_injective_length
      (by simp) (by have H := bval_ones bs.length; omega)
    refine ⟨List.replicate bs.length false, if sealed then 15+10*bs.length+k else 19+10*bs.length+k,
      by simp,by simp [hm,bval_zeros],?_⟩
    cases sealed
    · simp only [Bool.false_eq_true,if_false]
      have H := half_counter_wrap bs.length ht.one hi
      rwa [← hb] at H
    · simp only [if_true]
      have H := half_sealed_wrap bs.length ht.one hi
      rwa [← hb] at H

/-- Full two-call C service on the tail of *any* stable extended F network.
No restriction to an ordinary C-chain or a zero-valued bottom is needed.
The frames and bit phases are precisely the usual one-F-call update. -/
theorem extended_half_once (fs : List ExtendedFrame) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T)
    (hfit : bval bs+2*extendedDemand fs 1<2^bs.length) :
    ∃ gs cs K, ExtendedUpdate fs 1 gs ∧ cs.length=bs.length ∧
      bval cs=bval bs+2*extendedDemand fs 1 ∧
      NormIter Reply.c 2 K
        (extendedWord fs (1::(bitsL bs++T))).tail
        (extendedWord gs (1::(bitsL cs++T))).tail := by
  cases fs with
  | nil =>
    obtain ⟨cs,k,hl,hv,hk,ht⟩ := binary_norm_range 2 bs T hT
      (by simpa [extendedDemand,extendedRadix,radixDemand] using hfit)
    exact ⟨[],cs,k,.nil _,hl,by simpa [extendedDemand,extendedRadix,radixDemand] using hv,ht⟩
  | cons f rest =>
    let L := extendedWord rest (1::(bitsL bs++T))
    have hg : GoodWord L := extended_good rest (good_one (good_append (bits_good bs) hT))
    cases f with
    | counter xs =>
      let q := (bval xs+1)/2^xs.length
      change bval bs+2*extendedDemand rest q<2^bs.length at hfit
      obtain ⟨us,cs,k,hu,hl,hv,hk,ht⟩ := extended_binary_range rest q bs T hT hfit
      obtain ⟨ys,K,hy,hv',hp⟩ := half_counter_once false xs ht hg
      exact ⟨.counter ys::us,cs,K,.counter hy hv' hu,hl,hv,by simpa [L,extendedWord] using hp⟩
    | sealed xs =>
      let q := (bval xs+1)/2^xs.length
      change bval bs+2*extendedDemand rest q<2^bs.length at hfit
      obtain ⟨us,cs,k,hu,hl,hv,hk,ht⟩ := extended_binary_range rest q bs T hT hfit
      obtain ⟨ys,K,hy,hv',hp⟩ := half_counter_once true xs ht hg
      exact ⟨.sealed ys::us,cs,K,.sealed hy hv' hu,hl,hv,by simpa [L,extendedWord] using hp⟩
    | double =>
      change bval bs+2*extendedDemand rest 2<2^bs.length at hfit
      obtain ⟨us,cs,k,hu,hl,hv,hk,ht⟩ := extended_binary_range rest 2 bs T hT hfit
      obtain ⟨i,j,X,hij,h1,h2⟩ := (show FIter (1+1) k L
        (extendedWord us (1::(bitsL cs++T))) from ht).split
      have hg' := (h1.one.sound (inv_D _ hg) []).1.2
      have H := half_pair (D0_lift_F h1.one hg) (D0_lift_F h2.one hg')
      exact ⟨.double::us,cs,_,.double hu,hl,hv,by simpa [L,extendedWord] using H⟩
    | pass =>
      change bval bs+2*extendedDemand rest 1<2^bs.length at hfit
      obtain ⟨us,cs,k,hu,hl,hv,hk,ht⟩ := extended_binary_range rest 1 bs T hT hfit
      let M := extendedWord us (1::(bitsL cs++T))
      have h1 := D01_lift_F ht.one hg
      have h2 : OpenRun 5 ⟨D,5::M,[]⟩ ⟨C,0::1::M,[]⟩ :=
        .step (by simp [Frontier]) rfl (.stop (Or.inl (by simp [Frontier])))
      have H := half_pair h1 h2
      exact ⟨.pass::us,cs,_,.pass hu,hl,hv,by simpa [L,M,extendedWord] using H⟩

/-- C0 continuation over arbitrary stable extended words, including
ordinary, sealed, double and pass outer frames. The remaining F capacity
is exactly debited by one, irrespective of how many C layers are encoded. -/
theorem C0_extended_first (fs : List ExtendedFrame) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T) (hfit : 1<extendedSize fs bs) :
    ∃ gs cs K, cs.length=bs.length ∧ bval cs%2=bval bs%2 ∧
      freshReserve gs cs=freshReserve fs bs ∧
      extendedSize gs cs+1=extendedSize fs bs ∧
      Feed K ⟨C,(extendedWord fs (1::(bitsL bs++T))).tail,[0]⟩
        [1,2] ⟨F,extendedWord gs (1::(bitsL cs++T)),[2]⟩ := by
  have hsafe := (extendedSafeLimit_iff fs bs 1).2 (by unfold extendedSize at hfit; omega)
  obtain ⟨gs,cs,k,hu,hl,hv,ht⟩ := extended_half_once fs bs T hT hsafe
  have H := C0_recover_first ht.tail (extended_half_good fs (good_append (bits_good bs) hT))
  have hs := hu.capacity_sub hl hv
  refine ⟨gs,cs,11+k,hl,by omega,hu.freshReserve_eq hl,by unfold extendedSize; omega,?_⟩
  rw [← extended_head_one gs (bitsL cs++T)] at H
  exact H

#print axioms half_counter_once
#print axioms extended_half_once
#print axioms C0_extended_first

end H013Separator
