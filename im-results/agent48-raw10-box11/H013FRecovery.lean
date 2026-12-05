import H013ExtendedDescent

namespace H013Separator
open Mode

/-- An odd run of right ones followed by zero leaves F, after
installing an arbitrary run of fours. No tail call is required. -/
theorem C_odd_ones_F (n : Nat) (L : List Nat) :
    OpenRun (5+6*n) ⟨C,L,pairs 1 1 n++[1,0]⟩
      ⟨F,1::(List.replicate n 4++L),[]⟩ := by
  induction n generalizing L with
  | zero =>
    exact .step (k := 4) (t := ⟨E,L,[0]⟩) (by simp [Frontier,pairs]) rfl
      (.step (k := 1) (by simp [Frontier]) rfl (.stop (Or.inl (by simp [Frontier]))))
  | succ n ih =>
    have H := ih (4::L)
    have he : List.replicate n 4++4::L=List.replicate (n+1) 4++L := by
      rw [List.replicate_succ',List.append_assoc]; rfl
    rw [he] at H
    rw [show 5+6*(n+1)=4+(2+(5+6*n)) by omega]
    exact .step (k := 4) (t := ⟨E,L,1::(pairs 1 1 n++[1,0])⟩) (by simp [Frontier,pairs]) rfl
      (.step (k := 2) (by simp [Frontier]) rfl H)

private theorem pairs_ones_count (n : Nat) :
    pairs 1 1 n=List.replicate (2*n) 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairs,ih,Nat.mul_succ,List.replicate_succ]

private theorem ones_tail (n : Nat) :
    pairs 1 1 n++[1,0]=1::(pairs 1 1 n++[0]) := by
  rw [pairs_ones_count]
  calc
    List.replicate (2*n) 1++[1,0] = (List.replicate (2*n) 1++[1])++[0] := by simp
    _ = List.replicate (2*n+1) 1++[0] := by rw [List.replicate_succ']
    _ = 1::(List.replicate (2*n) 1++[0]) := by simp [List.replicate_succ]

theorem F_recover_ones (n : Nat) (L : List Nat) (hi : GoodWord L) :
    Feed (7+6*n) ⟨F,L,[]⟩ (pairs 1 1 (n+1)++[0])
      ⟨F,1::(List.replicate n 4++0::L),[]⟩ := by
  have H := C_odd_ones_F n (0::L)
  rw [ones_tail] at H
  have h : OpenRun (2+(5+6*n)) ⟨F,L,pairs 1 1 (n+1)++[0]⟩
      ⟨F,1::(List.replicate n 4++0::L),[]⟩ :=
    .step (k := 2) (by simp [Frontier,pairs]) rfl H
  rw [show 2+(5+6*n)=7+6*n by omega] at h
  exact Feed.complete (by simpa [offer] using h) ⟨by simp,hi⟩ (by simp) (Or.inl (by simp [Frontier]))

theorem F2_recover_ones (n : Nat) (L : List Nat) (hi : GoodWord L) :
    Feed (10+6*n) ⟨F,L,[2]⟩ (pairs 1 1 (n+1)++[0])
      ⟨F,1::(List.replicate n 4++5::L),[]⟩ := by
  have H := C_odd_ones_F n (5::L)
  rw [ones_tail] at H
  have h : OpenRun (5+(5+6*n)) ⟨F,L,2::(pairs 1 1 (n+1)++[0])⟩
      ⟨F,1::(List.replicate n 4++5::L),[]⟩ :=
    .step (k := 5) (by simp [Frontier,pairs]) rfl H
  rw [show 5+(5+6*n)=10+6*n by omega] at h
  exact Feed.complete (by simpa [offer] using h) ⟨by simp,hi⟩ (by simp) (Or.inl (by simp [Frontier]))

theorem F2_recover_first (L : List Nat) (hi : GoodWord L) :
    Feed 20 ⟨F,L,[2]⟩ [1,2] ⟨F,1::0::1::L,[]⟩ := by
  have h : OpenRun 20 ⟨F,L,[2,1,2]⟩ ⟨F,1::0::1::L,[]⟩ :=
    .step (k := 5) (t := ⟨C,5::L,[2]⟩) (by simp [Frontier]) rfl
      (.step (k := 5) (t := ⟨D,5::L,[1,0]⟩) (by simp [Frontier]) rfl
        (.step (k := 5) (t := ⟨C,0::1::L,[1,0]⟩) (by simp [Frontier]) rfl
          (.step (k := 4) (t := ⟨E,0::1::L,[0]⟩) (by simp [Frontier]) rfl
            (.step (k := 1) (by simp [Frontier]) rfl (.stop (Or.inl (by simp [Frontier])))))))
  exact Feed.complete h ⟨by simp,hi⟩ (by simp) (Or.inl (by simp [Frontier]))

private theorem counter_token_pairs (n : Nat) :
    (ExtendedToken.counter n).word=pairs 1 1 (n+2)++[0] := by
  simp only [ExtendedToken.word,pairs_ones_count]
  rw [show 2*(n+2)=2*n+3+1 by omega, @List.replicate_succ' (2*n+3) Nat 1]
  simp [List.append_assoc]

private theorem seal_token_pairs (n : Nat) :
    (ExtendedToken.sealed n).word=2::(pairs 1 1 (n+1)++[0]) := by
  simp [ExtendedToken.word,pairs_ones_count,Nat.mul_add]

theorem sealBlock_zero_word (n : Nat) (L : List Nat) :
    sealBlock (List.replicate n false) L=1::(List.replicate n 4++5::L) := by
  cases n with
  | zero => rfl
  | succ n =>
    have H := sealBits_zeros n
    rw [List.replicate_succ] at H
    simp [sealBlock,List.replicate_succ,H,List.append_assoc]

theorem counterBlock_zero_word (n : Nat) (L : List Nat) :
    counterBlock (List.replicate n false) L=1::(List.replicate (n+1) 4++0::L) := by
  simp [counterBlock,bits_zeros,List.replicate_succ]

/-- Every non-first token at F restores an ordinary network frame,
without making any farther normalization call. -/
theorem F_token_counter (n : Nat) (L : List Nat) (hi : GoodWord L) :
    Feed (7+6*(n+1)) ⟨F,L,[]⟩ (ExtendedToken.counter n).word
      ⟨F,counterBlock (List.replicate n false) L,[]⟩ := by
  rw [counter_token_pairs,counterBlock_zero_word]
  exact F_recover_ones (n+1) L hi

theorem F_token_second (L : List Nat) (hi : GoodWord L) :
    Feed 7 ⟨F,L,[]⟩ ExtendedToken.second.word ⟨F,1::0::L,[]⟩ :=
  F_recover_ones 0 L hi

theorem F_token_sealed (n : Nat) (L : List Nat) (hi : GoodWord L) :
    Feed (10+6*n) ⟨F,L,[]⟩ (ExtendedToken.sealed n).word
      ⟨F,sealBlock (List.replicate n false) L,[]⟩ := by
  rw [seal_token_pairs,sealBlock_zero_word]
  have h : Feed 0 ⟨F,L,[]⟩ [2] ⟨F,L,[2]⟩ := by
    exact Feed.complete (.stop (Or.inl (by simp [Frontier,offer]))) ⟨by simp,hi⟩ (by simp) (Or.inl (by simp [Frontier]))
  simpa using h.append (F2_recover_ones n L hi)

theorem F_token_pass (L : List Nat) (hi : GoodWord L) :
    Feed 20 ⟨F,L,[]⟩ ExtendedToken.pass.word ⟨F,1::0::1::L,[]⟩ := by
  have h : Feed 0 ⟨F,L,[]⟩ [2] ⟨F,L,[2]⟩ := by
    exact Feed.complete (.stop (Or.inl (by simp [Frontier,offer]))) ⟨by simp,hi⟩ (by simp) (Or.inl (by simp [Frontier]))
  simpa [ExtendedToken.word] using h.append (F2_recover_first L hi)

/-- Positive capacity size = ordinary safe limit + 1. Its frame laws
are exact even when a doubler's arithmetic demand saturates. -/
def extendedSize (frames : List ExtendedFrame) (bs : List Bool) : Nat :=
  extendedSafeLimit frames bs+1

private theorem size_div_aux (c d x p : Nat) (hp : 0<p)
    (h : ∀ r, r≤c ↔ (x+r)/p≤d) :
    c+1+x=p*(d+1) := by
  have h1 := (h c).1 (Nat.le_refl c)
  have h2 : ¬ (x+(c+1))/p≤d := by
    intro ht
    have H := (h (c+1)).2 ht
    omega
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hp] at h1
  have h3 : ¬ x+(c+1)<(d+1)*p := by
    intro H
    apply h2
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp).2 H)
  simp only [Nat.succ_eq_add_one] at h1
  rw [Nat.mul_comm (d+1) p] at h1 h3
  omega

theorem extendedSize_counter (xs : List Bool) (frames : List ExtendedFrame) (bs : List Bool) :
    extendedSize (.counter xs::frames) bs+bval xs=2^xs.length*extendedSize frames bs := by
  have h (r : Nat) : r≤extendedSafeLimit (.counter xs::frames) bs ↔
      (bval xs+r)/2^xs.length≤extendedSafeLimit frames bs := by
    rw [← extendedSafeLimit_iff,← extendedSafeLimit_iff]
    rfl
  exact size_div_aux _ _ _ _ (Nat.pow_pos (by decide)) h

theorem extendedSize_sealed (xs : List Bool) (frames : List ExtendedFrame) (bs : List Bool) :
    extendedSize (.sealed xs::frames) bs+bval xs=2^xs.length*extendedSize frames bs := by
  have h (r : Nat) : r≤extendedSafeLimit (.sealed xs::frames) bs ↔
      (bval xs+r)/2^xs.length≤extendedSafeLimit frames bs := by
    rw [← extendedSafeLimit_iff,← extendedSafeLimit_iff]
    rfl
  exact size_div_aux _ _ _ _ (Nat.pow_pos (by decide)) h

theorem extendedSize_double (frames : List ExtendedFrame) (bs : List Bool) :
    extendedSize (.double::frames) bs=(extendedSize frames bs+1)/2 := by
  have h (r : Nat) : r≤extendedSafeLimit (.double::frames) bs ↔
      2*r≤extendedSafeLimit frames bs := by
    rw [← extendedSafeLimit_iff,← extendedSafeLimit_iff]
    rfl
  have h1 := (h (extendedSafeLimit (.double::frames) bs)).1 (Nat.le_refl _)
  have h2 := (h (extendedSafeLimit frames bs/2)).2 (by omega)
  unfold extendedSize
  omega

theorem extendedSize_pass (frames : List ExtendedFrame) (bs : List Bool) :
    extendedSize (.pass::frames) bs=extendedSize frames bs := rfl

/-- Arithmetic budget for any remaining token sequence after F has
been recovered. Zero is absorbing. A first token costs one F call
and doubles, hence floor(s/2); second doubles without debit. -/
def fRecoverySize : List ExtendedToken → Nat → Nat
  | [],s => s
  | .counter n::rest,s => fRecoverySize rest (2^n*s)
  | .sealed n::rest,s => fRecoverySize rest (2^n*s)
  | .first::rest,s => fRecoverySize rest (s/2)
  | .second::rest,s => fRecoverySize rest ((s+1)/2)
  | .pass::rest,s => fRecoverySize rest s

theorem fRecoverySize_zero (ts : List ExtendedToken) : fRecoverySize ts 0=0 := by
  induction ts with
  | nil => rfl
  | cons t rest ih => cases t <;> simp [fRecoverySize,ih]

/-- An arbitrarily long mixed suffix is recovered to an extended network
with a precisely computed capacity and the same even bottom width.
The only premise is positive final arithmetic budget, not token count. -/
theorem F_recover_tokens (ts : List ExtendedToken) (frames : List ExtendedFrame)
    (bs : List Bool) (T : List Nat) (hT : GoodWord T)
    (hfit : 0<fRecoverySize ts (extendedSize frames bs)) :
    ∃ frames' cs K, cs.length=bs.length ∧ bval cs%2=bval bs%2 ∧
      extendedSize frames' cs=fRecoverySize ts (extendedSize frames bs) ∧
      Feed K ⟨F,extendedWord frames (1::(bitsL bs++T)),[]⟩
        (ts.map ExtendedToken.word).flatten
        ⟨F,extendedWord frames' (1::(bitsL cs++T)),[]⟩ := by
  induction ts generalizing frames bs with
  | nil => exact ⟨frames,bs,0,rfl,rfl,rfl,.nil _⟩
  | cons tok rest ih =>
    let L := extendedWord frames (1::(bitsL bs++T))
    have hg : GoodWord L := extended_good frames
      (good_append (L := [1]) (by simp [GoodWord,allowed]) (good_append (bits_good bs) hT))
    cases tok with
    | counter n =>
      let fs := ExtendedFrame.counter (List.replicate n false)::frames
      have hs := extendedSize_counter (List.replicate n false) frames bs
      simp only [bval_zeros,Nat.add_zero,List.length_replicate] at hs
      have hf : 0<fRecoverySize rest (extendedSize fs bs) := by
        simpa [fs,hs,fRecoverySize] using hfit
      obtain ⟨fs',cs,K,hl,hv,hcap,hpath⟩ := ih fs bs hf
      have h := F_token_counter n L hg
      exact ⟨fs',cs,_,hl,hv,by simpa [fs,hs,fRecoverySize] using hcap,
        by simpa [fs,L,extendedWord] using h.append hpath⟩
    | sealed n =>
      let fs := ExtendedFrame.sealed (List.replicate n false)::frames
      have hs := extendedSize_sealed (List.replicate n false) frames bs
      simp only [bval_zeros,Nat.add_zero,List.length_replicate] at hs
      have hf : 0<fRecoverySize rest (extendedSize fs bs) := by
        simpa [fs,hs,fRecoverySize] using hfit
      obtain ⟨fs',cs,K,hl,hv,hcap,hpath⟩ := ih fs bs hf
      have h := F_token_sealed n L hg
      exact ⟨fs',cs,_,hl,hv,by simpa [fs,hs,fRecoverySize] using hcap,
        by simpa [fs,L,extendedWord] using h.append hpath⟩
    | second =>
      let fs := ExtendedFrame.double::frames
      have hs := extendedSize_double frames bs
      have hf : 0<fRecoverySize rest (extendedSize fs bs) := by
        simpa [fs,hs,fRecoverySize] using hfit
      obtain ⟨fs',cs,K,hl,hv,hcap,hpath⟩ := ih fs bs hf
      have h := F_token_second L hg
      exact ⟨fs',cs,_,hl,hv,by simpa [fs,hs,fRecoverySize] using hcap,
        by simpa [fs,L,extendedWord] using h.append hpath⟩
    | pass =>
      let fs := ExtendedFrame.pass::frames
      have hf : 0<fRecoverySize rest (extendedSize fs bs) := by
        simpa [fs,extendedSize_pass,fRecoverySize] using hfit
      obtain ⟨fs',cs,K,hl,hv,hcap,hpath⟩ := ih fs bs hf
      have h := F_token_pass L hg
      exact ⟨fs',cs,_,hl,hv,by simpa [fs,extendedSize_pass,fRecoverySize] using hcap,
        by simpa [fs,L,extendedWord] using h.append hpath⟩
    | first =>
      have hsize : 2≤extendedSize frames bs := by
        by_cases h : 2≤extendedSize frames bs
        · exact h
        · have h0 : extendedSize frames bs/2=0 := by omega
          simp [fRecoverySize,h0,fRecoverySize_zero] at hfit
      have hsafe : bval bs+2*extendedDemand frames 1<2^bs.length :=
        (extendedSafeLimit_iff frames bs 1).2 (by unfold extendedSize at hsize; omega)
      obtain ⟨us,ds,k,hu,hl,hv,hk,hiter⟩ := extended_binary_range frames 1 bs T hT hsafe
      have h := F_pair_prepend hiter.one hg
      have hc := hu.capacity_sub hl hv
      let fs := ExtendedFrame.double::us
      have hs : extendedSize fs ds=extendedSize frames bs/2 := by
        rw [show fs=ExtendedFrame.double::us from rfl,extendedSize_double]
        unfold extendedSize
        omega
      have hf : 0<fRecoverySize rest (extendedSize fs ds) := by
        simpa [hs,fRecoverySize] using hfit
      obtain ⟨fs',cs,K,hl',hv',hcap,hpath⟩ := ih fs ds hf
      exact ⟨fs',cs,_,by omega,by omega,by simpa [hs,fRecoverySize] using hcap,
        by simpa [fs,L,extendedWord,ExtendedToken.word] using h.append hpath⟩

#print axioms F_recover_ones
#print axioms F2_recover_ones
#print axioms F2_recover_first
#print axioms extendedSize_counter
#print axioms extendedSize_double
#print axioms F_recover_tokens

end H013Separator
