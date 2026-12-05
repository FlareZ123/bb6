import H013NestedCarry

namespace H013Separator
open Mode

/-- After the 12 stream, the fixed right suffix 1121 closes the A return.
It prepends 410 to the current left word. -/
theorem F_close_A (L : List Nat) :
    OpenRun 11 ⟨F,L,[1,1,2,1]⟩ ⟨C,4::1::0::L,[]⟩ := by
  exact .step (s := ⟨F,L,[1,1,2,1]⟩) (k := 2)
    (t := ⟨C,0::L,[1,2,1]⟩) (by simp [Frontier]) rfl
    (.step (k := 4) (t := ⟨E,0::L,[2,1]⟩) (by simp [Frontier]) rfl
      (.step (k := 3) (t := ⟨E,1::0::L,[1]⟩) (by simp [Frontier]) rfl
        (.step (k := 2) (by simp [Frontier]) rfl
          (.stop (Or.inl (by simp [Frontier]))))))

/-- Left word at the short A4 return immediately preceding the long sweep. -/
def aWord (a : Nat) (L : List Nat) : List Nat := 4::(pairs 1 0 a ++ L)

/-- A pair of actual A returns, with the full ordinary clock, from any
sequence of 2^a F-returning tail normalizations. This is a closed path,
not an iteration of independently prepared F configurations. -/
theorem A_pair_of_FIter (a k : Nat) {L M : List Nat}
    (h : FIter (2^a) k L M) (hi : GoodWord L) :
    Path (15+21*2^a+k) ⟨A,aWord a L,[]⟩ ⟨A,aWord (a+1) M,[]⟩ := by
  have hc := baseCount_spec 0 a
  simp at hc
  have he : 1+baseCount 0 a = 2^a := by omega
  have hh : FIter (1+baseCount 0 a) k L M := by rw [he]; exact h
  obtain ⟨k1,k2,X,hk,h1,h2⟩ := hh.split
  have hg1 := h1.good_end hi
  obtain ⟨c,hc',hf⟩ := h2.feed_pairs 0 a k2 hg1
  simp only [pairs, List.nil_append, Nat.zero_add] at hf
  have hg : GoodWord (pairs 1 0 a++M) := good_pairs_alt a M (h.good_end hi)
  have ho : OpenRun c ⟨F,X,pairs 1 2 a⟩ ⟨F,pairs 1 0 a++M,[]⟩ := by
    simpa [offer] using hf.sound (show Inv ⟨F,X,[]⟩ from ⟨by simp,hg1⟩)
      (by simp) (Or.inl (by simp [Frontier]))
  have htail : OpenRun (c+11) ⟨F,X,pairs 1 2 a++[1,1,2,1]⟩
      ⟨C,4::1::0::(pairs 1 0 a++M),[]⟩ := by
    simpa [offer] using ho.then_offer (show Inv ⟨F,X,pairs 1 2 a⟩ from ⟨by simp,hg1⟩)
      [1,1,2,1] (by simpa [offer] using F_close_A (pairs 1 0 a++M))
  have hall : OpenRun (k1+(c+11)) ⟨D,L,pairs 1 2 a++[1,1,2,1]⟩
      ⟨C,4::1::0::(pairs 1 0 a++M),[]⟩ := by
    simpa [offer] using h1.one.then_offer (inv_D L hi)
      (pairs 1 2 a++[1,1,2,1]) (by simpa [offer] using htail)
  have hp : Path (k1+(c+11)) ⟨D,L,pairs 1 2 a++[1,1,2,1]⟩
      ⟨C,4::1::0::(pairs 1 0 a++M),[]⟩ := by
    simpa using (hall.sound (show Inv ⟨D,L,pairs 1 2 a++[1,1,2,1]⟩ from ⟨by simp,hi⟩) []).2
  have hfinish : Path 2 ⟨C,4::1::0::(pairs 1 0 a++M),[]⟩
      ⟨A,aWord (a+1) M,[]⟩ := .cons (k := 2) rfl (.nil _)
  have hpath := path_append (path_append (path_append (A4_return (pairs 1 0 a++L))
    (A100_sweep a L)) hp) hfinish
  have hclock : 13+(10+5*a)+(k1+(c+11))+2 = 15+21*2^a+k := by omega
  rw [hclock] at hpath
  exact hpath

/-- The actual closed A-return sequence increases the alternating prefix by
r pairs and consumes exactly baseCount a r tail normalizations. -/
theorem A_range_of_FIter (a r k : Nat) {L M : List Nat}
    (h : FIter (baseCount a r) k L M) (hi : GoodWord L) :
    Path (15*r+21*baseCount a r+k)
      ⟨A,aWord a L,[]⟩ ⟨A,aWord (a+r) M,[]⟩ := by
  induction r generalizing a k L M with
  | zero =>
    simp only [baseCount] at h
    cases h
    simpa [baseCount] using (Path.nil ⟨A,aWord a L,[]⟩)
  | succ r ih =>
    simp only [baseCount] at h
    obtain ⟨k1,k2,X,hk,h1,h2⟩ := h.split
    have hp := A_pair_of_FIter a k1 h1 hi
    have hq := ih (a+1) k2 h2 (h1.good_end hi)
    have hpath := path_append hp hq
    have ha : a+1+r = a+(r+1) := by omega
    rw [ha] at hpath
    have hclock : (15+21*2^a+k1)+(15*r+21*baseCount (a+1) r+k2)
        = 15*(r+1)+21*baseCount a (r+1)+k := by
      simp only [baseCount,Nat.mul_add]
      omega
    rw [hclock] at hpath
    exact hpath

/-- Actual A-to-A binary range, universally preserving the arbitrary farther
good-word suffix. The exact clock includes all setup and closing instructions. -/
theorem A_binary_range (a r : Nat) (bs : List Bool) (T : List Nat) (hT : GoodWord T)
    (h : bval bs+2*baseCount a r < 2^bs.length) :
    ∃ cs k, cs.length=bs.length ∧ bval cs=bval bs+2*baseCount a r ∧
      k+10*pop cs=64*baseCount a r+15*r+10*pop bs ∧
      Path k ⟨A,aWord a (1::(bitsL bs++T)),[]⟩
        ⟨A,aWord (a+r) (1::(bitsL cs++T)),[]⟩ := by
  obtain ⟨cs,k,hl,hv,hk,hi⟩ := binary_range_tail (baseCount a r) bs T hT h
  have hg : GoodWord (1::(bitsL bs++T)) := by
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with hd|hd
    · subst d; simp [allowed]
    · exact good_append (bits_good bs) hT d hd
  refine ⟨cs,15*r+21*baseCount a r+k,hl,hv,by omega,?_⟩
  exact A_range_of_FIter a r k hi hg

#print axioms A_pair_of_FIter
#print axioms A_range_of_FIter
#print axioms A_binary_range
end H013Separator
