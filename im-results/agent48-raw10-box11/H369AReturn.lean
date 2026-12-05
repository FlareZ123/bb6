import H369NestedCarry

namespace H369Separator
open Mode

/-- The entire transferred (12)^a stream consumes 2^a tail
normalizations. The initial D normalization is included in c. -/
theorem FIter.closed_prefix_stream (a k : Nat) {L M : List Nat}
    (h : FIter (2^a) k L M) (hi : GoodWord L) :
    ∃ c, c+5*a+21=21*2^a+k ∧
      OpenRun c ⟨D,L,pairs 1 2 a⟩ ⟨F,pairs 1 0 a++M,[]⟩ := by
  have hc := baseCount_spec 0 a
  simp at hc
  have he : 1+baseCount 0 a = 2^a := by omega
  have hh : FIter (1+baseCount 0 a) k L M := by rw [he]; exact h
  obtain ⟨k1,k2,X,hk,h1,h2⟩ := hh.split
  have hg1 := h1.good_end hi
  obtain ⟨c,hc',hf⟩ := h2.feed_pairs 0 a k2 hg1
  simp only [pairs, List.nil_append, Nat.zero_add] at hf
  have ho : OpenRun c ⟨F,X,pairs 1 2 a⟩ ⟨F,pairs 1 0 a++M,[]⟩ := by
    simpa [offer] using hf.sound (show Inv ⟨F,X,[]⟩ from ⟨by simp,hg1⟩)
      (by simp) (Or.inl (by simp [Frontier]))
  refine ⟨k1+c,by omega,?_⟩
  simpa [offer] using h1.one.then_offer (inv_D L hi) (pairs 1 2 a)
    (by simpa [offer] using ho)

theorem A_alt_sweep (a : Nat) (L : List Nat) :
    Path (3+5*a) ⟨A,pairs 1 0 a++L,[]⟩ ⟨D,L,pairs 1 2 a++[1]⟩ :=
  .cons (k := 3) (t := ⟨D,pairs 1 0 a++L,[1]⟩) rfl (pair_scan a L [1])

theorem A_zero_alt_sweep (a : Nat) (L : List Nat) :
    Path (5+5*a) ⟨A,0::(pairs 1 0 a++L),[]⟩ ⟨D,L,pairs 1 2 a++[1,1]⟩ := by
  have hp : Path (3+(2+5*a)) ⟨A,0::(pairs 1 0 a++L),[]⟩ ⟨D,L,pairs 1 2 a++[1,1]⟩ :=
    .cons (s := ⟨A,0::(pairs 1 0 a++L),[]⟩) (k := 3) (t := ⟨D,0::(pairs 1 0 a++L),[1]⟩) rfl
      (.cons (k := 2) (t := ⟨D,pairs 1 0 a++L,[1,1]⟩) rfl (pair_scan a L [1,1]))
  rw [← Nat.add_assoc] at hp
  exact hp

/-- The first alternating return: prepend zero, preserving the prefix length. -/
theorem A_alt_first (a k : Nat) {L M : List Nat}
    (h : FIter (2^a) k L M) (hi : GoodWord L) :
    ∃ n, n+14=21*2^a+k ∧
      Path n ⟨A,pairs 1 0 a++L,[]⟩ ⟨A,0::(pairs 1 0 a++M),[]⟩ := by
  obtain ⟨c,hc,hs⟩ := h.closed_prefix_stream a k hi
  have hclose : OpenRun 2 ⟨F,pairs 1 0 a++M,[1]⟩ ⟨C,0::(pairs 1 0 a++M),[]⟩ :=
    .step (by simp [Frontier]) rfl (.stop (Or.inl (by simp [Frontier])))
  have hall : OpenRun (c+2) ⟨D,L,pairs 1 2 a++[1]⟩
      ⟨C,0::(pairs 1 0 a++M),[]⟩ := by
    simpa [offer] using hs.then_offer
      (show Inv ⟨D,L,pairs 1 2 a⟩ from ⟨by simp,hi⟩) [1] (by simpa [offer] using hclose)
  have hp : Path (c+2) ⟨D,L,pairs 1 2 a++[1]⟩ ⟨C,0::(pairs 1 0 a++M),[]⟩ := by
    simpa using (hall.sound (show Inv ⟨D,L,pairs 1 2 a++[1]⟩ from ⟨by simp,hi⟩) []).2
  have hlast : Path 2 ⟨C,0::(pairs 1 0 a++M),[]⟩ ⟨A,0::(pairs 1 0 a++M),[]⟩ :=
    .cons (k := 2) rfl (.nil _)
  exact ⟨(3+5*a)+(c+2)+2,by omega,path_append (path_append (A_alt_sweep a L) hp) hlast⟩

/-- The next alternating return: 0(10)^a becomes (10)^(a+1). -/
theorem A_alt_second (a k : Nat) {L M : List Nat}
    (h : FIter (2^a) k L M) (hi : GoodWord L) :
    ∃ n, n+9=21*2^a+k ∧
      Path n ⟨A,0::(pairs 1 0 a++L),[]⟩ ⟨A,pairs 1 0 (a+1)++M,[]⟩ := by
  obtain ⟨c,hc,hs⟩ := h.closed_prefix_stream a k hi
  have hclose : OpenRun 6 ⟨F,pairs 1 0 a++M,[1,1]⟩ ⟨E,0::(pairs 1 0 a++M),[]⟩ :=
    .step (k := 2) (t := ⟨C,0::(pairs 1 0 a++M),[1]⟩) (by simp [Frontier]) rfl
      (.step (k := 4) (by simp [Frontier]) rfl (.stop (Or.inl (by simp [Frontier]))))
  have hall : OpenRun (c+6) ⟨D,L,pairs 1 2 a++[1,1]⟩
      ⟨E,0::(pairs 1 0 a++M),[]⟩ := by
    simpa [offer] using hs.then_offer
      (show Inv ⟨D,L,pairs 1 2 a⟩ from ⟨by simp,hi⟩) [1,1] (by simpa [offer] using hclose)
  have hp : Path (c+6) ⟨D,L,pairs 1 2 a++[1,1]⟩ ⟨E,0::(pairs 1 0 a++M),[]⟩ := by
    simpa using (hall.sound (show Inv ⟨D,L,pairs 1 2 a++[1,1]⟩ from ⟨by simp,hi⟩) []).2
  have hlast : Path 1 ⟨E,0::(pairs 1 0 a++M),[]⟩ ⟨A,pairs 1 0 (a+1)++M,[]⟩ :=
    .cons (k := 1) rfl (.nil _)
  exact ⟨(5+5*a)+(c+6)+1,by omega,path_append (path_append (A_zero_alt_sweep a L) hp) hlast⟩

/-- A pair of actual closed A returns consumes twice 2^a normalizations. -/
theorem A_alt_pair (a k : Nat) {L M : List Nat}
    (h : FIter (2*2^a) k L M) (hi : GoodWord L) :
    ∃ n, n+23=42*2^a+k ∧
      Path n ⟨A,pairs 1 0 a++L,[]⟩ ⟨A,pairs 1 0 (a+1)++M,[]⟩ := by
  have hh : FIter (2^a+2^a) k L M := by
    rw [show 2^a+2^a=2*2^a by omega]
    exact h
  obtain ⟨k1,k2,X,hk,h1,h2⟩ := hh.split
  obtain ⟨n1,hc1,hp⟩ := A_alt_first a k1 h1 hi
  obtain ⟨n2,hc2,hq⟩ := A_alt_second a k2 h2 (h1.good_end hi)
  exact ⟨n1+n2,by omega,path_append hp hq⟩

/-- The actual closed alternating return sequence grows its prefix by r
pairs and consumes 2*baseCount a r tail normalizations. -/
theorem A_alt_range (a r k : Nat) {L M : List Nat}
    (h : FIter (2*baseCount a r) k L M) (hi : GoodWord L) :
    ∃ n, n+23*r=42*baseCount a r+k ∧
      Path n ⟨A,pairs 1 0 a++L,[]⟩ ⟨A,pairs 1 0 (a+r)++M,[]⟩ := by
  induction r generalizing a k L M with
  | zero =>
    simp only [baseCount,Nat.mul_zero] at h
    cases h
    exact ⟨0,by simp [baseCount],by simpa using (Path.nil ⟨A,pairs 1 0 a++L,[]⟩)⟩
  | succ r ih =>
    simp only [baseCount,Nat.mul_add] at h
    obtain ⟨k1,k2,X,hk,h1,h2⟩ := h.split
    obtain ⟨n1,hc1,hp⟩ := A_alt_pair a k1 h1 hi
    obtain ⟨n2,hc2,hq⟩ := ih (a+1) k2 h2 (h1.good_end hi)
    have hpath := path_append hp hq
    have ha : a+1+r = a+(r+1) := by omega
    rw [ha] at hpath
    refine ⟨n1+n2,?_,hpath⟩
    simp only [baseCount,Nat.mul_add]
    omega

/-- An exact range on H369's actual alternating A-section, preserving
an arbitrary farther good-word suffix. -/
theorem A_alt_binary_range (a r : Nat) (bs : List Bool) (T : List Nat) (hT : GoodWord T)
    (h : bval bs+4*baseCount a r < 2^bs.length) :
    ∃ cs n, cs.length=bs.length ∧ bval cs=bval bs+4*baseCount a r ∧
      n+23*r+10*pop cs=128*baseCount a r+10*pop bs ∧
      Path n ⟨A,pairs 1 0 a++1::(bitsL bs++T),[]⟩
        ⟨A,pairs 1 0 (a+r)++1::(bitsL cs++T),[]⟩ := by
  obtain ⟨cs,k,hl,hv,hk,hi⟩ := binary_range_tail (2*baseCount a r) bs T hT (by omega)
  have hg : GoodWord (1::(bitsL bs++T)) := by
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with hd|hd
    · subst d; simp [allowed]
    · exact good_append (bits_good bs) hT d hd
  obtain ⟨n,hn,hpath⟩ := A_alt_range a r k hi hg
  exact ⟨cs,n,hl,by omega,by omega,hpath⟩

#print axioms A_alt_first
#print axioms A_alt_second
#print axioms A_alt_pair
#print axioms A_alt_range
#print axioms A_alt_binary_range
end H369Separator
