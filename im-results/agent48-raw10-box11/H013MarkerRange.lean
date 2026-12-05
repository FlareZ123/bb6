import H013AReturn

namespace H013Separator
open Mode

theorem good_one {L : List Nat} (hi : GoodWord L) : GoodWord (1::L) := by
  intro d hd
  simp only [List.mem_cons] at hd
  rcases hd with hd|hd
  · subst d; simp [allowed]
  · exact hi d hd

/-- Prefixing a successful F normalization by a single 1 leaves the
pending F2 frontier. No additional tail normalization is needed. -/
theorem D1_to_F2 {k L M} (h : OpenRun k ⟨D,L,[]⟩ ⟨F,M,[]⟩)
    (hi : GoodWord L) :
    OpenRun (3+k) ⟨D,1::L,[]⟩ ⟨F,M,[2]⟩ := by
  have hb : OpenRun k ⟨B,L,[]⟩ ⟨F,M,[]⟩ := by
    cases h with
    | step hf hn hr => exact .step (by simp [Frontier]) hn hr
  have ht : OpenRun 0 ⟨F,M,[2]⟩ ⟨F,M,[2]⟩ := .stop (Or.inl (by simp [Frontier]))
  have h' : OpenRun k ⟨B,L,[2]⟩ ⟨F,M,[2]⟩ := by
    have hh := hb.then_offer (show Inv ⟨B,L,[]⟩ from ⟨by simp,hi⟩)
      [2] (show OpenRun 0 (offer ⟨F,M,[]⟩ [2]) ⟨F,M,[2]⟩ from ht)
    rw [Nat.add_zero] at hh
    exact hh
  exact .step (by simp [Frontier]) rfl h'

/-- The pending F2 boundary absorbs the next 12 pair in twenty ordinary
instructions and inserts a 101 marker, for arbitrary farther words. -/
theorem F2_pair_marker (L : List Nat) (hi : GoodWord L) :
    Feed 20 ⟨F,L,[2]⟩ [1,2] ⟨F,1::0::1::L,[]⟩ := by
  have h : OpenRun 20 ⟨F,L,[2,1,2]⟩ ⟨F,1::0::1::L,[]⟩ :=
    .step (s := ⟨F,L,[2,1,2]⟩) (k := 5) (t := ⟨C,5::L,[2]⟩)
      (by simp [Frontier]) rfl
      (.step (k := 5) (t := ⟨D,5::L,[1,0]⟩) (by simp [Frontier]) rfl
        (.step (k := 5) (t := ⟨C,0::1::L,[1,0]⟩) (by simp [Frontier]) rfl
          (.step (k := 4) (t := ⟨E,0::1::L,[0]⟩) (by simp [Frontier]) rfl
            (.step (k := 1) (by simp [Frontier]) rfl
              (.stop (Or.inl (by simp [Frontier])))))))
  exact Feed.complete h ⟨by simp,hi⟩ (by simp) (Or.inl (by simp [Frontier]))

/-- An inserted 101 marker preserves one F normalization and adds a
constant 28 ordinary instructions, unlike the doubling 10 marker. -/
theorem D101_lift {k L M} (h : OpenRun k ⟨D,L,[]⟩ ⟨F,M,[]⟩)
    (hi : GoodWord L) :
    OpenRun (28+k) ⟨D,1::0::1::L,[]⟩ ⟨F,1::0::1::M,[]⟩ := by
  have hM : GoodWord M := (h.sound (inv_D _ hi) []).1.2
  apply (D10_pair_factor _ _ _ (inv_D _ (good_one hi))).mpr
  exact ⟨3+k,20,_,by omega,D1_to_F2 h hi,F2_pair_marker M hM⟩

theorem good_marker {L : List Nat} (hi : GoodWord L) : GoodWord (1::0::1::L) := by
  simpa [pairs] using good_pairs_alt 1 (1::L) (good_one hi)

/-- Lift any number of F normalizations through the 101 marker. -/
theorem FIter.marker_lift {r k L M} (h : FIter r k L M) (hi : GoodWord L) :
    FIter r (28*r+k) (1::0::1::L) (1::0::1::M) := by
  induction h with
  | nil _ => exact .nil _
  | @cons r n m L X M hx hy ih =>
    have hX : GoodWord X := (hx.sound (inv_D _ hi) []).1.2
    have H := FIter.cons (D101_lift hx hi) (ih hX)
    have hc : 28*(r+1)+(n+m) = (28+n)+(28*r+m) := by omega
    rw [hc]
    exact H

/-- The first actual return regime after the initial binary overflow:
one extra 1 halves the effective normalization count relative to the
unmarked case. a+1 is the actual alternating prefix length. -/
theorem A_marker_pair (a k : Nat) {L M : List Nat}
    (h : FIter (2^a) k L M) (hi : GoodWord L) :
    Path (15+49*2^a+k) ⟨A,aWord (a+1) (1::L),[]⟩
      ⟨A,aWord (a+2) (1::M),[]⟩ := by
  have hc := baseCount_spec 0 a
  simp at hc
  have he : 1+baseCount 0 a = 2^a := by omega
  have hh : FIter (1+baseCount 0 a) k L M := by rw [he]; exact h
  obtain ⟨k1,k2,X,hk,h1,h2⟩ := hh.split
  have hg1 := h1.good_end hi
  have hmarked := h2.marker_lift hg1
  obtain ⟨c,hc',hf⟩ := hmarked.feed_pairs 0 a (28*baseCount 0 a+k2) (good_marker hg1)
  simp only [pairs, List.nil_append, Nat.zero_add] at hf
  have hword : pairs 1 0 a ++ (1::0::1::M) = pairs 1 0 (a+1)++1::M := by
    change pairs 1 0 a ++ ([1,0]++1::M) = _
    rw [← List.append_assoc,pairs_append]
    rfl
  rw [hword] at hf
  have hfAll : Feed (20+c) ⟨F,X,[2]⟩ (pairs 1 2 (a+1))
      ⟨F,pairs 1 0 (a+1)++1::M,[]⟩ := (F2_pair_marker X hg1).append hf
  have ho : OpenRun (20+c) ⟨F,X,[2]++pairs 1 2 (a+1)⟩
      ⟨F,pairs 1 0 (a+1)++1::M,[]⟩ := by
    simpa [offer] using hfAll.sound (show Inv ⟨F,X,[2]⟩ from ⟨by simp,hg1⟩)
      (by simp) (Or.inl (by simp [Frontier]))
  have htail : OpenRun ((20+c)+11)
      ⟨F,X,[2]++(pairs 1 2 (a+1)++[1,1,2,1])⟩
      ⟨C,4::1::0::(pairs 1 0 (a+1)++1::M),[]⟩ := by
    simpa [offer,List.append_assoc] using ho.then_offer
      (show Inv ⟨F,X,[2]++pairs 1 2 (a+1)⟩ from ⟨by simp,hg1⟩)
      [1,1,2,1] (by simpa [offer] using F_close_A (pairs 1 0 (a+1)++1::M))
  have hall : OpenRun ((3+k1)+((20+c)+11))
      ⟨D,1::L,pairs 1 2 (a+1)++[1,1,2,1]⟩
      ⟨C,4::1::0::(pairs 1 0 (a+1)++1::M),[]⟩ := by
    simpa [offer] using (D1_to_F2 h1.one hi).then_offer (inv_D _ (good_one hi))
      (pairs 1 2 (a+1)++[1,1,2,1]) (by simpa [offer] using htail)
  have hp : Path ((3+k1)+((20+c)+11))
      ⟨D,1::L,pairs 1 2 (a+1)++[1,1,2,1]⟩
      ⟨C,4::1::0::(pairs 1 0 (a+1)++1::M),[]⟩ := by
    simpa using (hall.sound
      (show Inv ⟨D,1::L,pairs 1 2 (a+1)++[1,1,2,1]⟩ from ⟨by simp,good_one hi⟩) []).2
  have hfinish : Path 2 ⟨C,4::1::0::(pairs 1 0 (a+1)++1::M),[]⟩
      ⟨A,aWord (a+2) (1::M),[]⟩ := .cons (k := 2) rfl (.nil _)
  have hpath := path_append (path_append (path_append
    (A4_return (pairs 1 0 (a+1)++1::L)) (A100_sweep (a+1) (1::L))) hp) hfinish
  have hclock : 13+(10+5*(a+1))+((3+k1)+((20+c)+11))+2 = 15+49*2^a+k := by omega
  rw [hclock] at hpath
  exact hpath

/-- Iterate the actual marked A-section for a geometrically growing number
of base F normalizations. The arbitrary farther word is preserved as
specified by the base iterator, not assumed to be a binary block. -/
theorem A_marker_range (a r k : Nat) {L M : List Nat}
    (h : FIter (baseCount a r) k L M) (hi : GoodWord L) :
    Path (15*r+49*baseCount a r+k)
      ⟨A,aWord (a+1) (1::L),[]⟩ ⟨A,aWord (a+r+1) (1::M),[]⟩ := by
  induction r generalizing a k L M with
  | zero =>
    simp only [baseCount] at h
    cases h
    simpa [baseCount] using (Path.nil ⟨A,aWord (a+1) (1::L),[]⟩)
  | succ r ih =>
    simp only [baseCount] at h
    obtain ⟨k1,k2,X,hk,h1,h2⟩ := h.split
    have hp := A_marker_pair a k1 h1 hi
    have hq := ih (a+1) k2 h2 (h1.good_end hi)
    have hpath := path_append hp hq
    have ha : a+1+r+1 = a+(r+1)+1 := by omega
    rw [ha] at hpath
    have hclock : (15+49*2^a+k1)+(15*r+49*baseCount (a+1) r+k2)
        = 15*(r+1)+49*baseCount a (r+1)+k := by
      simp only [baseCount,Nat.mul_add]
      omega
    rw [hclock] at hpath
    exact hpath

theorem A_marker_binary_range (a r : Nat) (bs : List Bool) (T : List Nat) (hT : GoodWord T)
    (h : bval bs+2*baseCount a r < 2^bs.length) :
    ∃ cs k, cs.length=bs.length ∧ bval cs=bval bs+2*baseCount a r ∧
      k+10*pop cs=92*baseCount a r+15*r+10*pop bs ∧
      Path k ⟨A,aWord (a+1) (1::1::(bitsL bs++T)),[]⟩
        ⟨A,aWord (a+r+1) (1::1::(bitsL cs++T)),[]⟩ := by
  obtain ⟨cs,k,hl,hv,hk,hi⟩ := binary_range_tail (baseCount a r) bs T hT h
  have hg := good_one (good_append (bits_good bs) hT)
  exact ⟨cs,15*r+49*baseCount a r+k,hl,hv,by omega,A_marker_range a r k hi hg⟩

#print axioms D101_lift
#print axioms FIter.marker_lift
#print axioms A_marker_pair
#print axioms A_marker_range
#print axioms A_marker_binary_range
end H013Separator
