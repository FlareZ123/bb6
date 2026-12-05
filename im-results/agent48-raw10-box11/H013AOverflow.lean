import H013MarkerRange

namespace H013Separator
open Mode

/-- A C0 boundary after a maximal even counter accepts 12, creating a
new low counter bit and the F2 marker. The farther word is arbitrary. -/
theorem C0_pair_recover (T : List Nat) (hi : GoodWord T) :
    Feed 31 ⟨C,4::4::T,[0]⟩ [1,2] ⟨F,1::4::0::0::T,[2]⟩ := by
  have h : OpenRun 31 ⟨C,4::4::T,[0,1,2]⟩ ⟨F,1::4::0::0::T,[2]⟩ :=
    .step (s := ⟨C,4::4::T,[0,1,2]⟩) (k := 1) (t := ⟨D,4::4::T,[2,2]⟩)
      (by simp [Frontier]) rfl
      (.step (k := 5) (t := ⟨C,0::0::4::T,[2,2]⟩) (by simp [Frontier]) rfl
        (.step (k := 5) (t := ⟨D,0::0::4::T,[1,0,2]⟩) (by simp [Frontier]) rfl
          (.step (k := 2) (t := ⟨D,0::4::T,[1,1,0,2]⟩) (by simp [Frontier]) rfl
            (.step (k := 2) (t := ⟨D,4::T,[1,1,1,0,2]⟩) (by simp [Frontier]) rfl
              (.step (k := 5) (t := ⟨C,0::0::T,[1,1,1,0,2]⟩) (by simp [Frontier]) rfl
                (.step (k := 4) (t := ⟨E,0::0::T,[1,1,0,2]⟩) (by simp [Frontier]) rfl
                  (.step (k := 2) (t := ⟨C,4::0::0::T,[1,0,2]⟩) (by simp [Frontier]) rfl
                    (.step (k := 4) (t := ⟨E,4::0::0::T,[0,2]⟩) (by simp [Frontier]) rfl
                      (.step (k := 1) (by simp [Frontier]) rfl
                        (.stop (Or.inl (by simp [Frontier]))))))))))))
  have hg : GoodWord (4::4::T) := by
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with hd|hd|hd
    · subst d; simp [allowed]
    · subst d; simp [allowed]
    · exact hi d hd
  exact Feed.complete h ⟨by simp,hg⟩ (by simp) (Or.inl (by simp [Frontier]))

def firstSeed (n : Nat) := 1::4::0::0::List.replicate n 4

theorem firstSeed_good (n : Nat) : GoodWord (firstSeed n) := by
  intro d hd
  simp only [firstSeed,List.mem_cons] at hd
  rcases hd with hd|hd|hd|hd|hd
  · subst d; simp [allowed]
  · subst d; simp [allowed]
  · subst d; simp [allowed]
  · subst d; simp [allowed]
  · have he := List.eq_of_mem_replicate hd
    subst d; simp [allowed]

/-- The actual closed A-return pair crosses the maximal even counter.
It inserts the extra 1 of the marked regime, provided the remaining
base iterations fit the expanded counter. Not a prepared F-only path. -/
theorem A_first_overflow (a n k : Nat) {M : List Nat}
    (h : FIter (baseCount 0 a) k (firstSeed n) M) :
    Path (127+10*n+49*baseCount 0 a+k)
      ⟨A,aWord (a+2) (1::4::pairs 0 0 n),[]⟩
      ⟨A,aWord (a+2) (1::M),[]⟩ := by
  have hg : GoodWord (List.replicate n 4) := by
    intro d hd
    have he := List.eq_of_mem_replicate hd
    subst d
    simp [allowed]
  have hmax : GoodWord (1::4::pairs 0 0 n) := by
    apply good_one
    intro d hd
    rcases List.mem_cons.mp hd with hd|hd
    · subst d; simp [allowed]
    · exact good_pairs_zero n [] (by simp [GoodWord]) d (by simpa using hd)
  have he := even_overflow n
  have h1 := C0_pair_recover (List.replicate n 4) hg
  have h2 := F2_pair_marker (firstSeed n) (firstSeed_good n)
  have hmark := h.marker_lift (firstSeed_good n)
  obtain ⟨c,hc,hf⟩ := hmark.feed_pairs 0 a (28*baseCount 0 a+k) (good_marker (firstSeed_good n))
  simp only [pairs,List.nil_append,Nat.zero_add] at hf
  have hword : pairs 1 0 a ++ (1::0::1::M) = pairs 1 0 (a+1)++1::M := by
    change pairs 1 0 a ++ ([1,0]++1::M) = _
    rw [← List.append_assoc,pairs_append]
    rfl
  rw [hword] at hf
  have hfAll : Feed (31+(20+c)) ⟨C,List.replicate (n+2) 4,[0]⟩ (pairs 1 2 (a+2))
      ⟨F,pairs 1 0 (a+1)++1::M,[]⟩ := by
    simpa [firstSeed,List.replicate_succ,pairs] using h1.append (h2.append hf)
  have hi : Inv ⟨C,List.replicate (n+2) 4,[0]⟩ := by
    refine ⟨by simp,?_⟩
    intro d hd
    have eq := List.eq_of_mem_replicate hd
    subst d
    simp [allowed]
  have ho : OpenRun (31+(20+c))
      ⟨C,List.replicate (n+2) 4,[0]++pairs 1 2 (a+2)⟩
      ⟨F,pairs 1 0 (a+1)++1::M,[]⟩ := by
    simpa [offer] using hfAll.sound hi (by simp) (Or.inl (by simp [Frontier]))
  have htail : OpenRun ((31+(20+c))+11)
      ⟨C,List.replicate (n+2) 4,[0]++(pairs 1 2 (a+2)++[1,1,2,1])⟩
      ⟨C,4::1::0::(pairs 1 0 (a+1)++1::M),[]⟩ := by
    simpa [offer,List.append_assoc] using ho.then_offer
      (show Inv ⟨C,List.replicate (n+2) 4,[0]++pairs 1 2 (a+2)⟩ from ⟨by simp,hi.2⟩)
      [1,1,2,1] (by simpa [offer] using F_close_A (pairs 1 0 (a+1)++1::M))
  have hall : OpenRun ((30+10*n)+((31+(20+c))+11))
      ⟨D,1::4::pairs 0 0 n,pairs 1 2 (a+2)++[1,1,2,1]⟩
      ⟨C,4::1::0::(pairs 1 0 (a+1)++1::M),[]⟩ := by
    simpa [offer] using he.then_offer (inv_D _ hmax)
      (pairs 1 2 (a+2)++[1,1,2,1]) (by simpa [offer] using htail)
  have hp : Path ((30+10*n)+((31+(20+c))+11))
      ⟨D,1::4::pairs 0 0 n,pairs 1 2 (a+2)++[1,1,2,1]⟩
      ⟨C,4::1::0::(pairs 1 0 (a+1)++1::M),[]⟩ := by
    simpa using (hall.sound
      (show Inv ⟨D,1::4::pairs 0 0 n,pairs 1 2 (a+2)++[1,1,2,1]⟩ from ⟨by simp,hmax⟩) []).2
  have hfinish : Path 2 ⟨C,4::1::0::(pairs 1 0 (a+1)++1::M),[]⟩
      ⟨A,aWord (a+2) (1::M),[]⟩ := .cons (k := 2) rfl (.nil _)
  have hpath := path_append (path_append (path_append
    (A4_return (pairs 1 0 (a+2)++1::4::pairs 0 0 n))
    (A100_sweep (a+2) (1::4::pairs 0 0 n))) hp) hfinish
  have hclock : 13+(10+5*(a+2))+((30+10*n)+((31+(20+c))+11))+2 =
      127+10*n+49*baseCount 0 a+k := by omega
  rw [hclock] at hpath
  exact hpath

#print axioms C0_pair_recover
#print axioms A_first_overflow
end H013Separator
