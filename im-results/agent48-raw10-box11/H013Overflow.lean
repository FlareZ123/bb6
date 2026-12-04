import H013BinaryCarry

namespace H013Separator
open Mode

theorem overflow_recover_110 (T : List Nat) (hT : GoodWord T) :
    Feed 33 ⟨C,4::4::T,[0]⟩ [1, 1, 0] ⟨C,0::1::4::0::0::T,[0]⟩ := by
  have hi : Inv ⟨C,4::4::T,[0]⟩ := by
    simp [Inv,GoodWord,allowed] at hT ⊢
    exact hT
  have p11 : OpenRun 0 ⟨C,0::1::4::0::0::T,[0]⟩ ⟨C,0::1::4::0::0::T,[0]⟩ := .stop (Or.inl (by simp [Frontier]))
  have p10 : OpenRun 2 ⟨F,1::4::0::0::T,[1, 0]⟩ ⟨C,0::1::4::0::0::T,[0]⟩ := .step (by simp [Frontier]) rfl p11
  have p9 : OpenRun 3 ⟨E,4::0::0::T,[0, 1, 0]⟩ ⟨C,0::1::4::0::0::T,[0]⟩ := .step (by simp [Frontier]) rfl p10
  have p8 : OpenRun 7 ⟨C,4::0::0::T,[1, 0, 1, 0]⟩ ⟨C,0::1::4::0::0::T,[0]⟩ := .step (by simp [Frontier]) rfl p9
  have p7 : OpenRun 9 ⟨E,0::0::T,[1, 1, 0, 1, 0]⟩ ⟨C,0::1::4::0::0::T,[0]⟩ := .step (by simp [Frontier]) rfl p8
  have p6 : OpenRun 13 ⟨C,0::0::T,[1, 1, 1, 0, 1, 0]⟩ ⟨C,0::1::4::0::0::T,[0]⟩ := .step (by simp [Frontier]) rfl p7
  have p5 : OpenRun 18 ⟨D,4::T,[1, 1, 1, 0, 1, 0]⟩ ⟨C,0::1::4::0::0::T,[0]⟩ := .step (by simp [Frontier]) rfl p6
  have p4 : OpenRun 20 ⟨D,0::4::T,[1, 1, 0, 1, 0]⟩ ⟨C,0::1::4::0::0::T,[0]⟩ := .step (by simp [Frontier]) rfl p5
  have p3 : OpenRun 22 ⟨D,0::0::4::T,[1, 0, 1, 0]⟩ ⟨C,0::1::4::0::0::T,[0]⟩ := .step (by simp [Frontier]) rfl p4
  have p2 : OpenRun 27 ⟨C,0::0::4::T,[2, 1, 0]⟩ ⟨C,0::1::4::0::0::T,[0]⟩ := .step (by simp [Frontier]) rfl p3
  have p1 : OpenRun 32 ⟨D,4::4::T,[2, 1, 0]⟩ ⟨C,0::1::4::0::0::T,[0]⟩ := .step (by simp [Frontier]) rfl p2
  have p0 : OpenRun 33 ⟨C,4::4::T,[0, 1, 1, 0]⟩ ⟨C,0::1::4::0::0::T,[0]⟩ := .step (by simp [Frontier]) rfl p1
  exact Feed.complete p0 hi (by simp) (Or.inl (by simp [Frontier]))

theorem overflow_recover_12 (T : List Nat) (hT : GoodWord T) :
    Feed 95 ⟨C,0::1::4::0::0::4::T,[0]⟩ [1, 2] ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := by
  have hi : Inv ⟨C,0::1::4::0::0::4::T,[0]⟩ := by
    simp [Inv,GoodWord,allowed] at hT ⊢
    exact hT
  have p32 : OpenRun 0 ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .stop (Or.inl (by simp [Frontier]))
  have p31 : OpenRun 1 ⟨E,0::1::4::0::0::0::0::T,[0, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p32
  have p30 : OpenRun 5 ⟨C,0::1::4::0::0::0::0::T,[1, 0, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p31
  have p29 : OpenRun 7 ⟨F,1::4::0::0::0::0::T,[1, 1, 0, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p30
  have p28 : OpenRun 8 ⟨E,4::0::0::0::0::T,[0, 1, 1, 0, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p29
  have p27 : OpenRun 12 ⟨C,4::0::0::0::0::T,[1, 0, 1, 1, 0, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p28
  have p26 : OpenRun 14 ⟨E,0::0::0::0::T,[1, 1, 0, 1, 1, 0, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p27
  have p25 : OpenRun 18 ⟨C,0::0::0::0::T,[1, 1, 1, 0, 1, 1, 0, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p26
  have p24 : OpenRun 23 ⟨D,4::0::0::T,[1, 1, 1, 0, 1, 1, 0, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p25
  have p23 : OpenRun 25 ⟨D,0::4::0::0::T,[1, 1, 0, 1, 1, 0, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p24
  have p22 : OpenRun 27 ⟨D,0::0::4::0::0::T,[1, 0, 1, 1, 0, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p23
  have p21 : OpenRun 32 ⟨C,0::0::4::0::0::T,[2, 1, 1, 0, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p22
  have p20 : OpenRun 37 ⟨B,4::4::0::0::T,[2, 1, 1, 0, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p21
  have p19 : OpenRun 40 ⟨D,1::4::4::0::0::T,[1, 1, 0, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p20
  have p18 : OpenRun 42 ⟨D,0::1::4::4::0::0::T,[1, 0, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p19
  have p17 : OpenRun 47 ⟨C,0::1::4::4::0::0::T,[2, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p18
  have p16 : OpenRun 49 ⟨F,1::4::4::0::0::T,[1, 2, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p17
  have p15 : OpenRun 50 ⟨E,4::4::0::0::T,[0, 1, 2, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p16
  have p14 : OpenRun 54 ⟨C,4::4::0::0::T,[1, 0, 1, 2, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p15
  have p13 : OpenRun 56 ⟨E,4::0::0::T,[1, 1, 0, 1, 2, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p14
  have p12 : OpenRun 60 ⟨C,4::0::0::T,[1, 1, 1, 0, 1, 2, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p13
  have p11 : OpenRun 62 ⟨E,0::0::T,[1, 1, 1, 1, 0, 1, 2, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p12
  have p10 : OpenRun 66 ⟨C,0::0::T,[1, 1, 1, 1, 1, 0, 1, 2, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p11
  have p9 : OpenRun 71 ⟨D,4::T,[1, 1, 1, 1, 1, 0, 1, 2, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p10
  have p8 : OpenRun 73 ⟨D,0::4::T,[1, 1, 1, 1, 0, 1, 2, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p9
  have p7 : OpenRun 75 ⟨D,0::0::4::T,[1, 1, 1, 0, 1, 2, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p8
  have p6 : OpenRun 77 ⟨D,0::0::0::4::T,[1, 1, 0, 1, 2, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p7
  have p5 : OpenRun 79 ⟨D,0::0::0::0::4::T,[1, 0, 1, 2, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p6
  have p4 : OpenRun 84 ⟨C,0::0::0::0::4::T,[2, 1, 2, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p5
  have p3 : OpenRun 89 ⟨B,4::0::0::4::T,[2, 1, 2, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p4
  have p2 : OpenRun 92 ⟨D,1::4::0::0::4::T,[1, 2, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p3
  have p1 : OpenRun 94 ⟨D,0::1::4::0::0::4::T,[2, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p2
  have p0 : OpenRun 95 ⟨C,0::1::4::0::0::4::T,[0, 1, 2]⟩ ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := .step (by simp [Frontier]) rfl p1
  exact Feed.complete p0 hi (by simp) (Or.inl (by simp [Frontier]))

theorem overflow_recover_final (T : List Nat) (hT : GoodWord T) :
    Feed 20 ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ [1, 2] ⟨F,1::0::1::1::0::1::4::0::0::0::0::T,[]⟩ := by
  have hi : Inv ⟨F,1::0::1::4::0::0::0::0::T,[2]⟩ := by
    simp [Inv,GoodWord,allowed] at hT ⊢
    exact hT
  have p5 : OpenRun 0 ⟨F,1::0::1::1::0::1::4::0::0::0::0::T,[]⟩ ⟨F,1::0::1::1::0::1::4::0::0::0::0::T,[]⟩ := .stop (Or.inl (by simp [Frontier]))
  have p4 : OpenRun 1 ⟨E,0::1::1::0::1::4::0::0::0::0::T,[0]⟩ ⟨F,1::0::1::1::0::1::4::0::0::0::0::T,[]⟩ := .step (by simp [Frontier]) rfl p5
  have p3 : OpenRun 5 ⟨C,0::1::1::0::1::4::0::0::0::0::T,[1, 0]⟩ ⟨F,1::0::1::1::0::1::4::0::0::0::0::T,[]⟩ := .step (by simp [Frontier]) rfl p4
  have p2 : OpenRun 10 ⟨D,5::1::0::1::4::0::0::0::0::T,[1, 0]⟩ ⟨F,1::0::1::1::0::1::4::0::0::0::0::T,[]⟩ := .step (by simp [Frontier]) rfl p3
  have p1 : OpenRun 15 ⟨C,5::1::0::1::4::0::0::0::0::T,[2]⟩ ⟨F,1::0::1::1::0::1::4::0::0::0::0::T,[]⟩ := .step (by simp [Frontier]) rfl p2
  have p0 : OpenRun 20 ⟨F,1::0::1::4::0::0::0::0::T,[2, 1, 2]⟩ ⟨F,1::0::1::1::0::1::4::0::0::0::0::T,[]⟩ := .step (by simp [Frontier]) rfl p1
  exact Feed.complete p0 hi (by simp) (Or.inl (by simp [Frontier]))

/-- The maximal even binary value, at an F boundary, is carried across
three pairs into a new nested counter prefix. Unlike the ordinary range
law this explicitly crosses overflow (a+1 high one bits). -/
theorem overflow_three_pairs (a : Nat) :
    Feed (197+10*a) ⟨F,1::4::pairs 0 0 (a+1),[]⟩ (pairs 1 2 3)
      ⟨F,1::0::1::1::0::1::4::0::0::0::0::List.replicate a 4,[]⟩ := by
  have h := even_overflow (a+1)
  have hg : GoodWord (List.replicate a 4) := by
    intro d hd
    have he := List.eq_of_mem_replicate hd
    subst d; simp [allowed]
  have hg' : GoodWord (4::List.replicate a 4) := by
    intro d hd
    simp at hd
    rcases hd with hd|hd
    · subst d; simp [allowed]
    · exact hg d (by simpa using hd)
  have hL : GoodWord (1::4::pairs 0 0 (a+1)) := by
    intro d hd
    simp at hd
    rcases hd with hd|hd|hd
    · subst d; simp [allowed]
    · subst d; simp [allowed]
    · exact good_pairs_zero (a+1) [] (by simp [GoodWord]) d (by simpa using hd)
  have h1 : Feed (72+10*(a+1)) ⟨F,1::4::pairs 0 0 (a+1),[]⟩ [1,2]
      ⟨C,0::1::4::0::0::4::List.replicate a 4,[0]⟩ := by
    apply (F12_pair_factor _ _ _ (inv_D _ hL)).mpr
    exact ⟨30+10*(a+1),33,_,by omega,h,overflow_recover_110 (4::List.replicate a 4) hg'⟩
  have h2 := overflow_recover_12 (List.replicate a 4) hg
  have h3 := overflow_recover_final (List.replicate a 4) hg
  have H := h1.append (h2.append h3)
  have hc : 197+10*a = (72+10*(a+1))+(95+20) := by omega
  rw [hc]
  exact H

#print axioms overflow_three_pairs
end H013Separator
