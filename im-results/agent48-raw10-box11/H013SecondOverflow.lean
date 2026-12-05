import H013AOverflow
import H013UnaryMarker
import H013Context

namespace H013Separator
open Mode

private theorem four_good (n : Nat) : GoodWord (List.replicate n 4) := by
  intro d hd
  have he := List.eq_of_mem_replicate hd
  subst d
  simp [allowed]

private theorem maxGood (n : Nat) : GoodWord (1::4::pairs 0 0 n) := by
  apply good_one
  intro d hd
  rcases List.mem_cons.mp hd with hd|hd
  · subst d; simp [allowed]
  · exact good_pairs_zero n [] (by simp [GoodWord]) d (by simpa using hd)

/-- The marked maximal even counter issues C0, C, C to its far-tail
context. The context overhead is 27, independent of the width. -/
theorem D101_even_overflow (n : Nat) :
    OpenRun (77+10*n) ⟨D,1::0::1::1::4::pairs 0 0 n,[]⟩
      ⟨E,1::4::4::0::0::List.replicate n 4,[]⟩ := by
  have hc : CtxRun 27 ⟨D,[1,0,1],[]⟩ [Reply.c0,Reply.c,Reply.c]
      ⟨E,[1,4],[]⟩ := ctxEval_sound (fuel := 60) (by decide +kernel)
  have h1 := even_overflow n
  have h2 : OpenRun 5 ⟨D,List.replicate (n+2) 4,[]⟩
      ⟨C,0::0::List.replicate (n+1) 4,[]⟩ := by
    simpa [List.replicate_succ,pairs] using
      binary_carry 0 (List.replicate (n+1) 4) (four_good (n+1))
  have h3 : OpenRun 15 ⟨D,0::0::List.replicate (n+1) 4,[]⟩
      ⟨C,4::0::0::List.replicate n 4,[]⟩ := by
    simpa [pairs,List.replicate_succ] using
      binary_carry 1 (List.replicate n 4) (four_good n)
  have ht : TailRun [Reply.c0,Reply.c,Reply.c] ((30+10*n)+(5+(15+0)))
      (1::4::pairs 0 0 n) (4::0::0::List.replicate n 4) :=
    .cons h1 (.cons h2 (.cons h3 (.nil _)))
  have H := hc.sound (by simp [Inv,allowed]) ht (maxGood n)
  rw [show 27+((30+10*n)+(5+(15+0)))=77+10*n by omega] at H
  exact H

theorem F_pair_E_prepend {k L M} (h : OpenRun k ⟨D,L,[]⟩ ⟨E,M,[]⟩)
    (hi : GoodWord L) :
    Feed (16+k) ⟨F,L,[]⟩ [1,2] ⟨F,1::4::M,[]⟩ := by
  have h7 : OpenRun 7 ⟨E,M,[1,1,0]⟩ ⟨F,1::4::M,[]⟩ :=
    .step (s := ⟨E,M,[1,1,0]⟩) (k := 2) (t := ⟨C,4::M,[1,0]⟩) (by simp [Frontier]) rfl
      (.step (k := 4) (t := ⟨E,4::M,[0]⟩) (by simp [Frontier]) rfl
        (.step (k := 1) (by simp [Frontier]) rfl (.stop (Or.inl (by simp [Frontier])))))
  have hf : Feed 7 ⟨E,M,[]⟩ [1,1,0] ⟨F,1::4::M,[]⟩ :=
    Feed.complete h7 (h.sound (inv_D _ hi) []).1 (by simp) (Or.inl (by simp [Frontier]))
  exact (F12_pair_factor _ _ _ (inv_D _ hi)).mpr ⟨k,7,_,by omega,h,hf⟩

private theorem prefix_good {P T : List Nat} (hP : GoodWord P) (hT : GoodWord T) :
    Inv ⟨F,P++T,[]⟩ := ⟨by simp,good_append hP hT⟩

theorem second_pair_recover (T : List Nat) (hi : GoodWord T) :
    Feed 152 ⟨F,[1,4,1,4,4,0,0,4]++T,[]⟩ [1,2]
      ⟨C,[0,1,4,0,1,4,4,4,0,0]++T,[0]⟩ := by
  have h : CtxRun 152 ⟨F,[1,4,1,4,4,0,0,4],[1,2]⟩ []
      ⟨C,[0,1,4,0,1,4,4,4,0,0],[0]⟩ :=
    ctxEval_sound (fuel := 100) (by decide +kernel)
  have H := h.sound (by simp [Inv,allowed]) (TailRun.nil T) hi
  exact Feed.complete (by simpa [frame,offer] using H)
    (prefix_good (by simp [GoodWord,allowed]) hi) (by simp) (Or.inl (by simp [Frontier]))

theorem second_pair_escape (T : List Nat) (hi : GoodWord T) :
    Feed 159 ⟨C,[0,1,4,0,1,4,4,4,0,0]++T,[0]⟩ [1,2]
      ⟨F,unaryMarker (0::0::0::0::T),[2]⟩ := by
  have h : CtxRun 159 ⟨C,[0,1,4,0,1,4,4,4,0,0],[0,1,2]⟩ []
      ⟨F,[1,0,1,4,0,1,4,4,0,0,0,0],[2]⟩ :=
    ctxEval_sound (fuel := 100) (by decide +kernel)
  have H := h.sound (by simp [Inv,allowed]) (TailRun.nil T) hi
  exact Feed.complete (by simpa [frame,offer,unaryMarker] using H)
    ⟨by simp,good_append (by simp [GoodWord,allowed]) hi⟩ (by simp) (Or.inl (by simp [Frontier]))

/-- Any successful transfer of the actual alternating right stream to
an empty-right F boundary closes a genuine pair of A returns. -/
theorem A_from_norm_feed {a k c : Nat} {L M : List Nat} {b : State}
    (hi : GoodWord L) (hd : OpenRun k ⟨D,L,[]⟩ b)
    (hf : Feed c b (pairs 1 2 a) ⟨F,M,[]⟩) :
    Path (36+5*a+k+c) ⟨A,aWord a L,[]⟩ ⟨A,4::1::0::M,[]⟩ := by
  have hb : Inv b := (hd.sound (inv_D _ hi) []).1
  have hq : b.q ≠ A := hd.not_A (by simp)
  have ho := hf.sound hb hq hd.stop_at
  have htail := ho.then_offer (offer_inv b _ hb hq) [1,1,2,1] (F_close_A M)
  have hall : OpenRun (k+(c+11)) ⟨D,L,pairs 1 2 a++[1,1,2,1]⟩
      ⟨C,4::1::0::M,[]⟩ := by
    have hs : OpenRun (c+11) (offer b (pairs 1 2 a++[1,1,2,1]))
        ⟨C,4::1::0::M,[]⟩ := by simpa only [offer_append] using htail
    simpa [offer] using hd.then_offer (inv_D _ hi) (pairs 1 2 a++[1,1,2,1]) hs
  have hp : Path (k+(c+11)) ⟨D,L,pairs 1 2 a++[1,1,2,1]⟩
      ⟨C,4::1::0::M,[]⟩ := by
    simpa using (hall.sound
      (show Inv ⟨D,L,pairs 1 2 a++[1,1,2,1]⟩ from ⟨by simp,hi⟩) []).2
  have hfinish : Path 2 ⟨C,4::1::0::M,[]⟩ ⟨A,4::1::0::M,[]⟩ := .cons (k := 2) rfl (.nil _)
  have H := path_append (path_append (path_append (A4_return (pairs 1 0 a++L))
    (A100_sweep a L)) hp) hfinish
  rw [show 13+(10+5*a)+(k+(c+11))+2=36+5*a+k+c by omega] at H
  exact H

def secondSeed (n : Nat) := unaryMarker (0::0::0::0::List.replicate n 4)

private theorem secondSeed_good (n : Nat) : GoodWord (secondSeed n) := by
  apply good_append
  · simp [GoodWord,allowed]
  · exact good_pairs_zero 2 _ (four_good n)

/-- Exact actual A pair which crosses the second overflow, after one
successful base normalization. The five special right pairs establish
a new single-carry marker, after which arbitrary further F iterations
are compressed geometrically. n controls the arbitrary binary width. -/
theorem A_second_overflow (a n kpre k : Nat) {L M : List Nat}
    (hi : GoodWord L)
    (hpre : OpenRun kpre ⟨D,L,[]⟩ ⟨F,1::4::pairs 0 0 (n+1),[]⟩)
    (h : FIter (baseCount 0 a) k (secondSeed n) M) :
    Path (518+10*n+kpre+49*baseCount 0 a+k)
      ⟨A,aWord (a+5) (1::L),[]⟩ ⟨A,aWord (a+2) (1::M),[]⟩ := by
  have h1 := F2_pair_marker (1::4::pairs 0 0 (n+1)) (maxGood (n+1))
  have h2 := F_pair_E_prepend (D101_even_overflow (n+1)) (good_marker (maxGood (n+1)))
  have h2' : Feed (93+10*(n+1))
      ⟨F,1::0::1::1::4::pairs 0 0 (n+1),[]⟩ [1,2]
      ⟨F,[1,4,1,4,4,0,0,4]++List.replicate n 4,[]⟩ := by
    rw [show 93+10*(n+1)=16+(77+10*(n+1)) by omega]
    exact h2
  have h3 := second_pair_recover (List.replicate n 4) (four_good n)
  have h4 := second_pair_escape (List.replicate n 4) (four_good n)
  have h5 := F2_pair_marker (secondSeed n) (secondSeed_good n)
  have hlift := h.marker_lift (secondSeed_good n)
  obtain ⟨c,hc,hf⟩ := hlift.feed_pairs 0 a (28*baseCount 0 a+k) (good_marker (secondSeed_good n))
  simp only [pairs,List.nil_append,Nat.zero_add] at hf
  have hw : pairs 1 0 a ++ (1::0::1::M) = pairs 1 0 (a+1)++1::M := by
    change pairs 1 0 a ++ ([1,0]++1::M) = _
    rw [← List.append_assoc,pairs_append]
    rfl
  rw [hw] at hf
  have hfeed : Feed (20+((93+10*(n+1))+(152+(159+(20+c)))))
      ⟨F,1::4::pairs 0 0 (n+1),[2]⟩ (pairs 1 2 (a+5))
      ⟨F,pairs 1 0 (a+1)++1::M,[]⟩ :=
    h1.append (h2'.append (h3.append (h4.append (h5.append hf))))
  have H := A_from_norm_feed (good_one hi) (D1_to_F2 hpre hi) hfeed
  rw [show 36+5*(a+5)+(3+kpre)+(20+((93+10*(n+1))+(152+(159+(20+c))))) =
      518+10*n+kpre+49*baseCount 0 a+k by omega] at H
  exact H

#print axioms D101_even_overflow
#print axioms second_pair_recover
#print axioms second_pair_escape
#print axioms A_from_norm_feed
#print axioms A_second_overflow
end H013Separator
