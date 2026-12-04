import H369PairRange

namespace H369Separator
open Mode

theorem good_append {L T : List Nat} (hL : GoodWord L) (hT : GoodWord T) : GoodWord (L++T) := by
  intro d hd
  rcases List.mem_append.mp hd with h|h
  · exact hL d h
  · exact hT d h

/-- An ordinary carry cannot inspect the farther counter blocks. -/
theorem bump_open_tail {bs cs a} (h : bump bs = some (a,cs)) (T : List Nat) (hT : GoodWord T) :
    OpenRun (5+10*a) ⟨D,bitsL bs++T,[]⟩ ⟨C,bitsL cs++T,[]⟩ := by
  induction bs generalizing cs a with
  | nil => simp [bump] at h
  | cons b bs ih =>
    cases b
    · simp [bump] at h
      rcases h with ⟨rfl,rfl⟩
      exact .step (by simp [Frontier]) rfl (.stop (Or.inl (by simp [Frontier])))
    · simp only [bump] at h
      cases e : bump bs with
      | none => simp [e] at h
      | some x =>
        obtain ⟨k,ds⟩ := x
        simp [e] at h
        rcases h with ⟨rfl,rfl⟩
        have H := D00_lift_C (ih e) (inv_D _ (good_append (bits_good bs) hT))
        have hc : 5+10*(k+1) = 10+(5+10*k) := by omega
        rw [hc]; exact H

theorem binary_range_tail (r : Nat) (bs : List Bool) (T : List Nat) (hT : GoodWord T)
    (h : bval bs+2*r < 2^bs.length) :
    ∃ cs k, cs.length=bs.length ∧ bval cs=bval bs+2*r ∧
      k+10*pop cs=43*r+10*pop bs ∧ FIter r k (1::(bitsL bs++T)) (1::(bitsL cs++T)) := by
  induction r generalizing bs with
  | zero => exact ⟨bs,0,rfl,by omega,by omega,.nil _⟩
  | succ r ih =>
    have hb : bval bs+1 < 2^bs.length := by omega
    obtain ⟨a,ds,ha⟩ := bump_exists hb
    obtain ⟨hl,hv,hp⟩ := bump_spec ha
    have hd : bval ds+1 < 2^ds.length := by rw [hl,hv]; omega
    obtain ⟨b,es,hb⟩ := bump_exists hd
    obtain ⟨he,hve,hpe⟩ := bump_spec hb
    have hr : bval es+2*r < 2^es.length := by rw [he,hl,hve,hv]; omega
    obtain ⟨cs,k,hc,hcv,hcost,hiter⟩ := ih es hr
    have H := one_two_carries (bump_open_tail ha T hT) (bump_open_tail hb T hT)
      (good_append (bits_good bs) hT) (good_append (bits_good ds) hT)
    exact ⟨cs,13+(5+10*a)+(5+10*b)+k,by rw [hc,he,hl],by omega,by omega,.cons H hiter⟩

/-- A complete geometric pair range on any one binary block, without changing
an arbitrary sequence of farther blocks. -/
theorem feed_binary_range_tail (a r : Nat) (bs : List Bool) (T : List Nat) (hT : GoodWord T)
    (h : bval bs+2*baseCount a r < 2^bs.length) :
    ∃ cs k, cs.length=bs.length ∧ bval cs=bval bs+2*baseCount a r ∧
      k+5*r+10*pop cs=64*baseCount a r+10*pop bs ∧
      Feed k ⟨F,pairs 1 0 a++1::(bitsL bs++T),[]⟩ (pairs 1 2 r)
        ⟨F,pairs 1 0 (a+r)++1::(bitsL cs++T),[]⟩ := by
  obtain ⟨cs,k,hl,hv,hk,hi⟩ := binary_range_tail (baseCount a r) bs T hT h
  have hg : GoodWord (1::(bitsL bs++T)) := by
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with hd|hd
    · subst d; simp [allowed]
    · exact good_append (bits_good bs) hT d hd
  obtain ⟨c,hc,hf⟩ := hi.feed_pairs a r k hg
  exact ⟨cs,c,hl,hv,by omega,hf⟩

theorem D_zero_power_C (a k : Nat) {L M : List Nat}
    (h : OpenRun k ⟨D,L,[]⟩ ⟨C,M,[]⟩) (hi : GoodWord L) :
    OpenRun (10*a+k) ⟨D,pairs 0 0 a++L,[]⟩ ⟨C,List.replicate a 4++M,[]⟩ := by
  induction a with
  | zero => simpa [pairs] using h
  | succ a ih =>
    have H := D00_lift_C ih (inv_D _ (good_pairs_zero a _ hi))
    have hc : 10*(a+1)+k=10+(10*a+k) := by omega
    rw [hc]; simpa [pairs,List.replicate_succ] using H

theorem D_zero_power_E (a k : Nat) {L M : List Nat}
    (h : OpenRun k ⟨D,L,[]⟩ ⟨E,M,[]⟩) (hi : GoodWord L) :
    OpenRun (10*a+k) ⟨D,pairs 0 0 a++L,[]⟩ ⟨E,List.replicate a 4++M,[]⟩ := by
  induction a with
  | zero => simpa [pairs] using h
  | succ a ih =>
    have H := D00_lift_E ih (inv_D _ (good_pairs_zero a _ hi))
    have hc : 10*(a+1)+k=10+(10*a+k) := by omega
    rw [hc]; simpa [pairs,List.replicate_succ] using H

/-- A maximal even block carries into the next block. If the farther
normalization returns C, the local double increment succeeds with an F
frontier and the low block resets to zero. -/
theorem even_carry_across_C (a k : Nat) {T M : List Nat}
    (h : OpenRun k ⟨D,T,[]⟩ ⟨C,M,[]⟩) (hi : GoodWord T) :
    OpenRun (28+10*a+k) ⟨D,1::4::(pairs 0 0 a++T),[]⟩
      ⟨F,1::(List.replicate (a+1) 4++M),[]⟩ := by
  have h1 := binary_carry 0 (pairs 0 0 a++T) (good_pairs_zero a _ hi)
  have h2 := D_zero_power_C (a+1) k h hi
  have hg : GoodWord (4::(pairs 0 0 a++T)) := by
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with hd|hd
    · subst d; simp [allowed]
    · exact good_pairs_zero a T hi d hd
  have H := one_two_carries h1 h2 hg (good_pairs_zero (a+1) _ hi)
  have hc : 28+10*a+k=13+5+(10*(a+1)+k) := by omega
  rw [hc]; exact H

/-- When the farther block returns E, its overflow propagates into the
pending C0 frontier, while preserving the transformed farther suffix M. -/
theorem even_carry_across_E (a k : Nat) {T M : List Nat}
    (h : OpenRun k ⟨D,T,[]⟩ ⟨E,M,[]⟩) (hi : GoodWord T) :
    OpenRun (25+10*a+k) ⟨D,1::4::(pairs 0 0 a++T),[]⟩
      ⟨C,List.replicate (a+2) 4++M,[0]⟩ := by
  have h1 := binary_carry 0 (pairs 0 0 a++T) (good_pairs_zero a _ hi)
  have h2 := D_zero_power_E (a+1) k h hi
  have hg : GoodWord (4::(pairs 0 0 a++T)) := by
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with hd|hd
    · subst d; simp [allowed]
    · exact good_pairs_zero a T hi d hd
  have H := one_second_overflow h1 h2 hg (good_pairs_zero (a+1) _ hi)
  have hc : 25+10*a+k=10+5+(10*(a+1)+k) := by omega
  rw [hc]; exact H

#print axioms feed_binary_range_tail
#print axioms even_carry_across_C
#print axioms even_carry_across_E
end H369Separator
