import H013BinaryCarry

namespace H013Separator
open Mode

theorem FIter.split {r s k L M} (h : FIter (r+s) k L M) :
    ∃ k1 k2 X, k=k1+k2 ∧ FIter r k1 L X ∧ FIter s k2 X M := by
  induction r generalizing k L M with
  | zero => exact ⟨0,k,L,by simp,.nil _,by simpa using h⟩
  | succ r ih =>
    rw [Nat.succ_add] at h
    cases h with
    | @cons _ a m _ X _ hx hy =>
      obtain ⟨b,c,Y,he,hb,hc⟩ := ih hy
      exact ⟨a+b,c,Y,by omega,.cons hx hb,hc⟩

theorem FIter.good_end {r k L M} (h : FIter r k L M) (hi : GoodWord L) : GoodWord M := by
  induction h with
  | nil _ => exact hi
  | cons h _ ih => exact ih (h.sound (inv_D _ hi) []).1.2

theorem FIter.one {k L M} (h : FIter 1 k L M) : OpenRun k ⟨D,L,[]⟩ ⟨F,M,[]⟩ := by
  cases h with
  | cons hx hy => cases hy; simpa using hx

/-- The number of base F normalizations required by r successive right pairs
when an alternating prefix of length a is already present. -/
def baseCount : Nat → Nat → Nat
  | _,0 => 0
  | a,r+1 => 2^a+baseCount (a+1) r

theorem baseCount_spec (a r : Nat) : baseCount a r+2^a=2^(a+r) := by
  induction r generalizing a with
  | zero => simp [baseCount]
  | succ r ih =>
    have h := ih (a+1)
    have he : a+1+r = a+(r+1) := by omega
    rw [he,Nat.pow_succ] at h
    simp only [baseCount]
    omega

/-- Convert the abstract F-iteration law into a single actual right-stream
execution. Each fed 12 increases the alternating prefix by one pair and
consumes a geometrically growing number of base normalizations. -/
theorem FIter.feed_pairs (a r k : Nat) {L M : List Nat}
    (h : FIter (baseCount a r) k L M) (hi : GoodWord L) :
    ∃ c, c+5*r=21*baseCount a r+k ∧
      Feed c ⟨F,pairs 1 0 a++L,[]⟩ (pairs 1 2 r) ⟨F,pairs 1 0 (a+r)++M,[]⟩ := by
  induction r generalizing a k L M with
  | zero =>
    simp only [baseCount] at h
    cases h
    exact ⟨0,by simp [baseCount],by simpa [pairs] using (Feed.nil ⟨F,pairs 1 0 a++L,[]⟩)⟩
  | succ r ih =>
    simp only [baseCount] at h
    obtain ⟨k1,k2,X,he,h1,h2⟩ := h.split
    have H := FIter.power_lift a 1 k1 (L := L) (M := X) (by simpa using h1) hi
    have H' : FIter 1 (liftClock a 1 k1) (pairs 1 0 a++L) (pairs 1 0 a++X) := H
    have hd : OpenRun (liftClock a 1 k1) ⟨D,pairs 1 0 a++L,[]⟩ ⟨F,pairs 1 0 a++X,[]⟩ := H'.one
    have hf := F_pair_prepend hd (good_pairs_alt a L hi)
    have hf' : Feed (16+liftClock a 1 k1) ⟨F,pairs 1 0 a++L,[]⟩ [1,2]
        ⟨F,pairs 1 0 (a+1)++X,[]⟩ := hf
    obtain ⟨c,hc,hr⟩ := ih (a+1) k2 h2 (h1.good_end hi)
    have hcost := liftClock_spec a 1 k1
    have ht := hf'.append hr
    have he' : a+1+r=a+(r+1) := by omega
    rw [he'] at ht
    refine ⟨16+liftClock a 1 k1+c,?_,ht⟩
    simp only [baseCount,Nat.mul_add,Nat.mul_one] at *
    omega

/-- A single actual stream of r right pairs, with exact counter endpoint
and exact ordinary clock; no explicit enumeration of the base increments. -/
theorem feed_binary_range (a r : Nat) (bs : List Bool)
    (h : bval bs+2*baseCount a r < 2^bs.length) :
    ∃ cs k, cs.length=bs.length ∧ bval cs=bval bs+2*baseCount a r ∧
      k+5*r+10*pop cs=64*baseCount a r+10*pop bs ∧
      Feed k ⟨F,pairs 1 0 a++1::bitsL bs,[]⟩ (pairs 1 2 r)
        ⟨F,pairs 1 0 (a+r)++1::bitsL cs,[]⟩ := by
  obtain ⟨cs,k,hl,hv,hk,hi⟩ := binary_range (baseCount a r) bs h
  have hg : GoodWord (1::bitsL bs) := by
    intro d hd
    simp at hd
    rcases hd with hd|hd
    · subst d; simp [allowed]
    · exact bits_good bs d hd
  obtain ⟨c,hc,hf⟩ := hi.feed_pairs a r k hg
  exact ⟨cs,c,hl,hv,by omega,hf⟩

#print axioms baseCount_spec
#print axioms FIter.feed_pairs
#print axioms feed_binary_range
end H013Separator
