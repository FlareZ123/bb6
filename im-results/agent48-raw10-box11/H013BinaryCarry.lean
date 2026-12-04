import H013StreamNorm

namespace H013Separator
open Mode

/-- On the carry alphabet X=00, Y=4, a left normalization of 00
adds one 4 to a C or E frontier, without consulting the right suffix. -/
theorem D00_lift_C {k L M} (h : OpenRun k ⟨D,L,[]⟩ ⟨C,M,[]⟩)
    (hi : Inv ⟨D,L,[]⟩) : OpenRun (10+k) ⟨D,0::0::L,[]⟩ ⟨C,4::M,[]⟩ := by
  have h6 : OpenRun 6 ⟨C,M,[1,1]⟩ ⟨C,4::M,[]⟩ :=
    .step (by simp [Frontier]) rfl
      (.step (s := ⟨E,M,[1]⟩) (k := 2) (by simp [Frontier]) rfl
        (.stop (Or.inl (by simp [Frontier]))))
  have h' := h.then_offer hi [1,1] h6
  have h2 : OpenRun (2+(k+6)) ⟨D,0::L,[1]⟩ ⟨C,4::M,[]⟩ := .step (by simp [Frontier]) rfl h'
  have h4 : OpenRun (2+(2+(k+6))) ⟨D,0::0::L,[]⟩ ⟨C,4::M,[]⟩ := .step (by simp [Frontier]) rfl h2
  have hc : 10+k = 2+(2+(k+6)) := by omega
  rw [hc]; exact h4

theorem D00_lift_E {k L M} (h : OpenRun k ⟨D,L,[]⟩ ⟨E,M,[]⟩)
    (hi : Inv ⟨D,L,[]⟩) : OpenRun (10+k) ⟨D,0::0::L,[]⟩ ⟨E,4::M,[]⟩ := by
  have h6 : OpenRun 6 ⟨E,M,[1,1]⟩ ⟨E,4::M,[]⟩ :=
    .step (by simp [Frontier]) rfl
      (.step (s := ⟨C,4::M,[1]⟩) (k := 4) (by simp [Frontier]) rfl
        (.stop (Or.inl (by simp [Frontier]))))
  have h' := h.then_offer hi [1,1] h6
  have h2 : OpenRun (2+(k+6)) ⟨D,0::L,[1]⟩ ⟨E,4::M,[]⟩ := .step (by simp [Frontier]) rfl h'
  have h4 : OpenRun (2+(2+(k+6))) ⟨D,0::0::L,[]⟩ ⟨E,4::M,[]⟩ := .step (by simp [Frontier]) rfl h2
  have hc : 10+k = 2+(2+(k+6)) := by omega
  rw [hc]; exact h4

def GoodWord (L : List Nat) : Prop := ∀ d ∈ L, allowed d

theorem inv_D (L : List Nat) (h : GoodWord L) : Inv ⟨D,L,[]⟩ := ⟨by simp,h⟩

theorem good_pairs_zero (n : Nat) (L : List Nat) (h : GoodWord L) :
    GoodWord (pairs 0 0 n ++ L) := by
  induction n with
  | zero => simpa [pairs] using h
  | succ n ih =>
    intro d hd
    simp [pairs] at hd
    rcases hd with hd|hd
    · subst d; simp [allowed]
    · exact ih d (by simpa using hd)

/-- Binary increment on an arbitrary suffix: each leading X=00 becomes Y=4,
then the first Y becomes X. This is a genuine carry, not a sampled pattern. -/
theorem binary_carry (a : Nat) (T : List Nat) (hT : GoodWord T) :
    OpenRun (5+10*a) ⟨D,pairs 0 0 a ++ 4::T,[]⟩
      ⟨C,List.replicate a 4 ++ 0::0::T,[]⟩ := by
  induction a with
  | zero =>
    exact .step (by simp [Frontier]) rfl (.stop (Or.inl (by simp [Frontier])))
  | succ a ih =>
    have hG : GoodWord (4::T) := by
      intro d hd
      simp at hd
      rcases hd with hd|hd
      · subst d; simp [allowed]
      · exact hT d hd
    have H := D00_lift_C ih (inv_D _ (good_pairs_zero a _ hG))
    have hc : 5+10*(a+1) = 10+(5+10*a) := by omega
    rw [hc]
    simpa [pairs,List.replicate_succ] using H

/-- The all-X word has an E frontier, distinguishing overflow from an ordinary
increment. -/
theorem binary_overflow (a : Nat) :
    OpenRun (5+10*a) ⟨D,pairs 0 0 a,[]⟩ ⟨E,List.replicate a 4,[]⟩ := by
  induction a with
  | zero => exact .step (by simp [Frontier]) rfl (.stop (Or.inl (by simp [Frontier])))
  | succ a ih =>
    have hg : GoodWord (pairs 0 0 a) := by
      simpa using good_pairs_zero a [] (by simp [GoodWord])
    have H := D00_lift_E ih (inv_D _ hg)
    have hc : 5+10*(a+1) = 10+(5+10*a) := by omega
    rw [hc]
    simpa [pairs,List.replicate_succ] using H

/-- A leading 1 performs two successive carries, returning an F frontier,
provided both carries finish at C. The suffix may be arbitrary. -/
theorem one_two_carries {k m L M N} (h : OpenRun k ⟨D,L,[]⟩ ⟨C,M,[]⟩)
    (g : OpenRun m ⟨D,M,[]⟩ ⟨C,N,[]⟩) (hi : GoodWord L) (hm : GoodWord M) :
    OpenRun (13+k+m) ⟨D,1::L,[]⟩ ⟨F,1::N,[]⟩ := by
  have h5 : OpenRun 5 ⟨C,N,[1,0]⟩ ⟨F,1::N,[]⟩ :=
    .step (by simp [Frontier]) rfl
      (.step (s := ⟨E,N,[0]⟩) (k := 1) (by simp [Frontier]) rfl
        (.stop (Or.inl (by simp [Frontier]))))
  have H := g.then_offer (inv_D _ hm) [1,0] h5
  have hC : OpenRun (5+(m+5)) ⟨C,M,[2]⟩ ⟨F,1::N,[]⟩ := .step (by simp [Frontier]) rfl H
  -- A B scan and a D scan have identical next rules.
  have hB : OpenRun k ⟨B,L,[]⟩ ⟨C,M,[]⟩ := by
    cases h with
    | step hf hn hr => exact .step (by simp [Frontier]) hn hr
  have H' := hB.then_offer ⟨by simp,hi⟩ [2] hC
  have hD : OpenRun (3+(k+(5+(m+5)))) ⟨D,1::L,[]⟩ ⟨F,1::N,[]⟩ :=
    .step (by simp [Frontier]) rfl H'
  have hc : 13+k+m = 3+(k+(5+(m+5))) := by omega
  rw [hc]; exact hD

/-- If the second carry overflows to E, the output requests one more digit at
C0. This is the exact carry-escape, not an F0 halt. -/
theorem one_second_overflow {k m L M N} (h : OpenRun k ⟨D,L,[]⟩ ⟨C,M,[]⟩)
    (g : OpenRun m ⟨D,M,[]⟩ ⟨E,N,[]⟩) (hi : GoodWord L) (hm : GoodWord M) :
    OpenRun (10+k+m) ⟨D,1::L,[]⟩ ⟨C,4::N,[0]⟩ := by
  have h2 : OpenRun 2 ⟨E,N,[1,0]⟩ ⟨C,4::N,[0]⟩ :=
    .step (by simp [Frontier]) rfl (.stop (Or.inl (by simp [Frontier])))
  have H := g.then_offer (inv_D _ hm) [1,0] h2
  have hC : OpenRun (5+(m+2)) ⟨C,M,[2]⟩ ⟨C,4::N,[0]⟩ := .step (by simp [Frontier]) rfl H
  have hB : OpenRun k ⟨B,L,[]⟩ ⟨C,M,[]⟩ := by
    cases h with
    | step hf hn hr => exact .step (by simp [Frontier]) hn hr
  have H' := hB.then_offer ⟨by simp,hi⟩ [2] hC
  have hD : OpenRun (3+(k+(5+(m+2)))) ⟨D,1::L,[]⟩ ⟨C,4::N,[0]⟩ :=
    .step (by simp [Frontier]) rfl H'
  have hc : 10+k+m = 3+(k+(5+(m+2))) := by omega
  rw [hc]; exact hD

/-- The F-boundary pair transform collapses to a single left normalization
followed by prepending 10. -/
theorem F_pair_prepend {k L M} (h : OpenRun k ⟨D,L,[]⟩ ⟨F,M,[]⟩)
    (hi : GoodWord L) : Feed (16+k) ⟨F,L,[]⟩ [1,2] ⟨F,1::0::M,[]⟩ := by
  have h1 : OpenRun 2 ⟨F,M,[1]⟩ ⟨C,0::M,[]⟩ :=
    .step (by simp [Frontier]) rfl (.stop (Or.inl (by simp [Frontier])))
  have h2 : OpenRun 4 ⟨C,0::M,[1]⟩ ⟨E,0::M,[]⟩ :=
    .step (by simp [Frontier]) rfl (.stop (Or.inl (by simp [Frontier])))
  have h3 : OpenRun 1 ⟨E,0::M,[0]⟩ ⟨F,1::0::M,[]⟩ :=
    .step (by simp [Frontier]) rfl (.stop (Or.inl (by simp [Frontier])))
  have h7 : Feed 7 ⟨F,M,[]⟩ [1,1,0] ⟨F,1::0::M,[]⟩ :=
    .cons (s := ⟨F,M,[]⟩) (d := 1) h1
      (.cons (s := ⟨C,0::M,[]⟩) (d := 1) h2
        (.cons (s := ⟨E,0::M,[]⟩) (d := 0) h3 (.nil _)))
  apply (F12_pair_factor _ _ _ (inv_D _ hi)).mpr
  exact ⟨k,7,_,by omega,h,h7⟩

theorem D10_double {k m L M N} (h : OpenRun k ⟨D,L,[]⟩ ⟨F,M,[]⟩)
    (g : OpenRun m ⟨D,M,[]⟩ ⟨F,N,[]⟩) (hi : GoodWord L) (hm : GoodWord M) :
    OpenRun (21+k+m) ⟨D,1::0::L,[]⟩ ⟨F,1::0::N,[]⟩ := by
  apply (D10_pair_factor _ _ _ (inv_D _ hi)).mpr
  exact ⟨k,16+m,_,by omega,h,F_pair_prepend g hm⟩

/-- The concrete binary word, least significant digit first. -/
def bitsL : List Bool → List Nat
  | [] => []
  | false::bs => 4::bitsL bs
  | true::bs => 0::0::bitsL bs

def bval : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat+2*bval bs

def pop : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat+pop bs

def bump : List Bool → Option (Nat × List Bool)
  | [] => none
  | false::bs => some (0,true::bs)
  | true::bs => (bump bs).map (fun (n,cs) => (n+1,false::cs))

theorem bits_good (bs : List Bool) : GoodWord (bitsL bs) := by
  induction bs with
  | nil => simp [GoodWord,bitsL]
  | cons b bs ih =>
    cases b <;> intro d hd <;> simp [bitsL] at hd <;>
      rcases hd with hd|hd
    all_goals first | (subst d; simp [allowed]) | exact ih d hd

theorem bval_bound (bs : List Bool) : bval bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [bval,Nat.pow_succ] <;> omega

theorem bump_spec {bs cs a} (h : bump bs = some (a,cs)) :
    cs.length = bs.length ∧ bval cs = bval bs+1 ∧ pop cs+a = pop bs+1 := by
  induction bs generalizing cs a with
  | nil => simp [bump] at h
  | cons b bs ih =>
    cases b
    · simp [bump] at h
      rcases h with ⟨rfl,rfl⟩
      simp [bval,pop] <;> omega
    · simp only [bump] at h
      cases e : bump bs with
      | none => simp [e] at h
      | some x =>
        obtain ⟨k,ds⟩ := x
        simp [e] at h
        rcases h with ⟨rfl,rfl⟩
        obtain ⟨hl,hv,hp⟩ := ih e
        simp [bval,pop,hl]
        omega

theorem bump_none_value {bs} (h : bump bs = none) : bval bs+1 = 2^bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp [bump] at h
    · simp only [bump] at h
      cases e : bump bs with
      | none =>
        have H := ih e
        simp [bval,Nat.pow_succ]
        omega
      | some x => simp [e] at h

theorem bump_exists {bs} (h : bval bs+1 < 2^bs.length) : ∃ a cs, bump bs = some (a,cs) := by
  cases e : bump bs with
  | none => have H := bump_none_value e; omega
  | some x => obtain ⟨a,cs⟩ := x; exact ⟨a,cs,rfl⟩

theorem bump_open {bs cs a} (h : bump bs = some (a,cs)) :
    OpenRun (5+10*a) ⟨D,bitsL bs,[]⟩ ⟨C,bitsL cs,[]⟩ := by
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
        have H := D00_lift_C (ih e) (inv_D _ (bits_good bs))
        have hc : 5+10*(k+1) = 10+(5+10*k) := by omega
        rw [hc]
        exact H

/-- Iteration of F-returning left normalizations, tracking the true clock. -/
inductive FIter : Nat → Nat → List Nat → List Nat → Prop where
  | nil (L) : FIter 0 0 L L
  | cons {r n m L M N} : OpenRun n ⟨D,L,[]⟩ ⟨F,M,[]⟩ →
      FIter r m M N → FIter (r+1) (n+m) L N

/-- A whole range of double increments, not an enumerated list of executions.
Clock formula uses a natural-number equality to avoid signed subtraction:
each binary increment's carry count is one plus the lost popcount. -/
theorem binary_range (r : Nat) (bs : List Bool) (h : bval bs+2*r < 2^bs.length) :
    ∃ cs k, cs.length=bs.length ∧ bval cs=bval bs+2*r ∧
      k+10*pop cs=43*r+10*pop bs ∧ FIter r k (1::bitsL bs) (1::bitsL cs) := by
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
    have H := one_two_carries (bump_open ha) (bump_open hb) (bits_good bs) (bits_good ds)
    exact ⟨cs,13+(5+10*a)+(5+10*b)+k,by rw [hc,he,hl],by omega,by omega,.cons H hiter⟩

/-- Two base normalizations collapse into one on a word prefixed by 10.
The theorem is conditional only on the indicated F-iteration existing. -/
theorem FIter.double_lift {r k L M} (h : FIter (2*r) k L M) (hi : GoodWord L) :
    FIter r (21*r+k) (1::0::L) (1::0::M) := by
  induction r generalizing k L M with
  | zero => cases h; exact .nil _
  | succ r ih =>
    change FIter (2*r+2) k L M at h
    cases h with
    | @cons _ a m _ X _ hx hy =>
      cases hy with
      | @cons _ b j _ Y _ hy hz =>
        have hX : GoodWord X := (hx.sound (inv_D _ hi) []).1.2
        have hY : GoodWord Y := (hy.sound (inv_D _ hX) []).1.2
        have H := FIter.cons (D10_double hx hy hi hX) (ih hz hY)
        have hc : 21*(r+1)+(a+(b+j)) = (21+a+b)+(21*r+j) := by omega
        rw [hc]; exact H

def liftClock : Nat → Nat → Nat → Nat
  | 0,_,k => k
  | a+1,r,k => 21*r+liftClock a (2*r) k

theorem good_pairs_alt (a : Nat) (L : List Nat) (h : GoodWord L) :
    GoodWord (pairs 1 0 a ++ L) := by
  induction a with
  | zero => simpa [pairs] using h
  | succ a ih =>
    intro d hd
    simp [pairs] at hd
    rcases hd with hd|hd|hd
    · subst d; simp [allowed]
    · subst d; simp [allowed]
    · exact ih d (by simpa using hd)

/-- Exponential iteration compression. A prefix of a alternating 10 pairs
turns 2^a*r F-normalizations into r, with a closed recursive clock. -/
theorem FIter.power_lift (a r k : Nat) {L M : List Nat}
    (h : FIter (2^a*r) k L M) (hi : GoodWord L) :
    FIter r (liftClock a r k) (pairs 1 0 a++L) (pairs 1 0 a++M) := by
  induction a generalizing r with
  | zero => simpa [pairs,liftClock] using h
  | succ a ih =>
    have h' : FIter (2^a*(2*r)) k L M := by
      simpa [Nat.pow_succ,Nat.mul_assoc] using h
    have H := ih (2*r) h'
    have H' := H.double_lift (good_pairs_alt a L hi)
    simpa [pairs,liftClock] using H'

theorem liftClock_spec (a r k : Nat) :
    liftClock a r k+21*r = 21*(2^a*r)+k := by
  induction a generalizing r with
  | zero => simp [liftClock]; omega
  | succ a ih =>
    have h := ih (2*r)
    simp only [liftClock,Nat.pow_succ,Nat.mul_assoc] at *
    omega

/-- A symbolic exponentially long family with explicit exact primitive cost.
The width condition is essential: this theorem does not cross overflow. -/
theorem compressed_binary_range (a r : Nat) (bs : List Bool)
    (h : bval bs+2*(2^a*r) < 2^bs.length) :
    ∃ cs k, cs.length=bs.length ∧ bval cs=bval bs+2*(2^a*r) ∧
      k+21*r+10*pop cs=64*(2^a*r)+10*pop bs ∧
      FIter r k (pairs 1 0 a++1::bitsL bs) (pairs 1 0 a++1::bitsL cs) := by
  obtain ⟨cs,k,hl,hv,hk,hi⟩ := binary_range (2^a*r) bs h
  have hg : GoodWord (1::bitsL bs) := by
    intro d hd
    simp at hd
    rcases hd with hd|hd
    · subst d; simp [allowed]
    · exact bits_good bs d hd
  have H := hi.power_lift a r k hg
  have hc := liftClock_spec a r k
  exact ⟨cs,liftClock a r k,hl,hv,by omega,H⟩

/-- The maximal even binary value leaves C0 after the next two-carry attempt. -/
theorem even_overflow (a : Nat) :
    OpenRun (30+10*a) ⟨D,1::4::pairs 0 0 a,[]⟩ ⟨C,List.replicate (a+2) 4,[0]⟩ := by
  have h := binary_carry 0 (pairs 0 0 a) (by simpa using good_pairs_zero a [] (by simp [GoodWord]))
  have g := binary_overflow (a+1)
  have h1 : OpenRun 5 ⟨D,4::pairs 0 0 a,[]⟩ ⟨C,0::0::pairs 0 0 a,[]⟩ := by simpa [pairs] using h
  have h2 : OpenRun (5+10*(a+1)) ⟨D,0::0::pairs 0 0 a,[]⟩ ⟨E,List.replicate (a+1) 4,[]⟩ := g
  have h3 : GoodWord (4::pairs 0 0 a) := by
    intro d hd
    simp at hd
    rcases hd with hd|hd
    · subst d; simp [allowed]
    · exact good_pairs_zero a [] (by simp [GoodWord]) d (by simpa using hd)
  have h4 : GoodWord (0::0::pairs 0 0 a) := by
    simpa [pairs] using good_pairs_zero (a+1) [] (by simp [GoodWord])
  have H := one_second_overflow h1 h2 h3 h4
  have hc : 30+10*a = 10+5+(5+10*(a+1)) := by omega
  rw [hc]
  exact H

#print axioms binary_carry
#print axioms binary_overflow
#print axioms one_two_carries
#print axioms one_second_overflow
#print axioms D10_double
#print axioms binary_range
#print axioms FIter.power_lift
#print axioms compressed_binary_range
#print axioms even_overflow
end H013Separator
