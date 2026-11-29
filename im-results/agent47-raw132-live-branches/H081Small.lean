import H081Gap

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- No zero is immediately followed by a digit exceeding one. -/
inductive No02 : List Nat → Prop where
  | nil : No02 []
  | one (a : Nat) : No02 [a]
  | cons (a b : Nat) (L : List Nat) (h : a=0 → b≤1) (ht : No02 (b::L)) : No02 (a::b::L)

theorem no02_tail {L : List Nat} (h : No02 L) : No02 L.tail := by
  cases h with
  | nil => exact .nil
  | one => exact .nil
  | cons _ _ _ _ ht => exact ht

theorem no02_front {L : List Nat} (h : No02 L) (hz : L.headD 0=0) : L.tail.headD 0≤1 := by
  cases h with
  | nil => decide
  | one => exact Nat.zero_le 1
  | cons a b L hc ht => exact hc hz

theorem no02_cons_pos (a : Nat) (L : List Nat) (ha : 0<a) (h : No02 L) : No02 (a::L) := by
  cases L with
  | nil => exact .one a
  | cons b L => exact .cons a b L (by omega) h

theorem no02_cons_zero (L : List Nat) (ha : L.headD 0≤1) (h : No02 L) : No02 (0::L) := by
  cases L with
  | nil => exact .one 0
  | cons b L => exact .cons 0 b L (fun _ => ha) h

theorem no02_ones (k a : Nat) (L : List Nat) (ha : 0<a) (h : No02 L) :
    No02 (List.replicate k 1 ++ a::L) := by
  induction k with
  | zero => exact no02_cons_pos a L ha h
  | succ k ih => exact no02_cons_pos 1 _ (by omega) ih

theorem small_tail {L : List Nat} (h : ∀ a ∈ L, a≤2) : ∀ a ∈ L.tail, a≤2 := by
  cases L with
  | nil => simp
  | cons a L => intro x hx; exact h x (List.mem_cons_of_mem _ hx)

theorem small_head {L : List Nat} (h : ∀ a ∈ L, a≤2) : L.headD 0≤2 := by
  cases L with
  | nil => decide
  | cons a L => exact h a (by simp)

theorem small_ones (k a : Nat) (L : List Nat) (ha : a≤2) (h : ∀ x ∈ L, x≤2) :
    ∀ x ∈ List.replicate k 1 ++ a::L, x≤2 := by
  intro x hx
  rcases List.mem_append.mp hx with hh|hh
  · have hx := List.eq_of_mem_replicate hh; omega
  · rcases List.mem_cons.mp hh with rfl|hh
    · exact ha
    · exact h _ hh

def LeftSmall (s : Section) : Prop := (∀ a ∈ s.left.tail, a≤2) ∧ No02 s.left

def PhaseSmall (s : Section) : Prop := s.gap=1 → s.left.headD 0≤1 ∧ (s.right.headD 0=2 → s.left.headD 0=0)

/-- The precise short pattern that must be ruled out at resets. -/
def Avoid201 (s : Section) : Prop :=
  s.left.headD 0=2 → s.left.tail.headD 0=0 → s.left.tail.tail.headD 0≠1

theorem left_reset_bound (s : Section) (h : LeftSmall s) :
    (s.left.headD 0=0 → s.left.tail.headD 0≤1) ∧ (s.left.headD 0≠0 → s.left.tail.headD 0≤2) :=
  ⟨no02_front h.2,fun _ => small_head h.1⟩

theorem reset_preserves_small (s : Section) (h : LeftSmall s) (ha : Avoid201 s) (R : List Nat) :
    let s' := resetOut (s.left.headD 0) (s.left.tail.headD 0) s.left.tail.tail R
    LeftSmall s' ∧ PhaseSmall s' ∧ GapGood s' := by
  let a := s.left.headD 0
  let b := s.left.tail.headD 0
  let L := s.left.tail.tail
  have hb : b≤2 := small_head h.1
  have hL : ∀ x ∈ L, x≤2 := small_tail h.1
  have hn : No02 L := no02_tail (no02_tail h.2)
  have hz : b=0 → L.headD 0≤1 := no02_front (no02_tail h.2)
  have hh : a=0 → b≤1 := no02_front h.2
  have hg := (reset_gap_iff a b L R).mpr ⟨hh,fun _ => hb⟩
  refine ⟨?_,?_,hg⟩
  · change LeftSmall (resetOut a b L R)
    by_cases h0 : a=0
    · cases R <;> simpa only [LeftSmall,resetOut,h0,ite_true] using And.intro (small_tail hL) hn
    · cases R <;> simpa only [LeftSmall,resetOut,h0,ite_false] using And.intro (small_tail hL) hn
  · change PhaseSmall (resetOut a b L R)
    by_cases h0 : a=0
    · cases R <;> simp only [PhaseSmall,resetOut,h0,ite_true] <;> omega
    · have hs : b+1=1 → L.headD 0≤1 ∧ (a=2 → L.headD 0=0) := by
        intro hp
        have hb0 : b=0 := by omega
        refine ⟨hz hb0,?_⟩
        intro hr
        have hc : L.headD 0≠1 := ha hr hb0
        have hle := hz hb0
        omega
      cases R <;> simpa only [PhaseSmall,resetOut,h0,ite_false,List.headD_cons] using hs

theorem rightGood_odd_end {n : Nat} (h : RightGood [n]) (ho : n%2≠0) : 1≤n/2 := by
  cases h with
  | one n hp hm => omega

theorem left_gap2_small (s : Section) (h : LeftSmall s) (n : Nat) (hn : 0<n) (R : List Nat) :
    LeftSmall (mkGap ((s.left.headD 0+n)::s.left.tail) 3 R) ∧
      PhaseSmall (mkGap ((s.left.headD 0+n)::s.left.tail) 3 R) := by
  refine ⟨⟨h.1,no02_cons_pos _ _ (by omega) (no02_tail h.2)⟩,?_⟩
  cases R <;> simp [PhaseSmall,mkGap]

theorem sweep1_small (s : Section) (n : Nat) (R : List Nat)
    (hg : s.gap=1) (hr : s.right=n::R) (h : LeftSmall s) (hp : PhaseSmall s) (hR : RightGood (n::R))
    {t : Nat} {s' : Section} (he : sweep1 (s.left.headD 0) s.left.tail n R=some (t,s')) :
    LeftSmall s' ∧ PhaseSmall s' := by
  have hs := hp hg
  rw [hr] at hs
  let a := s.left.headD 0
  let L := s.left.tail
  have ha : a≤1 := hs.1
  have h2 : n=2 → a=0 := hs.2
  have hL : ∀ x ∈ L, x≤2 := h.1
  have hN : No02 L := no02_tail h.2
  have hn := rightGood_head hR
  unfold sweep1 at he
  split at he
  · contradiction
  · split at he
    · rename_i hEven
      obtain ⟨_,hEq⟩ := Prod.mk.inj (Option.some.inj he)
      subst s'
      let k := n/2-1
      have hc : (List.replicate k 1 ++ (a+1)::L).headD 0≤1 := by
        cases hk : k with
        | zero =>
          have hn2 : n=2 := by omega
          have hz := h2 hn2
          simp [hk,hz]
        | succ j => simp [hk,List.replicate_succ]
      have hh := no02_cons_zero _ hc (no02_ones k (a+1) L (by omega) hN)
      constructor
      · exact ⟨by
          intro x hx
          rcases List.mem_cons.mp hx with rfl|hx
          · omega
          · exact small_ones k (a+1) L (by omega) hL x hx,
          no02_cons_zero _ (by exact Nat.zero_le 1) hh⟩
      · cases R <;> simp [PhaseSmall,mkGap]
    · rename_i hOdd
      split at he
      · obtain ⟨_,hEq⟩ := Prod.mk.inj (Option.some.inj he)
        subst s'
        have hk : 1≤n/2 := rightGood_odd_end hR hOdd
        have hc : (List.replicate (n/2) 1 ++ (a+1)::L).headD 0≤1 := by
          cases hnk : n/2 with
          | zero => omega
          | succ j => simp [List.replicate_succ]
        have hh := no02_cons_zero _ hc (no02_ones (n/2) (a+1) L (by omega) hN)
        constructor
        · exact ⟨by
            intro x hx
            rcases List.mem_cons.mp hx with rfl|hx
            · omega
            · exact small_ones (n/2) (a+1) L (by omega) hL x hx,
            no02_cons_pos 1 _ (by omega) hh⟩
        · simp [PhaseSmall]
      · contradiction
      · rename_i m R'
        obtain ⟨_,hEq⟩ := Prod.mk.inj (Option.some.inj he)
        subst s'
        have hm : 3≤m+1 := by cases hR with | cons _ _ _ _ hb _ => exact hb
        constructor
        · exact ⟨small_ones (n/2) (a+1) L (by omega) hL,no02_cons_pos m _ (by omega) (no02_ones (n/2) (a+1) L (by omega) hN)⟩
        · cases R' <;> simp [PhaseSmall,mkGap]

def SmallInvariant (s : Section) : Prop := RightGood s.right ∧ GapGood s ∧ LeftSmall s ∧ PhaseSmall s

theorem initial_small : SmallInvariant initialSection := by
  refine ⟨.nil,Or.inl ⟨rfl,rfl⟩,⟨?_,.one 1⟩,?_⟩
  · simp [initialSection]
  · simp [PhaseSmall,initialSection]

theorem small_step {s s' : Section} {t : Nat} (h : SmallInvariant s)
    (ha : s.gap=0 ∨ s.gap=3 → Avoid201 s) (he : wholeStep s=some (t,s')) : SmallInvariant s' := by
  have hr := rightGood_wholeStep h.1 he
  obtain ⟨hR,hg,hl,hp⟩ := h
  refine ⟨hr,?_⟩
  rcases s with ⟨L,g,R⟩
  unfold wholeStep at he
  simp only at he
  split at he
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'
    obtain ⟨hl',hp',hg'⟩ := reset_preserves_small ⟨L,0,[]⟩ hl (ha (Or.inl rfl)) []
    exact ⟨hg',hl',hp'⟩
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'
    obtain ⟨hl',hp',hg'⟩ := reset_preserves_small ⟨L,3,R⟩ hl (ha (Or.inr rfl)) R
    exact ⟨hg',hl',hp'⟩
  · exact ⟨sweep1_gap he,sweep1_small _ _ _ rfl rfl hl hp hR he⟩
  · split at he
    · contradiction
    · rename_i hn
      obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s'
      exact ⟨mkGap_good _ _ _ (by omega),left_gap2_small _ hl _ (by omega) _⟩
  · contradiction

/-- All the numerical safety conditions follow from avoiding one exact
    prefix at reset configurations. I may use either stack and arithmetic. -/
theorem unbounded_avoid201 (I : Section → Prop) (hi : I initialSection)
    (hc : ∀ s s' t, I s → SmallInvariant s → wholeStep s=some (t,s') → I s')
    (ha : ∀ s, I s → SmallInvariant s → s.gap=0 ∨ s.gap=3 → Avoid201 s) (k : Nat) :
    ∃ t, k≤t ∧ ∃ s, (I s ∧ SmallInvariant s) ∧ LiveAt t ⟨0,[],[]⟩ s.encode := by
  apply unbounded_run0 (fun s => I s ∧ SmallInvariant s) ⟨hi,initial_small⟩ _ k
  intro s hs
  obtain ⟨t,s',he⟩ := wholeStep_total s hs.2.1 hs.2.2.1
  exact ⟨t,s',he,hc s s' t hs.1 hs.2 he,small_step hs.2 (ha s hs.1 hs.2) he⟩

#print axioms small_step
#print axioms unbounded_avoid201
end BB6Coverage.Agent47H081
