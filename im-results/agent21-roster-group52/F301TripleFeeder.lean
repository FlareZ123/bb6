import F301Phase

namespace BB6.Agent21F301
open BB6.RosterMerge
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- No three consecutive ones anywhere in the zero-padded phase tail. -/
def TripleFree (t : List Bool) : Prop :=
  ∀ n, get t n = false ∨ get t (n+1) = false ∨ get t (n+2) = false

def FeederFree (t : List Bool) : Prop :=
  get t 0 = false ∨ get t 1 = false

@[simp] theorem get_cons_zero_f301 (b : Bool) (t : List Bool) :
    get (b :: t) 0 = b := rfl
@[simp] theorem get_cons_succ_f301 (b : Bool) (t : List Bool) (n : Nat) :
    get (b :: t) (n+1) = get t n := rfl

theorem tripleFree_tail {t : List Bool} (h : TripleFree t) : TripleFree t.tail := by
  intro n
  simpa only [get_tail, Nat.add_assoc] using h (n+1)

theorem tripleFree_drop_prefix (p t : List Bool) (h : TripleFree (p ++ t)) :
    TripleFree t := by
  induction p with
  | nil => exact h
  | cons b p ih => exact ih (tripleFree_tail h)

theorem tripleFree_evenSuffix (t : List Bool) (h : TripleFree t) :
    TripleFree (evenSuffix t) := by
  have he := (splitOnes_spec t).1
  exact tripleFree_drop_prefix _ _ (he ▸ h)

theorem tripleFree_push_zero (t : List Bool) (h : TripleFree t) :
    TripleFree (push false t) := by
  intro n
  cases n with
  | zero => exact Or.inl (get_push_zero _ _)
  | succ n =>
    simpa only [get_push_succ, Nat.succ_eq_add_one, Nat.add_assoc] using h n

theorem tripleFree_01 (t : List Bool) (h : TripleFree t) (hd : FeederFree t) :
    TripleFree (false :: true :: t) := by
  intro n
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    cases n with
    | zero =>
      simpa [FeederFree] using hd
    | succ n =>
      simpa only [get_cons_succ_f301, Nat.succ_eq_add_one, Nat.add_assoc] using h n

/-- Every leftward normalization emits only 01, 000 or 00.
    If its initial tail is triple-free and does not begin 11, no new
    triple is created; the resulting tail starts with zero. -/
theorem leftExit_tripleFree (l t : List Bool) (h : TripleFree t) (hd : FeederFree t) :
    TripleFree (leftExit l t).tail ∧ get (leftExit l t).tail 0 = false := by
  induction l,t using leftExit.induct with
  | case1 l t h0 l' t' h1 ih =>
    rw [leftExit]
    simp only [h0,h1,ite_true]
    exact ih (tripleFree_01 t h hd) (Or.inl rfl)
  | case2 l t h0 h1 =>
    have hz : get l 1 = false := by cases e : get l 1 <;> simp_all
    rw [leftExit]
    simp only [h0,hz,ite_true,Bool.false_eq_true,ite_false]
    exact ⟨tripleFree_01 t h hd,rfl⟩
  | case3 l t h0 h1 l' t' h2 ih =>
    have h0' : get l 0 = true := by cases e : get l 0 <;> simp_all
    rw [leftExit]
    simp only [h0',h1,h2,Bool.true_eq_false,ite_false,ite_true]
    exact ih (tripleFree_push_zero _ (tripleFree_push_zero _ (tripleFree_push_zero _ h)))
      (Or.inl (get_push_zero _ _))
  | case4 l t h0 h1 h2 =>
    have h0' : get l 0 = true := by cases e : get l 0 <;> simp_all
    have hz : get l 2 = false := by cases e : get l 2 <;> simp_all
    rw [leftExit]
    simp only [h0',h1,hz,Bool.true_eq_false,Bool.false_eq_true,ite_false,ite_true]
    exact ⟨tripleFree_push_zero _ (tripleFree_push_zero _ (tripleFree_push_zero _ h)),
      get_push_zero _ _⟩
  | case5 l t h0 h1 =>
    have h0' : get l 0 = true := by cases e : get l 0 <;> simp_all
    have h1' : get l 1 = true := by cases e : get l 1 <;> simp_all
    rw [leftExit]
    simp only [h0',h1',Bool.true_eq_false,ite_false]
    exact ⟨tripleFree_push_zero _ (tripleFree_push_zero _ h),get_push_zero _ _⟩

/-- New dangerous feeder, strictly earlier than the fatal query:
    at an even section 01^k 00 11, k >= 1. -/
def TripleFeeder (t : List Bool) : Prop :=
  get (evenSuffix t) 1 = false ∧
  get (evenSuffix t) 2 = true ∧ get (evenSuffix t) 3 = true

/-- A triple-free tail cannot halt immediately. If the earlier feeder
    is absent, its next entire even step retains triple-freeness. -/
theorem evenStep_tripleFree_triple301 (l t : List Bool) (h : TripleFree t)
    (hf : ¬ TripleFeeder t) :
    ∃ l' t', (evenStep l t).next = phaseCfg false l' t' ∧ TripleFree t' := by
  have hs := tripleFree_evenSuffix t h
  unfold evenStep
  simp only
  split <;> rename_i h1
  · have hd : FeederFree (evenSuffix t).tail.tail := by
      unfold FeederFree
      simp only [get_tail]
      unfold TripleFeeder at hf
      cases e2 : get (evenSuffix t) 2 <;>
        cases e3 : get (evenSuffix t) 3 <;> simp_all
    have hh := leftExit_tripleFree (evenLeft l t) (evenSuffix t).tail.tail
      (tripleFree_tail (tripleFree_tail hs)) hd
    exact ⟨_,_,rfl,hh.1⟩
  · have h1' : get (evenSuffix t) 1 = true := by cases e : get (evenSuffix t) 1 <;> simp_all
    split <;> rename_i h2
    · exact ⟨_,_,rfl,tripleFree_tail (tripleFree_tail (tripleFree_tail hs))⟩
    · have h2' : get (evenSuffix t) 2 = true := by cases e : get (evenSuffix t) 2 <;> simp_all
      split <;> rename_i h3
      · have hc := hs 1
        simp [h1',h2',h3] at hc
      · have ht := tripleFree_tail (tripleFree_tail (tripleFree_tail
          (tripleFree_tail (tripleFree_tail hs))))
        split
        · exact ⟨_,_,rfl,ht⟩
        · have hh := leftExit_tripleFree (evenLeft l t)
            (push false (push false (push false (evenSuffix t).tail.tail.tail.tail.tail)))
            (tripleFree_push_zero _ (tripleFree_push_zero _ (tripleFree_push_zero _ ht)))
            (Or.inl (get_push_zero _ _))
          exact ⟨_,_,rfl,hh.1⟩

/-- Actual finite even-section reachability of the earlier feeder. -/
inductive FeederHit : List Bool → List Bool → Prop where
  | hit (l t : List Bool) (h : TripleFeeder t) : FeederHit l t
  | advance (l t l' t' : List Bool)
      (h : (evenStep l t).next = phaseCfg false l' t') (ht : FeederHit l' t') :
      FeederHit l t

theorem evenHalt_implies_feeder_triple301 {l t : List Bool} {n : Nat}
    (hh : EvenHalt l t n) (h : TripleFree t) : FeederHit l t := by
  induction hh with
  | terminal l t ht =>
    by_cases hf : TripleFeeder t
    · exact .hit l t hf
    · obtain ⟨l',t',he,_⟩ := evenStep_tripleFree_triple301 l t h hf
      rw [ht] at he
      contradiction
  | advance l t l' t' n ht _ ih =>
    by_cases hf : TripleFeeder t
    · exact .hit l t hf
    · obtain ⟨l'',t'',he,hs⟩ := evenStep_tripleFree_triple301 l t h hf
      rw [ht] at he
      simp [phaseCfg,cfg] at he
      rcases he with ⟨rfl,rfl⟩
      exact .advance _ _ _ _ ht (ih hs)

theorem root_evenHalt_implies_feeder_triple301 (n : Nat) (hh : EvenHalt [] [] n) :
    FeederHit [] [] := by
  apply evenHalt_implies_feeder_triple301 hh
  intro n
  exact Or.inl (by cases n <;> rfl)

#print axioms evenStep_tripleFree_triple301
#print axioms evenHalt_implies_feeder_triple301
#print axioms root_evenHalt_implies_feeder_triple301

/-- Prefixing by a zero cannot erase an existing triple. -/
theorem tripleFree_unpush_zero (t : List Bool) (h : TripleFree (push false t)) :
    TripleFree t := by
  intro n
  simpa only [get_push_succ, Nat.add_assoc] using h (n+1)

/-- Left normalization never erases a triple already in the tail. -/
theorem leftExit_input_tripleFree_triple301 (l t : List Bool)
    (h : TripleFree (leftExit l t).tail) : TripleFree t := by
  induction l,t using leftExit.induct with
  | case1 l t h0 l' t' h1 ih =>
    rw [leftExit] at h
    simp only [h0,h1,ite_true] at h
    exact tripleFree_tail (tripleFree_tail (ih h))
  | case2 l t h0 h1 =>
    have hz : get l 1 = false := by cases e : get l 1 <;> simp_all
    rw [leftExit] at h
    simp only [h0,hz,ite_true,Bool.false_eq_true,ite_false] at h
    exact tripleFree_tail (tripleFree_tail h)
  | case3 l t h0 h1 l' t' h2 ih =>
    have h0' : get l 0 = true := by cases e : get l 0 <;> simp_all
    rw [leftExit] at h
    simp only [h0',h1,h2,Bool.true_eq_false,ite_false,ite_true] at h
    exact tripleFree_unpush_zero _ (tripleFree_unpush_zero _ (tripleFree_unpush_zero _ (ih h)))
  | case4 l t h0 h1 h2 =>
    have h0' : get l 0 = true := by cases e : get l 0 <;> simp_all
    have hz : get l 2 = false := by cases e : get l 2 <;> simp_all
    rw [leftExit] at h
    simp only [h0',h1,hz,Bool.true_eq_false,Bool.false_eq_true,ite_false] at h
    exact tripleFree_unpush_zero _ (tripleFree_unpush_zero _ (tripleFree_unpush_zero _ h))
  | case5 l t h0 h1 =>
    have h0' : get l 0 = true := by cases e : get l 0 <;> simp_all
    have h1' : get l 1 = true := by cases e : get l 1 <;> simp_all
    rw [leftExit] at h
    simp only [h0',h1',Bool.true_eq_false,ite_false] at h
    exact tripleFree_unpush_zero _ (tripleFree_unpush_zero _ h)

theorem clearPush_head_zero (k : Nat) (l : List Bool) :
    get (clearPush (k+1) l) 0 = false := by
  induction k generalizing l with
  | zero => exact get_push_zero _ _
  | succ k ih => exact ih (push false l)

theorem clearPush_two_zero (k : Nat) (l : List Bool) :
    get (clearPush (k+2) l) 1 = false := by
  induction k generalizing l with
  | zero => rw [clearPush,clearPush,clearPush,get_push_succ,get_push_zero]
  | succ k ih => exact ih (push false l)

theorem evenLeft_head_zero (l t : List Bool) : get (evenLeft l t) 0 = false :=
  clearPush_head_zero _ _

/-- At every feeder the next even phase really contains a triple, independent
    of the entire left stack. This is not an abstract false-positive edge. -/
theorem feeder_forces_triple_triple301 (l t : List Bool) (hf : TripleFeeder t) :
    ∃ l' t', (evenStep l t).next = phaseCfg false l' t' ∧ ¬ TripleFree t' := by
  rcases hf with ⟨h1,h2,h3⟩
  let u := (evenSuffix t).tail.tail
  let L := evenLeft l t
  have hbad : ¬ TripleFree (false :: true :: u) := by
    intro h
    have hc := h 1
    simp only [get_cons_succ_f301,get_cons_zero_f301,get_tail,u] at hc
    simp [h2,h3] at hc
  have hz : get L 0 = false := evenLeft_head_zero _ _
  have hbad' : ¬ TripleFree (leftExit L u).tail := by
    rw [leftExit]
    simp only [hz,ite_true]
    split
    · exact fun h => hbad (leftExit_input_tripleFree_triple301 _ _ h)
    · exact hbad
  refine ⟨(leftExit L u).left,(leftExit L u).tail,?_,hbad'⟩
  unfold evenStep
  simp only [h1,ite_true,L,u]

/-- A long feeder (k >= 2) halts after exactly one more even section,
    since its first left normalization exits immediately with 01 11. -/
theorem long_feeder_halts_next_triple301 (l t : List Bool) (hf : TripleFeeder t)
    (hk : 0 < (splitOnes t).1) :
    ∃ l' t', (evenStep l t).next = phaseCfg false l' t' ∧
      (evenStep l' t').next = none := by
  rcases hf with ⟨h1,h2,h3⟩
  let u := (evenSuffix t).tail.tail
  let L := evenLeft l t
  have hz : get L 0 = false := evenLeft_head_zero _ _
  have hz1 : get L 1 = false := by
    unfold L evenLeft
    have he : (splitOnes t).1+1 = ((splitOnes t).1-1)+2 := by omega
    rw [he]
    exact clearPush_two_zero _ _
  have hx : leftExit L u = ⟨2,L.tail.tail,false :: true :: u⟩ := by
    rw [leftExit]
    simp only [hz,hz1,ite_true,Bool.false_eq_true,ite_false]
  refine ⟨L.tail.tail,false :: true :: u,?_,?_⟩
  · unfold evenStep
    simp only [h1,ite_true]
    change phaseCfg false (leftExit L u).left (leftExit L u).tail = _
    rw [hx]
  · unfold evenStep evenSuffix splitOnes
    simp only [get_cons_succ_f301,get_cons_zero_f301, u,get_tail]
    simp [h2,h3]

#print axioms leftExit_input_tripleFree_triple301
#print axioms feeder_forces_triple_triple301
#print axioms long_feeder_halts_next_triple301

/-- Close the authentic blank-root obligation once the new feeder is excluded. -/
theorem root_nohalt_of_no_feeder_triple301 (h : ¬ FeederHit [] []) :
    ∀ n, ¬ SectionHalt [] [] n :=
  root_nohalt_of_even_nohalt_phase301 (fun n hn => h (root_evenHalt_implies_feeder_triple301 n hn))

open BB6.Coverage BB6.Agent13BlankDelay in
theorem group52_weighted_of_no_feeder_triple301 (B : Nat) (h : ¬ FeederHit [] []) :
    WeightedBound B (BB6.CoverageAdapter.toAgent8Machine (literal BB6.Agent21Group52.member0)) ∧
    WeightedBound B (BB6.CoverageAdapter.toAgent8Machine (literal BB6.Agent21Group52.member1)) ∧
    WeightedBound B (BB6.CoverageAdapter.toAgent8Machine (literal BB6.Agent21Group52.member2)) ∧
    WeightedBound B (BB6.CoverageAdapter.toAgent8Machine (literal BB6.Agent21Group52.member3)) :=
  all_group52_weighted_f301 B (root_nohalt_of_no_feeder_triple301 h)

#print axioms root_nohalt_of_no_feeder_triple301
#print axioms group52_weighted_of_no_feeder_triple301

end BB6.Agent21F301
