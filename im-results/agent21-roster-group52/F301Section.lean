import Group52Witness

namespace BB6.Agent21F301
open BB6.Coverage BB6.RosterMerge BB6.Agent13BlankDelay
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Exact literal transition table, in state order A..F. -/
def machine : SimpleMachine := fun q b =>
  match q.val, b with
  | 0, false => some (true,true,1)
  | 0, true  => some (false,false,3)
  | 1, false => some (true,true,2)
  | 1, true  => some (false,true,1)
  | 2, false => some (true,false,0)
  | 2, true  => some (false,true,3)
  | 3, false => some (true,false,0)
  | 3, true  => some (false,true,4)
  | 4, false => some (true,true,5)
  | 5, false => some (false,false,2)
  | 5, true  => some (false,false,5)
  | _, _     => none

@[simp] theorem val0 : (0 : Fin 6).val = 0 := rfl
@[simp] theorem val1 : (1 : Fin 6).val = 1 := rfl
@[simp] theorem val2 : (2 : Fin 6).val = 2 := rfl
@[simp] theorem val3 : (3 : Fin 6).val = 3 := rfl
@[simp] theorem val4 : (4 : Fin 6).val = 4 := rfl
@[simp] theorem val5 : (5 : Fin 6).val = 5 := rfl

abbrev cfg (q : Fin 6) (l r : List Bool) : Option RelCfg := some ⟨q,l,r⟩

@[simp] theorem tail_push (b : Bool) (l : List Bool) : (push b l).tail = l := by
  cases b <;> cases l <;> rfl

/-- One-step reductions independent of all unread tape cells. -/
@[simp] theorem stepA0 (l r : List Bool) (h : get r 0 = false) :
  runR machine 1 (cfg 0 l r) = cfg 1 (push true l) r.tail := by
  simp [runR,step,move,machine,h]
@[simp] theorem stepA1 (l r : List Bool) (h : get r 0 = true) :
  runR machine 1 (cfg 0 l r) = cfg 3 l.tail (push (get l 0) (push false r.tail)) := by
  simp [runR,step,move,machine,h]

/-- Split off a maximal initial run of ones; omitted cells are zero. -/
def splitOnes : List Bool → Nat × List Bool
  | true :: r => let (k,s) := splitOnes r; (k+1,s)
  | r => (0,r)

theorem splitOnes_spec (r : List Bool) :
  r = List.replicate (splitOnes r).1 true ++ (splitOnes r).2 ∧
  get (splitOnes r).2 0 = false := by
  induction r with
  | nil => decide
  | cons b r ih =>
    cases b with
    | false => exact ⟨rfl, rfl⟩
    | true =>
      simp only [splitOnes, List.replicate_succ, List.cons_append, List.cons.injEq, true_and]
      exact ih

/-- The left-stack effect of k successive zero writes. -/
def clearPush : Nat → List Bool → List Bool
  | 0,l => l
  | k+1,l => clearPush k (push false l)

/-- B's unbounded clearing sweep, with the exact zipper output. -/
theorem sweepB_f301 (k : Nat) (l s : List Bool) :
    runR machine k (cfg 1 l (List.replicate k true ++ s)) =
      cfg 1 (clearPush k l) s := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    calc
      _ = runR machine (1+k) (cfg 1 l (true :: (List.replicate k true ++ s))) := by
        rw [show 1+k = k+1 by omega, List.replicate_succ,List.cons_append]
      _ = runR machine k (runR machine 1 (cfg 1 l (true :: (List.replicate k true ++ s)))) := runR_add _ _ _ _
      _ = runR machine k (cfg 1 (push false l) (List.replicate k true ++ s)) := rfl
      _ = _ := ih _

/-- Positive-clock outcomes of one complete A-to-A section. -/
structure Section where
  clock : Nat
  next : Option RelCfg
  deriving DecidableEq, Repr

def leftCase (l r : List Bool) : Section :=
  if get l 0 = false then
    ⟨2,cfg 0 l.tail.tail (push (get l 1) (push true (push false r.tail)))⟩
  else if get r 1 = false then
    ⟨6,cfg 0 (push false l.tail) (push false (push true r.tail.tail))⟩
  else if get l 1 = false then
    ⟨7,cfg 0 l.tail.tail.tail (push (get l 2) (push true (push false (push false (push false r.tail.tail)))))⟩
  else
    ⟨8,cfg 0 l.tail.tail (push false (push true (push false (push false r.tail.tail))))⟩

def rightCase (l s : List Bool) : Section :=
  if get s 1 = false then
    ⟨2,cfg 0 l (push true (push true s.tail.tail))⟩
  else if get s 2 = false then
    ⟨3,cfg 0 (push true l) (push false (push true s.tail.tail.tail))⟩
  else if get s 3 = true then
    ⟨4,none⟩
  else if get s 4 = false then
    ⟨7,cfg 0 (push false (push false (push true l))) (push false (push true s.tail.tail.tail.tail.tail))⟩
  else
    ⟨8,cfg 0 l (push true (push true (push false (push false (push false s.tail.tail.tail.tail.tail)))))⟩

theorem leftCase_run (l r : List Bool) (hr : get r 0 = true) :
    runR machine (leftCase l r).clock (cfg 0 l r) = (leftCase l r).next := by
  unfold leftCase
  split <;> rename_i h0
  · simp [runR,step,move,machine,hr,h0]
  · have h0' : get l 0 = true := by cases e : get l 0 <;> simp_all
    split <;> rename_i h1
    · simp [runR,step,move,machine,hr,h0',h1]
    · have h1' : get r 1 = true := by cases e : get r 1 <;> simp_all
      split <;> rename_i h2
      · simp [runR,step,move,machine,hr,h0',h1',h2]
      · have h2' : get l 1 = true := by cases e : get l 1 <;> simp_all
        simp [runR,step,move,machine,hr,h0',h1',h2']

theorem rightCase_run (l s : List Bool) (hs : get s 0 = false) :
    runR machine (rightCase l s).clock (cfg 1 l s) = (rightCase l s).next := by
  unfold rightCase
  split <;> rename_i h1
  · simp [runR,step,move,machine,hs,h1]
  · have h1' : get s 1 = true := by cases e : get s 1 <;> simp_all
    split <;> rename_i h2
    · simp [runR,step,move,machine,hs,h1',h2]
    · have h2' : get s 2 = true := by cases e : get s 2 <;> simp_all
      split <;> rename_i h3
      · simp [runR,step,move,machine,hs,h1',h2',h3]
      · have h3' : get s 3 = false := by cases e : get s 3 <;> simp_all
        split <;> rename_i h4
        · simp [runR,step,move,machine,hs,h1',h2',h3',h4]
        · have h4' : get s 4 = true := by cases e : get s 4 <;> simp_all
          simp [runR,step,move,machine,hs,h1',h2',h3',h4']

/-- The complete section from a configuration in state A. -/
def nextSection (l r : List Bool) : Section :=
  if get r 0 = true then leftCase l r else
    let (k,s) := splitOnes r.tail
    let result := rightCase (clearPush k (push true l)) s
    ⟨1+k+result.clock,result.next⟩

theorem section_run_f301 (l r : List Bool) :
    runR machine (nextSection l r).clock (cfg 0 l r) = (nextSection l r).next := by
  unfold nextSection
  split <;> rename_i hr
  · exact leftCase_run _ _ hr
  · have hr' : get r 0 = false := by cases e : get r 0 <;> simp_all
    let k := (splitOnes r.tail).1
    let s := (splitOnes r.tail).2
    have hsplit := splitOnes_spec r.tail
    have hb := sweepB_f301 k (push true l) s
    change r.tail = List.replicate k true ++ s ∧ get s 0 = false at hsplit
    rw [← hsplit.1] at hb
    change runR machine (1+k+(rightCase (clearPush k (push true l)) s).clock) (cfg 0 l r) =
      (rightCase (clearPush k (push true l)) s).next
    rw [runR_add,runR_add,stepA0 _ _ hr',hb]
    exact rightCase_run _ _ hsplit.2

theorem leftCase_positive (l r : List Bool) : 0 < (leftCase l r).clock := by
  unfold leftCase
  repeat' split
  all_goals apply Nat.zero_lt_succ

theorem rightCase_positive (l r : List Bool) : 0 < (rightCase l r).clock := by
  unfold rightCase
  repeat' split
  all_goals apply Nat.zero_lt_succ

theorem section_positive (l r : List Bool) : 0 < (nextSection l r).clock := by
  unfold nextSection
  split
  · exact leftCase_positive _ _
  · change 0 < 1 + (splitOnes r.tail).1 + (rightCase _ _).clock
    omega

theorem section_cases (l r : List Bool) :
    (nextSection l r).next = none ∨ ∃ l' r', (nextSection l r).next = cfg 0 l' r' := by
  unfold nextSection
  split
  · unfold leftCase
    repeat' split
    all_goals exact Or.inr ⟨_,_,rfl⟩
  · change (rightCase _ _).next = none ∨ ∃ l' r', (rightCase _ _).next = cfg 0 l' r'
    unfold rightCase
    repeat' split
    all_goals first | exact Or.inl rfl | exact Or.inr ⟨_,_,rfl⟩

/-- When the right-case returns none, precisely its last query halts. -/
theorem rightCase_terminal (l s : List Bool) (hs : get s 0 = false)
    (hn : (rightCase l s).next = none) :
    (rightCase l s).clock = 4 ∧
      runR machine 3 (cfg 1 l s) = cfg 4 (push false (push false (push true l))) s.tail.tail.tail := by
  unfold rightCase at hn ⊢
  split at hn <;> rename_i h1
  · cases hn
  · have h1' : get s 1 = true := by cases e : get s 1 <;> simp_all
    split at hn <;> rename_i h2
    · cases hn
    · have h2' : get s 2 = true := by cases e : get s 2 <;> simp_all
      split at hn <;> rename_i h3
      · constructor
        · simp [h1',h2',h3]
        · simp [runR,step,move,machine,hs,h1',h2']
      · split at hn <;> cases hn

theorem section_terminal_f301 (l r : List Bool) (hn : (nextSection l r).next = none) :
    RHalt machine (cfg 0 l r) (nextSection l r).clock := by
  have dead := section_run_f301 l r
  rw [hn] at dead
  refine ⟨by rw [dead]; rfl, ?_⟩
  unfold nextSection at hn ⊢
  split at hn <;> rename_i hr
  · unfold leftCase at hn
    repeat' split at hn
    all_goals cases hn
  · have hr' : get r 0 = false := by cases e : get r 0 <;> simp_all
    let k := (splitOnes r.tail).1
    let s := (splitOnes r.tail).2
    let L := clearPush k (push true l)
    change (rightCase L s).next = none at hn
    have hsplit := splitOnes_spec r.tail
    change r.tail = List.replicate k true ++ s ∧ get s 0 = false at hsplit
    have hb := sweepB_f301 k (push true l) s
    rw [← hsplit.1] at hb
    have ht := rightCase_terminal L s hsplit.2 hn
    simp only [ite_eq_right hr]
    change ∀ i, i < 1+k+(rightCase L s).clock → (runR machine i (cfg 0 l r)).isSome = true
    rw [ht.1]
    have hp : runR machine (1+k+3) (cfg 0 l r) =
        cfg 4 (push false (push false (push true L))) s.tail.tail.tail := by
      rw [runR_add,runR_add,stepA0 _ _ hr',hb]
      exact ht.2
    intro i hi
    exact prefix_live _ _ _ _ _ hp (by omega)

/-- The unique fatal suffix of a right sweep is `0 111`, beginning at B's
    first zero. The left stack is immaterial to this local event. -/
theorem rightCase_none_iff (l s : List Bool) : (rightCase l s).next = none ↔
    get s 1 = true ∧ get s 2 = true ∧ get s 3 = true := by
  unfold rightCase
  cases e1 : get s 1 <;> cases e2 : get s 2 <;> cases e3 : get s 3 <;>
    cases e4 : get s 4 <;> simp

theorem section_none_iff_f301 (l r : List Bool) : (nextSection l r).next = none ↔
    get r 0 = false ∧
    get (splitOnes r.tail).2 1 = true ∧
    get (splitOnes r.tail).2 2 = true ∧
    get (splitOnes r.tail).2 3 = true := by
  unfold nextSection
  cases hr : get r 0
  · simp [rightCase_none_iff]
  · simp [leftCase]
    repeat' split
    all_goals simp

/-- Halting by a finite sequence of complete A-sections, with total primitive
    transition count including the fatal query. -/
inductive SectionHalt : List Bool → List Bool → Nat → Prop where
  | terminal (l r : List Bool) (h : (nextSection l r).next = none) :
      SectionHalt l r (nextSection l r).clock
  | advance (l r l' r' : List Bool) (n : Nat)
      (h : (nextSection l r).next = cfg 0 l' r') (ht : SectionHalt l' r' n) :
      SectionHalt l r ((nextSection l r).clock + n)

theorem sectionHalt_sound {l r : List Bool} {n : Nat} (h : SectionHalt l r n) :
    RHalt machine (cfg 0 l r) n := by
  induction h with
  | terminal l r h => exact section_terminal_f301 l r h
  | advance l r l' r' n h ht ih =>
    have hr := section_run_f301 l r
    rw [h] at hr
    exact (halt_after_prefix _ _ _ _ hr n).mpr ih

theorem sectionHalt_complete (n : Nat) (l r : List Bool)
    (h : RHalt machine (cfg 0 l r) n) : SectionHalt l r n := by
  induction n using Nat.strongRecOn generalizing l r with
  | ind n ih =>
    rcases section_cases l r with he | ⟨l',r',he⟩
    · have ht := section_terminal_f301 l r he
      have eq : n = (nextSection l r).clock := by
        by_cases hlt : n < (nextSection l r).clock
        · have hlive := ht.2 n hlt
          rw [h.1] at hlive
          contradiction
        · by_cases hgt : (nextSection l r).clock < n
          · have hlive := h.2 _ hgt
            rw [ht.1] at hlive
            contradiction
          · omega
      rw [eq]
      exact .terminal l r he
    · have hr := section_run_f301 l r
      rw [he] at hr
      have hlt : (nextSection l r).clock < n := by
        by_cases hlt : (nextSection l r).clock < n
        · exact hlt
        · have hlive := prefix_live _ _ n _ _ hr (by omega)
          rw [h.1] at hlive
          contradiction
      have hsum : n = (nextSection l r).clock + (n-(nextSection l r).clock) := by omega
      have htail : RHalt machine (cfg 0 l' r') (n-(nextSection l r).clock) :=
        (halt_after_prefix _ _ _ _ hr _).mp (hsum ▸ h)
      have hsmaller : n-(nextSection l r).clock < n := by
        have := section_positive l r
        omega
      rw [hsum]
      exact .advance l r l' r' _ he (ih _ hsmaller _ _ htail)

theorem sectionHalt_iff_f301 (n : Nat) (l r : List Bool) :
    SectionHalt l r n ↔ RHalt machine (cfg 0 l r) n :=
  ⟨sectionHalt_sound,sectionHalt_complete n l r⟩

/-- Literal source identity, checked on the twelve table entries. -/
theorem exact_machine_f301 : conjugates (literal BB6.Agent21Group52.member0)
    machine (fun q => q) false := by
  unfold conjugates
  decide

/-- Exact original blank-root halting equivalence at the primitive clock. -/
theorem blank_section_halt_iff_f301 (n : Nat) :
    SectionHalt [] [] n ↔ HaltsAt (tick (literal BB6.Agent21Group52.member0)) n :=
  (sectionHalt_iff_f301 n [] []).trans
    ((source_halt_iff _ _ _ _ exact_machine_f301 n).symm)

/-- Any all-time exclusion of the fatal section supplies all four literal
    bounds in the already accepted rooted group-52 forest. -/
theorem member0_weighted_of_no_section_halt (B : Nat)
    (h : ∀ n, ¬ SectionHalt [] [] n) :
    WeightedBound B (BB6.CoverageAdapter.toAgent8Machine (literal BB6.Agent21Group52.member0)) := by
  intro n d hn hd
  have ht := (BB6.CoverageAdapter.halts_agree (literal BB6.Agent21Group52.member0) n).mpr hn
  exact False.elim (h (n+1) ((blank_section_halt_iff_f301 _).mpr ht))

/-- Complete weighted transport for all four group-52 literals. -/
theorem all_group52_weighted_f301 (B : Nat) (h : ∀ n, ¬ SectionHalt [] [] n) :
    WeightedBound B (BB6.CoverageAdapter.toAgent8Machine (literal BB6.Agent21Group52.member0)) ∧
    WeightedBound B (BB6.CoverageAdapter.toAgent8Machine (literal BB6.Agent21Group52.member1)) ∧
    WeightedBound B (BB6.CoverageAdapter.toAgent8Machine (literal BB6.Agent21Group52.member2)) ∧
    WeightedBound B (BB6.CoverageAdapter.toAgent8Machine (literal BB6.Agent21Group52.member3)) :=
  BB6.Agent21Group52.all_weighted_bounds_group52 B (member0_weighted_of_no_section_halt B h)

#print axioms sweepB_f301
#print axioms section_run_f301
#print axioms section_terminal_f301
#print axioms section_none_iff_f301
#print axioms sectionHalt_iff_f301
#print axioms exact_machine_f301
#print axioms blank_section_halt_iff_f301
#print axioms all_group52_weighted_f301
end BB6.Agent21F301
