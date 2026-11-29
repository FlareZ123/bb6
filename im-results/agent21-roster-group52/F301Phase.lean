import F301Section

namespace BB6.Agent21F301
open BB6.Coverage BB6.RosterMerge
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- A phase configuration has a permanently present second right bit. -/
abbrev phaseCfg (odd : Bool) (l t : List Bool) := cfg 0 l (odd :: true :: t)

structure Exit where
  clock : Nat
  left : List Bool
  tail : List Bool
  deriving DecidableEq, Repr

/-- The five-word prefix code on the left stack: 00, 01, 100, 101, 11.
    Missing bits are zero. Codewords 01 and 101 continue the leftward
    phase, while 00, 100, 11 return to the even-head phase. -/
def leftExit (l t : List Bool) : Exit :=
  if get l 0 = false then
    let l' := l.tail.tail
    let t' := false :: true :: t
    if get l 1 then
      let e := leftExit l' t'
      ⟨2+e.clock,e.left,e.tail⟩
    else ⟨2,l',t'⟩
  else if get l 1 = false then
    let l' := l.tail.tail.tail
    let t' := push false (push false (push false t))
    if get l 2 then
      let e := leftExit l' t'
      ⟨7+e.clock,e.left,e.tail⟩
    else ⟨7,l',t'⟩
  else ⟨8,l.tail.tail,push false (push false t)⟩
termination_by l.length
decreasing_by
  all_goals simp_wf
  · cases l with
    | nil => simp [RosterMerge.get] at *
    | cons b l => cases l with
      | nil => simp [RosterMerge.get] at *
      | cons b' l => simp; omega
  · cases l with
    | nil => simp [RosterMerge.get] at *
    | cons b l => cases l with
      | nil => simp [RosterMerge.get] at *
      | cons b' l => cases l with
        | nil => simp [RosterMerge.get] at *
        | cons b'' l => simp; omega

/-- Exact one-codeword semantics. -/
theorem phaseA (l t : List Bool) (h0 : RosterMerge.get l 0 = false) :
    runR machine 2 (phaseCfg true l t) =
      phaseCfg (RosterMerge.get l 1) l.tail.tail (false :: true :: t) := by
  have hs := leftCase_run l (true :: true :: t) (by rfl)
  simpa [leftCase,h0,push,phaseCfg] using hs

theorem phaseC (l t : List Bool) (h0 : RosterMerge.get l 0 = true)
    (h1 : RosterMerge.get l 1 = false) :
    runR machine 7 (phaseCfg true l t) =
      phaseCfg (RosterMerge.get l 2) l.tail.tail.tail (push false (push false (push false t))) := by
  have hs := leftCase_run l (true :: true :: t) (by rfl)
  simpa [leftCase,h0,h1,phaseCfg,push,show RosterMerge.get (true :: true :: t) 1 = true from rfl] using hs

theorem phaseD (l t : List Bool) (h0 : RosterMerge.get l 0 = true)
    (h1 : RosterMerge.get l 1 = true) :
    runR machine 8 (phaseCfg true l t) =
      phaseCfg false l.tail.tail (push false (push false t)) := by
  have hs := leftCase_run l (true :: true :: t) (by rfl)
  simpa [leftCase,h0,h1,phaseCfg,push,show RosterMerge.get (true :: true :: t) 1 = true from rfl] using hs

/-- Exact finite leftward normalization on arbitrary finite stacks. -/
theorem leftExit_run_phase301 (l t : List Bool) :
    runR machine (leftExit l t).clock (phaseCfg true l t) =
      phaseCfg false (leftExit l t).left (leftExit l t).tail := by
  induction l,t using leftExit.induct with
  | case1 l t h0 l' t' h1 ih =>
    rw [leftExit]
    simp only [h0,h1,ite_true]
    rw [runR_add,phaseA l t h0,h1]
    exact ih
  | case2 l t h0 h1 =>
    have hz : RosterMerge.get l 1 = false := by cases e : RosterMerge.get l 1 <;> simp_all
    rw [leftExit]
    simp only [h0,hz,ite_true,Bool.false_eq_true,ite_false]
    simpa only [hz] using phaseA l t h0
  | case3 l t h0 h1 l' t' h2 ih =>
    have h0' : RosterMerge.get l 0 = true := by cases e : RosterMerge.get l 0 <;> simp_all
    rw [leftExit]
    simp only [h0',h1,h2,Bool.true_eq_false,ite_false,ite_true]
    rw [runR_add,phaseC l t h0' h1,h2]
    exact ih
  | case4 l t h0 h1 h2 =>
    have h0' : RosterMerge.get l 0 = true := by cases e : RosterMerge.get l 0 <;> simp_all
    have hz : RosterMerge.get l 2 = false := by cases e : RosterMerge.get l 2 <;> simp_all
    rw [leftExit]
    simp only [h0',h1,hz,Bool.true_eq_false,Bool.false_eq_true,ite_false,ite_true]
    simpa only [hz] using phaseC l t h0' h1
  | case5 l t h0 h1 =>
    have h0' : RosterMerge.get l 0 = true := by cases e : RosterMerge.get l 0 <;> simp_all
    have h1' : RosterMerge.get l 1 = true := by cases e : RosterMerge.get l 1 <;> simp_all
    rw [leftExit]
    simp only [h0',h1',Bool.true_eq_false,ite_false]
    exact phaseD l t h0' h1'

/-- The even-phase right sweep consumes the initial head and all consecutive
    ones. The first zero is retained as the start of s. -/
def evenLeft (l t : List Bool) : List Bool :=
  clearPush ((splitOnes t).1+1) (push true l)

def evenSuffix (t : List Bool) : List Bool := (splitOnes t).2

def evenSweepClock (t : List Bool) : Nat := (splitOnes t).1+2

theorem even_sweep_run (l t : List Bool) :
    runR machine (evenSweepClock t) (phaseCfg false l t) =
      cfg 1 (evenLeft l t) (evenSuffix t) := by
  have hs := splitOnes_spec t
  have hb := sweepB_f301 ((splitOnes t).1+1) (push true l) (evenSuffix t)
  have he : List.replicate ((splitOnes t).1+1) true ++ evenSuffix t = true :: t := by
    rw [List.replicate_succ,List.cons_append]
    exact congrArg (true :: ·) hs.1.symm
  rw [he] at hb
  unfold evenSweepClock evenLeft
  rw [show (splitOnes t).1+2 = 1+((splitOnes t).1+1) by omega,runR_add]
  rw [stepA0 l (false :: true :: t) (by rfl)]
  exact hb

/-- Compress an entire rightward phase and, if necessary, its following
    leftward normalization. The only failure is the actual halt query. -/
def evenStep (l t : List Bool) : Section :=
  let L := evenLeft l t
  let s := evenSuffix t
  let w := evenSweepClock t
  if get s 1 = false then
    let e := leftExit L s.tail.tail
    ⟨w+2+e.clock,phaseCfg false e.left e.tail⟩
  else if get s 2 = false then
    ⟨w+3,phaseCfg false (push true L) s.tail.tail.tail⟩
  else if get s 3 = true then
    ⟨w+4,none⟩
  else if get s 4 = false then
    ⟨w+7,phaseCfg false (push false (push false (push true L))) s.tail.tail.tail.tail.tail⟩
  else
    let e := leftExit L (push false (push false (push false s.tail.tail.tail.tail.tail)))
    ⟨w+8+e.clock,phaseCfg false e.left e.tail⟩

/-- All even-phase transitions, with exact primitive times. -/
theorem evenStep_run_phase301 (l t : List Bool) :
    runR machine (evenStep l t).clock (phaseCfg false l t) = (evenStep l t).next := by
  have hs : RosterMerge.get (evenSuffix t) 0 = false := (splitOnes_spec t).2
  have hr := rightCase_run (evenLeft l t) (evenSuffix t) hs
  unfold evenStep
  simp only
  split <;> rename_i h1
  · simp only
    rw [runR_add,runR_add,even_sweep_run]
    simp only [rightCase,h1,ite_true] at hr
    rw [hr]
    exact leftExit_run_phase301 _ _
  · have h1' : RosterMerge.get (evenSuffix t) 1 = true := by cases e : RosterMerge.get (evenSuffix t) 1 <;> simp_all
    split <;> rename_i h2
    · simp only
      rw [runR_add,even_sweep_run]
      simp only [rightCase,h1',Bool.true_eq_false,ite_false,h2,ite_true] at hr
      exact hr
    · have h2' : RosterMerge.get (evenSuffix t) 2 = true := by cases e : RosterMerge.get (evenSuffix t) 2 <;> simp_all
      split <;> rename_i h3
      · simp only
        rw [runR_add,even_sweep_run]
        simp only [rightCase,h1',h2',Bool.true_eq_false,ite_false,h3,ite_true] at hr
        exact hr
      · have h3' : RosterMerge.get (evenSuffix t) 3 = false := by cases e : RosterMerge.get (evenSuffix t) 3 <;> simp_all
        split <;> rename_i h4
        · simp only
          rw [runR_add,even_sweep_run]
          simp only [rightCase,h1',h2',h3',Bool.true_eq_false,Bool.false_eq_true,ite_false,h4,ite_true] at hr
          exact hr
        · have h4' : RosterMerge.get (evenSuffix t) 4 = true := by cases e : RosterMerge.get (evenSuffix t) 4 <;> simp_all
          simp only
          rw [runR_add,runR_add,even_sweep_run]
          simp only [rightCase,h1',h2',h3',h4',Bool.true_eq_false,Bool.false_eq_true,ite_false] at hr
          rw [hr]
          exact leftExit_run_phase301 _ _

/-- Exactly one fatal pattern after the initial right sweep. -/
theorem evenStep_none_iff_phase301 (l t : List Bool) : (evenStep l t).next = none ↔
    RosterMerge.get (evenSuffix t) 1 = true ∧
    RosterMerge.get (evenSuffix t) 2 = true ∧
    RosterMerge.get (evenSuffix t) 3 = true := by
  unfold evenStep
  simp only
  cases e1 : RosterMerge.get (evenSuffix t) 1 <;>
    cases e2 : RosterMerge.get (evenSuffix t) 2 <;>
    cases e3 : RosterMerge.get (evenSuffix t) 3 <;>
    cases e4 : RosterMerge.get (evenSuffix t) 4 <;> simp [e1,e2,e3,e4]

theorem evenStep_cases (l t : List Bool) :
    (evenStep l t).next = none ∨ ∃ l' t', (evenStep l t).next = phaseCfg false l' t' := by
  unfold evenStep
  simp only
  repeat' split
  all_goals first | exact Or.inl rfl | exact Or.inr ⟨_,_,rfl⟩

theorem evenStep_positive (l t : List Bool) : 0 < (evenStep l t).clock := by
  unfold evenStep evenSweepClock
  simp only
  repeat' split
  all_goals simp only
  all_goals omega

theorem evenStep_terminal_phase301 (l t : List Bool) (hn : (evenStep l t).next = none) :
    RHalt machine (phaseCfg false l t) (evenStep l t).clock := by
  have dead := evenStep_run_phase301 l t
  rw [hn] at dead
  refine ⟨by rw [dead]; rfl, ?_⟩
  have h := (evenStep_none_iff_phase301 l t).mp hn
  have hs : RosterMerge.get (evenSuffix t) 0 = false := (splitOnes_spec t).2
  have hrnone : (rightCase (evenLeft l t) (evenSuffix t)).next = none := (rightCase_none_iff _ _).mpr h
  have ht := rightCase_terminal _ _ hs hrnone
  have hc : (evenStep l t).clock = evenSweepClock t + 4 := by
    unfold evenStep
    simp [h.1,h.2.1,h.2.2]
  rw [hc]
  have hp : runR machine (evenSweepClock t + 3) (phaseCfg false l t) =
    cfg 4 (push false (push false (push true (evenLeft l t)))) (evenSuffix t).tail.tail.tail := by
    rw [runR_add,even_sweep_run]
    exact ht.2
  intro i hi
  exact prefix_live _ _ _ _ _ hp (by omega)

inductive EvenHalt : List Bool → List Bool → Nat → Prop where
  | terminal (l t : List Bool) (h : (evenStep l t).next = none) : EvenHalt l t (evenStep l t).clock
  | advance (l t l' t' : List Bool) (n : Nat)
      (h : (evenStep l t).next = phaseCfg false l' t') (ht : EvenHalt l' t' n) :
      EvenHalt l t ((evenStep l t).clock+n)

theorem evenHalt_sound {l t : List Bool} {n : Nat} (h : EvenHalt l t n) :
    RHalt machine (phaseCfg false l t) n := by
  induction h with
  | terminal l t h => exact evenStep_terminal_phase301 l t h
  | advance l t l' t' n h ht ih =>
    have hr := evenStep_run_phase301 l t
    rw [h] at hr
    exact (halt_after_prefix _ _ _ _ hr n).mpr ih

theorem evenHalt_complete (n : Nat) (l t : List Bool)
    (h : RHalt machine (phaseCfg false l t) n) : EvenHalt l t n := by
  induction n using Nat.strongRecOn generalizing l t with
  | ind n ih =>
    rcases evenStep_cases l t with he | ⟨l',t',he⟩
    · have ht := evenStep_terminal_phase301 l t he
      have eq : n = (evenStep l t).clock := by
        by_cases hlt : n < (evenStep l t).clock
        · have hlive := ht.2 n hlt
          rw [h.1] at hlive
          contradiction
        · by_cases hgt : (evenStep l t).clock < n
          · have hlive := h.2 _ hgt
            rw [ht.1] at hlive
            contradiction
          · omega
      rw [eq]
      exact .terminal l t he
    · have hr := evenStep_run_phase301 l t
      rw [he] at hr
      have hlt : (evenStep l t).clock < n := by
        by_cases hlt : (evenStep l t).clock < n
        · exact hlt
        · have hlive := prefix_live _ _ n _ _ hr (by omega)
          rw [h.1] at hlive
          contradiction
      have hsum : n = (evenStep l t).clock + (n-(evenStep l t).clock) := by omega
      have htail : RHalt machine (phaseCfg false l' t') (n-(evenStep l t).clock) :=
        (halt_after_prefix _ _ _ _ hr _).mp (hsum ▸ h)
      have hsmaller : n-(evenStep l t).clock < n := by
        have := evenStep_positive l t
        omega
      rw [hsum]
      exact .advance l t l' t' _ he (ih _ hsmaller _ _ htail)

theorem evenHalt_iff_phase301 (n : Nat) (l t : List Bool) :
    EvenHalt l t n ↔ RHalt machine (phaseCfg false l t) n :=
  ⟨evenHalt_sound,evenHalt_complete n l t⟩

/-- The first even phase is reached after exactly ten primitive transitions. -/
theorem initial_even : runR machine 10 (cfg 0 [] []) = phaseCfg false [] [] := by decide

theorem root_even_iff_phase301 (n : Nat) :
    EvenHalt [] [] n ↔ RHalt machine (cfg 0 [] []) (10+n) :=
  (evenHalt_iff_phase301 n [] []).trans (halt_after_prefix _ _ _ _ initial_even n).symm

theorem root_nohalt_of_even_nohalt_phase301 (h : ∀ n, ¬ EvenHalt [] [] n) :
    ∀ n, ¬ SectionHalt [] [] n := by
  intro n hh
  have ht := (sectionHalt_iff_f301 n [] []).mp hh
  by_cases hn : n ≤ 10
  · have hlive := prefix_live _ _ n _ _ initial_even hn
    rw [ht.1] at hlive
    contradiction
  · have he : n = 10+(n-10) := by omega
    exact h (n-10) ((root_even_iff_phase301 _).mpr (he ▸ ht))

#print axioms leftExit_run_phase301
#print axioms evenStep_run_phase301
#print axioms evenStep_terminal_phase301
#print axioms evenStep_none_iff_phase301
#print axioms evenHalt_iff_phase301
#print axioms root_even_iff_phase301
#print axioms root_nohalt_of_even_nohalt_phase301
end BB6.Agent21F301
