import Raw30ZeroRELF91
import Raw30ZeroRELF91Sweep
import SparseBlankDelay
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30ZeroRELF91Cover
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay
open BB6Coverage.Agent50Zipper (zrun zrun_sound embed read_embed)
open BB6.Agent32Raw30ZeroRELF91 (w)
def parent : PartialMachine := FAR.fromCodes [7,8,11,4,13,17,6,24,22,3,6,24]

theorem root : parent initialSlot = some (some ⟨true,true,1⟩) := rfl
theorem holeD : parent (3,true) = none := rfl
theorem holeF : parent (5,true) = none := rfl

theorem reached (p : PartialMachine) (m : Machine) (hm : compatible p m)
    (n : Nat) (z : Z0) (h : run0 p n ⟨0,[],[]⟩ = some z) :
    ∃ c, run m n blank = some c ∧ readSlot c = (z.q,z.l.headD false) := by
  have hp : (zrun p n start).map project = some z := (run_project p n start).trans h
  cases hz : zrun p n start with
  | none => simp [hz] at hp
  | some u =>
    have he : project u = z := by simpa [hz] using hp
    refine ⟨embed u, ?_, ?_⟩
    · have hr := zrun_sound p m hm n start u hz
      rwa [start_embed] at hr
    · rw [read_embed, ← he]
      rfl

theorem safeNever (m : Machine) (h : NeverHalts m) : WeightedBound 1460 m := by
  intro k d hk hd
  have hn := h (k+1)
  rw [hk.2] at hn
  exact False.elim (Bool.noConfusion hn)

theorem haltBound (m : Machine) (hm : compatible parent m)
    (n : Nat) (hN : n+6 ≤ 1460) (s : Slot) (hh : m s = none)
    (hreach : ∃ c, run m n blank = some c ∧ readSlot c = s) :
    WeightedBound 1460 m := by
  obtain ⟨c,hc,hs⟩ := hreach
  have hn : HaltsAfter m n := by
    constructor
    · simp [hc]
    · exact halting_entry m blank c n hc (by rw [hs,hh])
  intro k d hk hd
  have he := halting_time_unique m k n hk hn
  obtain ⟨s,hp⟩ := (mem_delays_iff (firstOne_terminal parent root m hm)).mp hd
  have h5 := terminal_delay_le_five hp
  omega

theorem totalNever (m : Machine) (htotal : ∀ s, ∃ v, m s = some v) : NeverHalts m := by
  intro a
  induction a with
  | zero => rfl
  | succ a ih =>
    cases h : run m a blank with
    | none => simp [h] at ih
    | some c =>
      obtain ⟨v,hv⟩ := htotal (readSlot c)
      simp [run,h,rawStep,hv]

theorem otherOrdinary (s : Slot) (hd : s ≠ (3,true)) (hf : s ≠ (5,true)) :
    ∃ mv, parent s = some (some mv) := by
  rcases s with ⟨q,a⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a
  all_goals first | exact False.elim (hd rfl) | exact False.elim (hf rfl) | exact ⟨_,rfl⟩

theorem lateBound (m : Machine) (hm : compatible parent m)
    (mv : Move) (ht : m (3,true) = some mv)
    (n : Nat) (hN : n+6 ≤ 1460)
    (hr : ∃ c, run m n blank = some c ∧ readSlot c = (5,true)) :
    WeightedBound 1460 m := by
  cases hf : m (5,true) with
  | none => exact haltBound m hm n hN (5,true) hf hr
  | some v =>
    apply safeNever m
    apply totalNever m
    intro s
    by_cases hD : s = (3,true)
    · subst s; exact ⟨mv,ht⟩
    by_cases hF : s = (5,true)
    · subst s; exact ⟨v,hf⟩
    obtain ⟨u,hu⟩ := otherOrdinary s hD hF
    exact ⟨u,hm s _ hu⟩

theorem run0_mono (p p' : PartialMachine)
    (ext : ∀ s mv, p s = some (some mv) → p' s = some (some mv))
    (n : Nat) (a b : Z0) (h : run0 p n a = some b) :
    run0 p' n a = some b := by
  induction n generalizing a with
  | zero => exact h
  | succ n ih =>
    simp only [run0] at h ⊢
    cases hs : p (a.q,a.l.headD false) with
    | none => simp only [step0,hs,Option.bind_some,id,Option.bind_none,Option.map_none] at h; contradiction
    | some t =>
      cases t with
      | none => simp only [step0,hs,Option.bind_some,id,Option.bind_none,Option.map_none] at h; contradiction
      | some v =>
        have ht := ext (a.q,a.l.headD false) v hs
        simp only [step0,hs,Option.bind_some,id,Option.map_some] at h
        simp only [step0,ht,Option.bind_some,id,Option.map_some]
        exact ih (move0 v a) h

theorem extendD (t : Transition) (s : Slot) (mv : Move)
    (h : parent s = some (some mv)) :
    refine parent (3,true) t s = some (some mv) := by
  by_cases hs : s=(3,true)
  · subst s; rw [holeD] at h; contradiction
  · simpa [refine,hs] using h


theorem seed0 : run0 parent 80 ⟨0,w "",w ""⟩ = some ⟨1,w "11",w "11000011011"⟩ := rfl
theorem seed1 : run0 parent 80 ⟨1,w "11",w "11000011011"⟩ = some ⟨4,w "10111",w "00110000111"⟩ := rfl
theorem seed2 : run0 parent 80 ⟨4,w "10111",w "00110000111"⟩ = some ⟨1,w "01",w "10001100110000011011"⟩ := rfl
theorem seed3 : run0 parent 80 ⟨1,w "01",w "10001100110000011011"⟩ = some ⟨4,w "0011",w "00110011001101111011"⟩ := rfl
theorem seed4 : run0 parent 80 ⟨4,w "0011",w "00110011001101111011"⟩ = some ⟨1,w "1",w "000011001100110011111011"⟩ := rfl
theorem seed5 : run0 parent 80 ⟨1,w "1",w "000011001100110011111011"⟩ = some ⟨2,w "01111011101110111",w "0000000111"⟩ := rfl
theorem seed6 : run0 parent 80 ⟨2,w "01111011101110111",w "0000000111"⟩ = some ⟨4,w "10111011101110111",w "001100000111"⟩ := rfl
theorem seed7 : run0 parent 80 ⟨4,w "10111011101110111",w "001100000111"⟩ = some ⟨1,w "01",w "1000110011001100110011011111"⟩ := rfl
theorem seed8 : run0 parent 80 ⟨1,w "01",w "1000110011001100110011011111"⟩ = some ⟨2,w "0111101110111",w "000011001100111111"⟩ := rfl
theorem seed9 : run0 parent 80 ⟨2,w "0111101110111",w "000011001100111111"⟩ = some ⟨4,w "10111011101110111011101110111",w "1111"⟩ := rfl
theorem seed10 : run0 parent 80 ⟨4,w "10111011101110111011101110111",w "1111"⟩ = some ⟨1,w "10111011101110111",w "000011001100000011011"⟩ := rfl
theorem seed11 : run0 parent 80 ⟨1,w "10111011101110111",w "000011001100000011011"⟩ = some ⟨1,w "011011101110111",w "1100110011001100000011011"⟩ := rfl
theorem seed12 : run0 parent 80 ⟨1,w "011011101110111",w "1100110011001100000011011"⟩ = some ⟨4,w "001111101110111",w "0011001100110011011011011"⟩ := rfl
theorem seed13 : run0 parent 80 ⟨4,w "001111101110111",w "0011001100110011011011011"⟩ = some ⟨4,w "101110111011101110111011101110111",w "011011011"⟩ := rfl
theorem seed14 : run0 parent 80 ⟨4,w "101110111011101110111011101110111",w "011011011"⟩ = some ⟨1,w "011110111",w "100011001100110011001100111011011"⟩ := rfl
theorem seed15 : run0 parent 80 ⟨1,w "011110111",w "100011001100110011001100111011011"⟩ = some ⟨2,w "1111101110111011101110111011101110111",w "1011011"⟩ := rfl
theorem seed16 : run0 parent 80 ⟨2,w "1111101110111011101110111011101110111",w "1011011"⟩ = some ⟨2,w "0111101110111",w "0000110011001100110011000111011"⟩ := rfl
theorem seed17 : run0 parent 80 ⟨2,w "0111101110111",w "0000110011001100110011000111011"⟩ = some ⟨4,w "10111011101110111011101110111",w "00110011000111011"⟩ := rfl
theorem seed18 : run0 parent 12 ⟨4,w "10111011101110111011101110111",w "00110011000111011"⟩ = some ⟨3,w "10111011101110111011101110111011101110111",w "11011"⟩ := rfl
def atD : Z0 := ⟨3,w "10111011101110111011101110111011101110111",w "11011"⟩
theorem prefixRun : run0 parent 1452 ⟨0,[],[]⟩ = some atD := by
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 seed0 seed1) seed2) seed3) seed4) seed5) seed6) seed7) seed8) seed9) seed10) seed11) seed12) seed13) seed14) seed15) seed16) seed17) seed18)
theorem prefix_child (t : Transition) :
    run0 (refine parent (3,true) t) 1452 ⟨0,[],[]⟩ = some atD :=
  run0_mono parent _ (extendD t) 1452 _ _ prefixRun

theorem caseHalt (m : Machine) (hm : compatible parent m) (ht : m (3,true) = none) :
    WeightedBound 1460 m :=
  haltBound m hm 1452 (by decide) (3,true) ht (reached parent m hm 1452 atD prefixRun)

theorem eq0LA : refine parent (3,true) (some ⟨false,false,0⟩) = BB6.Agent32Raw30ZeroRELF91Sweep.D0LA.table := by
  funext s
  rcases s with ⟨q,a⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> rfl
theorem case0LA (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨false,false,0⟩) : WeightedBound 1460 m := by
  have hc := (compatible_refine_iff parent m (3,true) holeD (some ⟨false,false,0⟩)).mpr ⟨hm,ht⟩
  rw [eq0LA] at hc
  exact safeNever m (BB6.Agent32Raw30ZeroRELF91Sweep.D0LA.never m hc)

theorem eq0LC : refine parent (3,true) (some ⟨false,false,2⟩) = BB6.Agent32Raw30ZeroRELF91Sweep.D0LC.table := by
  funext s
  rcases s with ⟨q,a⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> rfl
theorem case0LC (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨false,false,2⟩) : WeightedBound 1460 m := by
  have hc := (compatible_refine_iff parent m (3,true) holeD (some ⟨false,false,2⟩)).mpr ⟨hm,ht⟩
  rw [eq0LC] at hc
  exact safeNever m (BB6.Agent32Raw30ZeroRELF91Sweep.D0LC.never m hc)

theorem eq0RA : refine parent (3,true) (some ⟨false,true,0⟩) = BB6.Agent32Raw30ZeroRELF91Sweep.D0RA.table := by
  funext s
  rcases s with ⟨q,a⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> rfl
theorem case0RA (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨false,true,0⟩) : WeightedBound 1460 m := by
  have hc := (compatible_refine_iff parent m (3,true) holeD (some ⟨false,true,0⟩)).mpr ⟨hm,ht⟩
  rw [eq0RA] at hc
  exact safeNever m (BB6.Agent32Raw30ZeroRELF91Sweep.D0RA.never m hc)

theorem eq0RE : refine parent (3,true) (some ⟨false,true,4⟩) = BB6.Agent32Raw30ZeroRELF91Sweep.D0RE.table := by
  funext s
  rcases s with ⟨q,a⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> rfl
theorem case0RE (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨false,true,4⟩) : WeightedBound 1460 m := by
  have hc := (compatible_refine_iff parent m (3,true) holeD (some ⟨false,true,4⟩)).mpr ⟨hm,ht⟩
  rw [eq0RE] at hc
  exact safeNever m (BB6.Agent32Raw30ZeroRELF91Sweep.D0RE.never m hc)

theorem eq1LB : refine parent (3,true) (some ⟨true,false,1⟩) = BB6.Agent32Raw30ZeroRELF91Sweep.D1LB.table := by
  funext s
  rcases s with ⟨q,a⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> rfl
theorem case1LB (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨true,false,1⟩) : WeightedBound 1460 m := by
  have hc := (compatible_refine_iff parent m (3,true) holeD (some ⟨true,false,1⟩)).mpr ⟨hm,ht⟩
  rw [eq1LB] at hc
  exact safeNever m (BB6.Agent32Raw30ZeroRELF91Sweep.D1LB.never m hc)

theorem eq1RA : refine parent (3,true) (some ⟨true,true,0⟩) = BB6.Agent32Raw30ZeroRELF91Sweep.D1RA.table := by
  funext s
  rcases s with ⟨q,a⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> rfl
theorem case1RA (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨true,true,0⟩) : WeightedBound 1460 m := by
  have hc := (compatible_refine_iff parent m (3,true) holeD (some ⟨true,true,0⟩)).mpr ⟨hm,ht⟩
  rw [eq1RA] at hc
  exact safeNever m (BB6.Agent32Raw30ZeroRELF91Sweep.D1RA.never m hc)

theorem eq1RB : refine parent (3,true) (some ⟨true,true,1⟩) = BB6.Agent32Raw30ZeroRELF91Sweep.D1RB.table := by
  funext s
  rcases s with ⟨q,a⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> rfl
theorem case1RB (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨true,true,1⟩) : WeightedBound 1460 m := by
  have hc := (compatible_refine_iff parent m (3,true) holeD (some ⟨true,true,1⟩)).mpr ⟨hm,ht⟩
  rw [eq1RB] at hc
  exact safeNever m (BB6.Agent32Raw30ZeroRELF91Sweep.D1RB.never m hc)

theorem eq1RC : refine parent (3,true) (some ⟨true,true,2⟩) = BB6.Agent32Raw30ZeroRELF91Sweep.D1RC.table := by
  funext s
  rcases s with ⟨q,a⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> rfl
theorem case1RC (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨true,true,2⟩) : WeightedBound 1460 m := by
  have hc := (compatible_refine_iff parent m (3,true) holeD (some ⟨true,true,2⟩)).mpr ⟨hm,ht⟩
  rw [eq1RC] at hc
  exact safeNever m (BB6.Agent32Raw30ZeroRELF91Sweep.D1RC.never m hc)

theorem eq1RD : refine parent (3,true) (some ⟨true,true,3⟩) = BB6.Agent32Raw30ZeroRELF91Sweep.D1RD.table := by
  funext s
  rcases s with ⟨q,a⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> rfl
theorem case1RD (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨true,true,3⟩) : WeightedBound 1460 m := by
  have hc := (compatible_refine_iff parent m (3,true) holeD (some ⟨true,true,3⟩)).mpr ⟨hm,ht⟩
  rw [eq1RD] at hc
  exact safeNever m (BB6.Agent32Raw30ZeroRELF91Sweep.D1RD.never m hc)

theorem eq0RB : refine parent (3,true) (some ⟨false,true,1⟩) = BB6.Agent32Raw30ZeroRELF91Sweep.D0RB.table := by
  funext s
  rcases s with ⟨q,a⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> rfl
theorem case0RB (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨false,true,1⟩) : WeightedBound 1460 m := by
  have hc := (compatible_refine_iff parent m (3,true) holeD (some ⟨false,true,1⟩)).mpr ⟨hm,ht⟩
  rw [eq0RB] at hc
  exact safeNever m (BB6.Agent32Raw30ZeroRELF91Sweep.D0RB.never m hc)

theorem eq0RC : refine parent (3,true) (some ⟨false,true,2⟩) = BB6.Agent32Raw30ZeroRELF91Sweep.D0RC.table := by
  funext s
  rcases s with ⟨q,a⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> rfl
theorem case0RC (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨false,true,2⟩) : WeightedBound 1460 m := by
  have hc := (compatible_refine_iff parent m (3,true) holeD (some ⟨false,true,2⟩)).mpr ⟨hm,ht⟩
  rw [eq0RC] at hc
  exact safeNever m (BB6.Agent32Raw30ZeroRELF91Sweep.D0RC.never m hc)

theorem eq1LA : refine parent (3,true) (some ⟨true,false,0⟩) = BB6.Agent32Raw30ZeroRELF91Sweep.D1LA.table := by
  funext s
  rcases s with ⟨q,a⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> rfl
theorem case1LA (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨true,false,0⟩) : WeightedBound 1460 m := by
  have hc := (compatible_refine_iff parent m (3,true) holeD (some ⟨true,false,0⟩)).mpr ⟨hm,ht⟩
  rw [eq1LA] at hc
  exact safeNever m (BB6.Agent32Raw30ZeroRELF91Sweep.D1LA.never m hc)

theorem eq1RE : refine parent (3,true) (some ⟨true,true,4⟩) = BB6.Agent32Raw30ZeroRELF91Sweep.D1RE.table := by
  funext s
  rcases s with ⟨q,a⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> rfl
theorem case1RE (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨true,true,4⟩) : WeightedBound 1460 m := by
  have hc := (compatible_refine_iff parent m (3,true) holeD (some ⟨true,true,4⟩)).mpr ⟨hm,ht⟩
  rw [eq1RE] at hc
  exact safeNever m (BB6.Agent32Raw30ZeroRELF91Sweep.D1RE.never m hc)

theorem eq0LB : refine parent (3,true) (some ⟨false,false,1⟩) = BB6.Agent32Raw30ZeroRELF91Sweep.D0LB.table := by
  funext s
  rcases s with ⟨q,a⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> rfl
theorem case0LB (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨false,false,1⟩) : WeightedBound 1460 m := by
  have hc := (compatible_refine_iff parent m (3,true) holeD (some ⟨false,false,1⟩)).mpr ⟨hm,ht⟩
  rw [eq0LB] at hc
  exact safeNever m (BB6.Agent32Raw30ZeroRELF91Sweep.D0LB.never m hc)

theorem eq1LD : refine parent (3,true) (some ⟨true,false,3⟩) = BB6.Agent32Raw30ZeroRELF91Sweep.D1LD.table := by
  funext s
  rcases s with ⟨q,a⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> rfl
theorem case1LD (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨true,false,3⟩) : WeightedBound 1460 m := by
  have hc := (compatible_refine_iff parent m (3,true) holeD (some ⟨true,false,3⟩)).mpr ⟨hm,ht⟩
  rw [eq1LD] at hc
  exact safeNever m (BB6.Agent32Raw30ZeroRELF91Sweep.D1LD.never m hc)

theorem eq1LF : refine parent (3,true) (some ⟨true,false,5⟩) = BB6.Agent32Raw30ZeroRELF91Sweep.D1LF.table := by
  funext s
  rcases s with ⟨q,a⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> rfl
theorem case1LF (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨true,false,5⟩) : WeightedBound 1460 m := by
  have hc := (compatible_refine_iff parent m (3,true) holeD (some ⟨true,false,5⟩)).mpr ⟨hm,ht⟩
  rw [eq1LF] at hc
  exact safeNever m (BB6.Agent32Raw30ZeroRELF91Sweep.D1LF.never m hc)

theorem eq1LC : refine parent (3,true) (some ⟨true,false,2⟩) = BB6.Agent32Raw30ZeroRELF91.OneLC.table := by
  funext s
  rcases s with ⟨q,a⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> rfl
theorem case1LC (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨true,false,2⟩) : WeightedBound 1460 m := by
  have hc := (compatible_refine_iff parent m (3,true) holeD (some ⟨true,false,2⟩)).mpr ⟨hm,ht⟩
  rw [eq1LC] at hc
  exact safeNever m (BB6.Agent32Raw30ZeroRELF91.OneLC.never m hc)

theorem eq0RD : refine parent (3,true) (some ⟨false,true,3⟩) = BB6.Agent32Raw30ZeroRELF91.ZeroRD.table := by
  funext s
  rcases s with ⟨q,a⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> rfl
theorem case0RD (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨false,true,3⟩) : WeightedBound 1460 m := by
  have hc := (compatible_refine_iff parent m (3,true) holeD (some ⟨false,true,3⟩)).mpr ⟨hm,ht⟩
  rw [eq0RD] at hc
  exact safeNever m (BB6.Agent32Raw30ZeroRELF91.ZeroRD.never m hc)

theorem eq0LD : refine parent (3,true) (some ⟨false,false,3⟩) = BB6.Agent32Raw30ZeroRELF91.ZeroLDLF.table false := by
  funext s
  rcases s with ⟨q,a⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> rfl
theorem case0LD (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨false,false,3⟩) : WeightedBound 1460 m := by
  have hc := (compatible_refine_iff parent m (3,true) holeD (some ⟨false,false,3⟩)).mpr ⟨hm,ht⟩
  rw [eq0LD] at hc
  exact safeNever m (BB6.Agent32Raw30ZeroRELF91.ZeroLDLF.zeroLD m hc)

theorem eq0LF : refine parent (3,true) (some ⟨false,false,5⟩) = BB6.Agent32Raw30ZeroRELF91.ZeroLDLF.table true := by
  funext s
  rcases s with ⟨q,a⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> rfl
theorem case0LF (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨false,false,5⟩) : WeightedBound 1460 m := by
  have hc := (compatible_refine_iff parent m (3,true) holeD (some ⟨false,false,5⟩)).mpr ⟨hm,ht⟩
  rw [eq0LF] at hc
  exact safeNever m (BB6.Agent32Raw30ZeroRELF91.ZeroLDLF.zeroLF m hc)

theorem case0LE (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨false,false,4⟩) : WeightedBound 1460 m := by
  let p := refine parent (3,true) (some ⟨false,false,4⟩)
  have hc : compatible p m := (compatible_refine_iff parent m (3,true) holeD (some ⟨false,false,4⟩)).mpr ⟨hm,ht⟩
  have h1 : run0 p 2 atD = some ⟨5,w "111011101110111011101110111011101110111",w "1011011"⟩ := rfl
  have h2 := join0 (prefix_child (some ⟨false,false,4⟩)) h1
  exact lateBound m hm ⟨false,false,4⟩ ht 1454 (by decide) (reached p m hc 1454 _ h2)

theorem case1LE (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨true,false,4⟩) : WeightedBound 1460 m := by
  let p := refine parent (3,true) (some ⟨true,false,4⟩)
  have hc : compatible p m := (compatible_refine_iff parent m (3,true) holeD (some ⟨true,false,4⟩)).mpr ⟨hm,ht⟩
  have h1 : run0 p 2 atD = some ⟨5,w "111011101110111011101110111011101110111",w "1111011"⟩ := rfl
  have h2 := join0 (prefix_child (some ⟨true,false,4⟩)) h1
  exact lateBound m hm ⟨true,false,4⟩ ht 1454 (by decide) (reached p m hc 1454 _ h2)

theorem case0RF (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨false,true,5⟩) : WeightedBound 1460 m := by
  let p := refine parent (3,true) (some ⟨false,true,5⟩)
  have hc : compatible p m := (compatible_refine_iff parent m (3,true) holeD (some ⟨false,true,5⟩)).mpr ⟨hm,ht⟩
  have h1 : run0 p 1 atD = some ⟨5,w "100111011101110111011101110111011101110111",w "1011"⟩ := rfl
  have h2 := join0 (prefix_child (some ⟨false,true,5⟩)) h1
  exact lateBound m hm ⟨false,true,5⟩ ht 1453 (by decide) (reached p m hc 1453 _ h2)

theorem case1RF (m : Machine) (hm : compatible parent m)
    (ht : m (3,true) = some ⟨true,true,5⟩) : WeightedBound 1460 m := by
  let p := refine parent (3,true) (some ⟨true,true,5⟩)
  have hc : compatible p m := (compatible_refine_iff parent m (3,true) holeD (some ⟨true,true,5⟩)).mpr ⟨hm,ht⟩
  have h1 : run0 p 1 atD = some ⟨5,w "110111011101110111011101110111011101110111",w "1011"⟩ := rfl
  have h2 := join0 (prefix_child (some ⟨true,true,5⟩)) h1
  exact lateBound m hm ⟨true,true,5⟩ ht 1453 (by decide) (reached p m hc 1453 _ h2)

theorem safe (m : Machine) (hm : compatible parent m) : WeightedBound 1460 m := by
  cases ht : m (3,true) with
  | none => exact caseHalt m hm ht
  | some v =>
    rcases v with ⟨w,r,q⟩
    have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals cases w <;> cases r
    all_goals first
      | exact case0LA m hm ht
      | exact case0LB m hm ht
      | exact case0LC m hm ht
      | exact case0LD m hm ht
      | exact case0LE m hm ht
      | exact case0LF m hm ht
      | exact case0RA m hm ht
      | exact case0RB m hm ht
      | exact case0RC m hm ht
      | exact case0RD m hm ht
      | exact case0RE m hm ht
      | exact case0RF m hm ht
      | exact case1LA m hm ht
      | exact case1LB m hm ht
      | exact case1LC m hm ht
      | exact case1LD m hm ht
      | exact case1LE m hm ht
      | exact case1LF m hm ht
      | exact case1RA m hm ht
      | exact case1RB m hm ht
      | exact case1RC m hm ht
      | exact case1RD m hm ht
      | exact case1RE m hm ht
      | exact case1RF m hm ht

theorem cover : Cover (WeightedBound 1460) parent := Cover.leaf parent safe

#print axioms safe
#print axioms cover
end BB6.Agent32Raw30ZeroRELF91Cover
