import LiftE4
import Box11E4Cut
import E4B1Cover
import E4B3Cover
import E4B10Cover
import E4B13Cover
import E4B14Cover
import E4B15Cover
import E4B16Cover
import E4B17Cover

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent48Box11E4Lift
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent48TreeLift BB6.Agent48Box11Lift
open BB6.Agent49Box (Box Fits)
open BB6.Agent49Box6 (index decode code fromCodes partialEq_sound)

-- A partial table is eligible for the E4 external certificate only when
-- every fixed entry is allowed by Box11 and both restricted coordinates
-- (B1 and E0) are fixed to one of the certified values.
def baseBoxCheck (p : PartialMachine) : Bool :=
  slots.all fun s =>
    match p s with
    | none => decide (index s ≠ 3 ∧ index s ≠ 8 ∧ BB6.Agent48Box11.initial s = none)
    | some t => decide (t ∈ BB6.Agent48Box11.baseBox s)

def e4BranchCheck (p : PartialMachine) : Bool :=
  decide (
    p (4,false) = some (decode 4) ∧
    (p (1,true) = some (decode 0) ∨
     p (1,true) = some (decode 1) ∨
     p (1,true) = some (decode 3) ∨
     p (1,true) = some (decode 10) ∨
     p (1,true) = some (decode 13) ∨
     p (1,true) = some (decode 14) ∨
     p (1,true) = some (decode 15) ∨
     p (1,true) = some (decode 16) ∨
     p (1,true) = some (decode 17)) ∧
    baseBoxCheck p = true)

def externalCheckE4 (p : PartialMachine) : Bool :=
  externalCheck p || e4BranchCheck p

theorem sourceMatch_complete (b : Box Slot Transition)
    (h : BB6.Agent48Box11.sourceMatch b = true) (m : Machine)
    (hm : Fits BB6.Agent48Box11.baseBox m) : Fits b m := by
  intro s
  have hs := List.all_eq_true.mp h s (slots_complete s)
  have ht := List.all_eq_true.mp hs (m s) (transitions_complete (m s))
  exact (of_decide_eq_true ht).mpr (hm s)

theorem first_failure_from_none (m : Machine) (t : Nat)
    (h : BB6Coverage.run m t BB6Coverage.blank = none) :
    ∃ n, BB6Coverage.HaltsAfter m n := by
  induction t with
  | zero => simp [BB6Coverage.run] at h
  | succ t ih =>
    cases hprev : BB6Coverage.run m t BB6Coverage.blank with
    | none => exact ih hprev
    | some d =>
      have hblank : BB6Coverage.blank = BB6Coverage.emptyAt 0 := rfl
      have hsome : (BB6Coverage.run m t (BB6Coverage.emptyAt 0)).isSome = true := by
        simpa [hblank] using congrArg Option.isSome hprev
      have hhalt : BB6Coverage.run m (t+1) (BB6Coverage.emptyAt 0) = none := by
        simpa [hblank] using h
      exact ⟨t, ⟨hsome, hhalt⟩⟩

theorem exists_haltsAfter_of_not_never (m : Machine)
    (h : ¬ BB6Coverage.NeverHalts m) :
    ∃ n, BB6Coverage.HaltsAfter m n := by
  classical
  unfold BB6Coverage.NeverHalts at h
  obtain ⟨t, ht⟩ := Classical.not_forall.mp h
  apply first_failure_from_none m t
  cases hr : BB6Coverage.run m t BB6Coverage.blank <;> simp_all

theorem weighted_to_decided (B : Nat) (m : Machine)
    (hfirst : m (0,false) = some ⟨true,true,1⟩)
    (h : WeightedBound B m) : BB6Coverage.DecidedBelow B m := by
  by_cases hn : BB6Coverage.NeverHalts m
  · exact Or.inl hn
  · obtain ⟨n, hh⟩ := exists_haltsAfter_of_not_never m hn
    have hzero : zeroNext m 0 = none := by
      simp [zeroNext, hfirst]
    have hd : 0 ∈ delays (zeroNext m) 0 :=
      (mem_delays_iff hzero).mpr ⟨0, TerminalPath.stop 0 hzero⟩
    exact Or.inr ⟨n, by simpa using h n 0 hh hd, hh⟩

theorem externalCheckE4_sound (p : PartialMachine)
    (hp : externalCheckE4 p = true) (m : Machine)
    (hpm : compatible p m) : DecidedBelow 4261 m := by
  by_cases hold : externalCheck p = true
  · exact externalCheck_sound 4261 p hold m hpm
  · have hnew : e4BranchCheck p = true := by
      simp [externalCheckE4, hold] at hp
      exact hp
    have hspec := of_decide_eq_true hnew
    rcases hspec with ⟨heP, hbP, hbaseP⟩
    have hbaseAll := List.all_eq_true.mp hbaseP
    have hmBase : Fits BB6.Agent48Box11.baseBox m := by
      intro s
      have hs := hbaseAll s (slots_complete s)
      cases hpS : p s with
      | none =>
        have hc := of_decide_eq_true (by simpa [baseBoxCheck, hpS] using hs)
        rcases hc with ⟨h3, h8, hi⟩
        simp [BB6.Agent48Box11.baseBox, hi, h3, h8]
        exact transitions_complete (m s)
      | some t =>
        have hmem : t ∈ BB6.Agent48Box11.baseBox s :=
          of_decide_eq_true (by simpa [baseBoxCheck, hpS] using hs)
        have hmEq := hpm s t hpS
        simpa [hmEq] using hmem
    have hmRaw : Fits raw10Remainder[11]! m :=
      sourceMatch_complete _ BB6.Agent48Box11.sourceIndex11 m hmBase
    have he : m (4,false) = decode 4 := hpm (4,false) (decode 4) heP
    have hi := BB6.Agent48Box11.initial_compatible m hmBase
    have hfirst : m (0,false) = some ⟨true,true,1⟩ := by
      have h := hi (0,false) (decode 8) (by decide +kernel)
      have hdecode : decode 8 = (some ⟨true,true,(1 : Fin 6)⟩ : Transition) := by
        decide +kernel
      exact h.trans hdecode
    rcases hbP with h0 | h1 | h3 | h10 | h13 | h14 | h15 | h16 | h17
    · have hq : m (1,true) = decode 0 := hpm (1,true) (decode 0) h0
      have hw : WeightedBound 4261 m := by
        intro k d hk hd
        have h := BB6.Agent48Box11E4Cut.source_b1halt m hmRaw he hq k d hk hd
        omega
      exact weighted_to_decided 4261 m hfirst hw
    · have hq : m (1,true) = decode 1 := hpm (1,true) (decode 1) h1
      have hw : WeightedBound 4261 m := by
        intro k d hk hd
        have h := BB6.Agent48E4B1.source_weighted m hmRaw he hq k d hk hd
        omega
      exact weighted_to_decided 4261 m hfirst hw
    · have hq : m (1,true) = decode 3 := hpm (1,true) (decode 3) h3
      have hw : WeightedBound 4261 m := by
        intro k d hk hd
        have h := BB6.Agent48E4B3.source_weighted m hmRaw he hq k d hk hd
        omega
      exact weighted_to_decided 4261 m hfirst hw
    · have hq : m (1,true) = decode 10 := hpm (1,true) (decode 10) h10
      have hw : WeightedBound 4261 m := by
        intro k d hk hd
        have h := BB6.Agent48E4B10.source_weighted m hmRaw he hq k d hk hd
        omega
      exact weighted_to_decided 4261 m hfirst hw
    · have hq : m (1,true) = decode 13 := hpm (1,true) (decode 13) h13
      have hw : WeightedBound 4261 m := by
        intro k d hk hd
        have h := BB6.Agent48E4B13.source_weighted m hmRaw he hq k d hk hd
        omega
      exact weighted_to_decided 4261 m hfirst hw
    · have hq : m (1,true) = decode 14 := hpm (1,true) (decode 14) h14
      have hw : WeightedBound 4261 m := by
        intro k d hk hd
        have h := BB6.Agent48E4B14.source_weighted m hmRaw he hq k d hk hd
        omega
      exact weighted_to_decided 4261 m hfirst hw
    · have hq : m (1,true) = decode 15 := hpm (1,true) (decode 15) h15
      have hw : WeightedBound 4261 m := by
        intro k d hk hd
        have h := BB6.Agent48E4B15.source_weighted m hmRaw he hq k d hk hd
        omega
      exact weighted_to_decided 4261 m hfirst hw
    · have hq : m (1,true) = decode 16 := hpm (1,true) (decode 16) h16
      have hw : WeightedBound 4261 m :=
        BB6.Agent48E4B16.source_weighted m hmRaw he hq
      exact weighted_to_decided 4261 m hfirst hw
    · have hq : m (1,true) = decode 17 := hpm (1,true) (decode 17) h17
      have hw : WeightedBound 4261 m := by
        intro k d hk hd
        have h := BB6.Agent48E4B17.source_weighted m hmRaw he hq k d hk hd
        omega
      exact weighted_to_decided 4261 m hfirst hw

def branchResidualsE4 (tree : Tree) : List (Array Nat) :=
  -- The older TreeLift traversal may reach a leaf whose witness is not
  -- .external. Apply the source-sound external checker to every surviving
  -- cylinder, independently of its original leaf witness.
  (residuals 4261 externalCheckE4 BB6.Agent48Box11.baseBox (1,true) 8
    (BB6.Agent48Box11Lift.entry 4) tree).filter
      (fun ds => !(externalCheckE4 (fromCodes ds)))

theorem branch_sound_e4 (tree : Tree) (m : Machine)
    (hm : Fits BB6.Agent48Box11.baseBox m)
    (hp : compatible (fromCodes ((BB6.Agent48Box11Lift.entry 4))) m)
    (h : ∀ ds ∈ branchResidualsE4 tree,
      compatible (fromCodes ds) m → DecidedBelow 4261 m) :
    DecidedBelow 4261 m := by
  apply residuals_sound 4261 externalCheckE4 externalCheckE4_sound
    BB6.Agent48Box11.baseBox (1,true) 8
    (BB6.Agent48Box11Lift.entry 4) tree (by rfl) m hm hp
  intro ds hds hcompat
  by_cases he : externalCheckE4 (fromCodes ds) = true
  · exact externalCheckE4_sound _ he m hcompat
  · apply h ds _ hcompat
    apply List.mem_filter.mpr
    exact ⟨hds, by simp [he]⟩

theorem source_branch_sound_e4 (tree : Tree) (m : Machine)
    (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 4)
    (h : ∀ ds ∈ branchResidualsE4 tree,
      compatible (fromCodes ds) m → DecidedBelow 4261 m) :
    WeightedBound 4266 m := by
  have hb := BB6.Agent48Box11.sourceMatch_sound _ BB6.Agent48Box11.sourceIndex11 m hm
  have hp := BB6.Agent48Box11Lift.entry_compatible 4 m hb (by decide) he
  exact ordinary_weighted 4266 4261 (by decide) m (branch_sound_e4 tree m hb hp h)

def residualE4BaseAt4261 : List (Array Nat) :=
  residuals 4261 externalCheck BB6.Agent48Box11.baseBox (1,true) 8
    (BB6.Agent48Box11Lift.entry 4) BB6.Agent48Box11Lift.liftedE4

def residualE4At4261 : List (Array Nat) :=
  branchResidualsE4 BB6.Agent48Box11Lift.liftedE4

#eval (residualE4BaseAt4261.length,
  (residualE4BaseAt4261.map BB6.Agent48Box11Lift.mass).sum)
#eval (residualE4At4261.length,
  (residualE4At4261.map BB6.Agent48Box11Lift.mass).sum)
#eval (residualE4BaseAt4261.length - residualE4At4261.length,
  (residualE4BaseAt4261.map BB6.Agent48Box11Lift.mass).sum -
    (residualE4At4261.map BB6.Agent48Box11Lift.mass).sum)
#eval List.map (fun b =>
  let xs := residualE4BaseAt4261.filter (fun cs => cs[3]! == b)
  (b, xs.length, (xs.map BB6.Agent48Box11Lift.mass).sum)) BB6.Agent48Box11.b1Codes
#eval List.map (fun b =>
  let xs := residualE4At4261.filter (fun cs => cs[3]! == b)
  (b, xs.length, (xs.map BB6.Agent48Box11Lift.mass).sum)) BB6.Agent48Box11.b1Codes

#print axioms externalCheckE4_sound
#print axioms source_branch_sound_e4
end BB6.Agent48Box11E4Lift
