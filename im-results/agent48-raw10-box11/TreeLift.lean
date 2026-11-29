import PackedFinite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent48TreeLift
open BB6Coverage BB6.Agent49BoxBridge BB6.Agent48Box12 BB6.Agent48PackedFinite
open BB6.Agent49Box (Box Fits)
open BB6.Agent49Box6 (code index fromCodes)

-- At every unfinished frontier, branch the designated late coordinate and
-- apply the external checker.  In particular, missing children and exhausted
-- fuel must not bypass source-accepted branch certificates.
def lateResiduals (ext : PartialMachine → Bool) (domain : Box Slot Transition)
    (late : Slot) (cs : Array Nat) : List (Array Nat) :=
  if cs[index late]! = 25 then
    (domain late).filterMap fun t =>
      let ds := setCode cs late t
      if ext (fromCodes ds) then none else some ds
  else if ext (fromCodes cs) then [] else [cs]

def residuals (B : Nat) (ext : PartialMachine → Bool) (domain : Box Slot Transition) (late : Slot) :
    Nat → Array Nat → Tree → List (Array Nat)
  | 0, cs, _ => lateResiduals ext domain late cs
  | _+1, cs, .leaf w =>
      if pleaf B ext (fromCodes cs) w then []
      else (domain late).filterMap fun t =>
        let ds := setCode cs late t
        if pleaf B ext (fromCodes ds) w then none else some ds
  | fuel+1, cs, .split s kids =>
      (domain s).flatMap fun t =>
        let ds := setCode cs s t
        match kids[code t]? with
        | none => lateResiduals ext domain late ds
        | some child => residuals B ext domain late fuel ds child

theorem lateResiduals_sound (B : Nat) (ext : PartialMachine → Bool)
    (hExt : ∀ p, ext p = true → ∀ m, compatible p m → DecidedBelow B m)
    (domain : Box Slot Transition) (late : Slot) (cs : Array Nat) (hs : cs.size = 12)
    (m : Machine) (hm : Fits domain m) (hp : compatible (fromCodes cs) m)
    (h : ∀ ds ∈ lateResiduals ext domain late cs,
      compatible (fromCodes ds) m → DecidedBelow B m) :
    DecidedBelow B m := by
  by_cases hl : cs[index late]! = 25
  · let ds := setCode cs late (m late)
    have hd : compatible (fromCodes ds) m := by
      rw [fromCodes_set cs hs]
      exact compatible_refine _ _ _ hp
    by_cases he : ext (fromCodes ds) = true
    · exact hExt _ he m hd
    · have heFalse : ext (fromCodes ds) = false := by
        cases hv : ext (fromCodes ds) with
        | false => rfl
        | true => exact (he hv).elim
      apply h ds ?_ hd
      unfold lateResiduals
      simp only [hl, if_pos]
      apply List.mem_filterMap.mpr
      exact ⟨m late, hm late, by simp [heFalse, ds]⟩
  · by_cases he : ext (fromCodes cs) = true
    · exact hExt _ he m hp
    · have heFalse : ext (fromCodes cs) = false := by
        cases hv : ext (fromCodes cs) with
        | false => rfl
        | true => exact (he hv).elim
      apply h cs ?_ hp
      simp [lateResiduals, hl, heFalse]

theorem residuals_sound (B : Nat) (ext : PartialMachine → Bool)
    (hExt : ∀ p, ext p = true → ∀ m, compatible p m → DecidedBelow B m)
    (domain : Box Slot Transition) (late : Slot) (fuel : Nat)
    (cs : Array Nat) (tree : Tree) (hs : cs.size = 12)
    (m : Machine) (hm : Fits domain m) (hp : compatible (fromCodes cs) m)
    (h : ∀ ds ∈ residuals B ext domain late fuel cs tree, compatible (fromCodes ds) m → DecidedBelow B m) :
    DecidedBelow B m := by
  induction fuel generalizing cs tree with
  | zero =>
    exact lateResiduals_sound B ext hExt domain late cs hs m hm hp h
  | succ fuel ih =>
    cases tree with
    | leaf w =>
      by_cases hc : pleaf B ext (fromCodes cs) w = true
      · exact pleaf_sound B ext hExt _ w hc m hp
      · let ds := setCode cs late (m late)
        have hd : compatible (fromCodes ds) m := by
          rw [fromCodes_set cs hs]
          exact compatible_refine _ _ _ hp
        by_cases he : pleaf B ext (fromCodes ds) w = true
        · exact pleaf_sound B ext hExt _ w he m hd
        · apply h ds _ hd
          simp only [residuals, hc]
          apply List.mem_filterMap.mpr
          exact ⟨m late, hm late, by simp [he, ds]⟩
    | split s kids =>
      let ds := setCode cs s (m s)
      have hd : compatible (fromCodes ds) m := by
        rw [fromCodes_set cs hs]
        exact compatible_refine _ _ _ hp
      cases hk : kids[code (m s)]? with
      | none =>
        apply lateResiduals_sound B ext hExt domain late ds
          (by simpa [ds, setCode] using hs) m hm hd
        intro ps hps hpm
        apply h ps ?_ hpm
        apply List.mem_flatMap.mpr
        exact ⟨m s, hm s, by simpa [residuals, hk, ds] using hps⟩
      | some child =>
        apply ih ds child (by simpa [ds,setCode] using hs) hd
        intro ps hps hpm
        apply h ps _ hpm
        apply List.mem_flatMap.mpr
        exact ⟨m s, hm s, by simpa [hk, ds] using hps⟩

#print axioms lateResiduals_sound
#print axioms residuals_sound
end BB6.Agent48TreeLift
