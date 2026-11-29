import Group247SourceChampion
import CryptidsHaltIff
import FirstHolePath

set_option maxRecDepth 12000
set_option maxHeartbeats 0
namespace BB6.Agent16.Group247Coverage
open BB6Coverage BB6.ConjectureBridge BB6.Agent13BlankDelay
open BB6.Agent47WeightedHalt BB6.Agent8TNFPath
open BB6ChampionArithmetic BB6.Agent16.Group247Envelope
open BB6.Agent16.Group247SourceChampion

abbrev sourceMachine : ConjectureMachines.Machine 6 2 :=
  BusyBeaver.M_1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_HHH0LA.machine

def literalMachine : Machine := fun slot =>
  match slot.1.val, slot.2 with
  | 0, false => some ⟨true, true, 1⟩
  | 0, true => some ⟨false, true, 1⟩
  | 1, false => some ⟨false, false, 2⟩
  | 1, true => some ⟨true, true, 0⟩
  | 2, false => some ⟨true, true, 3⟩
  | 2, true => some ⟨true, false, 2⟩
  | 3, false => some ⟨true, false, 0⟩
  | 3, true => some ⟨true, false, 4⟩
  | 4, false => some ⟨true, false, 5⟩
  | 4, true => some ⟨false, false, 3⟩
  | 5, false => none
  | 5, true => some ⟨false, false, 0⟩
  | _, _ => none

theorem source_eq_literal : toAgent8 sourceMachine = literalMachine := by
  funext slot
  rcases slot with ⟨q,b⟩
  fin_cases q <;> cases b <;> rfl

/-- Same indexed primitive-run transfer used by the F289 source bridge;
    independent of the F289 acceleration and huge numeral evaluations. -/
theorem sourceRun_eq_iterate (m : ConjectureMachines.Machine 6 2) (n : Nat) :
    sourceRun m n =
      (fun y : Option (ConjectureMachines.Cfg 6 2) =>
        y.bind (ConjectureMachines.step m))^[n] (some ConjectureMachines.init) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sourceRun, Function.iterate_succ_apply', ← ih]

theorem counted_to_local_score (m : ConjectureMachines.Machine 6 2) (n : Nat)
    (h : BusyBeaver.CanHaltAt m.toBB (BusyBeaver.init []) n) :
    HaltsAfter (toAgent8 m) n := by
  obtain ⟨c,hc,hstop⟩ := h
  change BusyBeaver.multiStep m.toBB (BusyBeaver.init []) n = some c at hc
  have h₁ : (BusyBeaver.multiStep m.toBB (BusyBeaver.init []) n).isSome = true := by
    rw [hc]; rfl
  have h₂ : BusyBeaver.multiStep m.toBB (BusyBeaver.init []) (n+1) = none := by
    rw [BusyBeaver.multiStep_succ', hc]
    exact Option.isNone_iff_eq_none.mp hstop
  rw [ConjectureMachines.init_toBB, ConjectureMachines.multiStep_toBB,
    Option.isSome_map] at h₁
  rw [ConjectureMachines.init_toBB, ConjectureMachines.multiStep_toBB,
    Option.map_eq_none_iff] at h₂
  apply (source_halts_after_iff_agent8_halts_after m n).mp
  rw [sourceRun_eq_iterate, sourceRun_eq_iterate]
  exact ⟨h₁,h₂⟩

theorem literal_score_below_tower :
    ∃ n : Nat, n+7 < BB6.Agent16.Group247Envelope.tower 54 ∧ HaltsAfter literalMachine n := by
  obtain ⟨n,hn,c,hreach,hstop⟩ :=
    BusyBeaver.M_1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_HHH0LA.group247_score_bound
  refine ⟨n,hn,?_⟩
  rw [← source_eq_literal]
  exact counted_to_local_score sourceMachine n ⟨c,hreach,hstop⟩

theorem only_halt (s : Slot) : literalMachine s = none ↔ s = (5,false) := by
  rcases s with ⟨q,b⟩
  have h : ∀ q : Fin 6, ∀ b : Bool, literalMachine (q,b) = none ↔ (q,b) = (5,false) := by decide
  exact h q b

def path : List (Nat × Slot) :=
  [(1,(1,false)),(2,(2,true)),(3,(2,false)),(4,(3,true)),(5,(4,true)),
   (6,(3,false)),(8,(1,true)),(26,(0,true)),(38,(4,false)),(39,(5,true))]

theorem path_checked :
    pathCheck literalMachine BB6.CoverageAdapter.firstOneCylinder 2 path = true := by decide

theorem path_reachable : FirstHolePath (forgetHaltRows literalMachine) 6 :=
  checked_from_root _ _ path_checked

theorem possible_delays :
    possibleDelays (refine (forgetHaltRows literalMachine) (5,false) none) 0 = [0] := by decide

theorem weighted_at_tower :
    ∀ m, compatible (forgetHaltRows literalMachine) m → WeightedBound (BB6.Agent16.Group247Envelope.tower 54) m := by
  obtain ⟨n,hn,hh⟩ := literal_score_below_tower
  have hd : HaltsAfter (weightedTNFDefaultCompletion (forgetHaltRows literalMachine)) n := by
    rw [forgetHaltRows_defaultCompletion]
    exact hh
  obtain ⟨c,hr,hu⟩ := (weightedTNF_halt_iff_firstHole (forgetHaltRows literalMachine)
    (forgetHaltRows_noAssignedHalt literalMachine) n).mp hd
  have hslot : readSlot c = (5,false) := by
    apply (only_halt (readSlot c)).mp
    cases hs : literalMachine (readSlot c) with
    | none => rfl
    | some mv => simp [forgetHaltRows,hs] at hu
  have hrest : ∀ s, s ≠ readSlot c → ∃ mv, (forgetHaltRows literalMachine) s = some (some mv) := by
    intro s hne
    cases hs : literalMachine s with
    | none => exact False.elim (hne (((only_halt s).mp hs).trans hslot.symm))
    | some mv => exact ⟨mv,by simp [forgetHaltRows,hs]⟩
  apply last_hole_sound (BB6.Agent16.Group247Envelope.tower 54) _ n c (forgetHaltRows_root literalMachine rfl) hr hu hrest
  intro d hdel
  rw [hslot,possible_delays] at hdel
  have he : d=0 := by simpa using hdel
  subst d
  exact Nat.le_trans (by omega : 0+n+1 ≤ n+7) (Nat.le_of_lt hn)

theorem weighted_at_champion :
    ∀ m, compatible (forgetHaltRows literalMachine) m → WeightedBound (proposedTM63Moves+7) m := by
  intro m hm n d hn hd
  exact Nat.le_trans (weighted_at_tower m hm n d hn hd) champion_ge_tower54

def group247_certificate : WeightedTNFCertificate (proposedTM63Moves+7) (forgetHaltRows literalMachine) 6 :=
  .weightedLeaf (forgetHaltRows_root literalMachine rfl) (forgetHaltRows_tnfSupport literalMachine)
    (forgetHaltRows_noAssignedHalt literalMachine) weighted_at_champion

theorem group247_cover : Cover (WeightedBound (proposedTM63Moves+7)) (forgetHaltRows literalMachine) :=
  group247_certificate.toCover

#print axioms source_eq_literal
#print axioms literal_score_below_tower
#print axioms path_reachable
#print axioms weighted_at_tower
#print axioms group247_cover
end BB6.Agent16.Group247Coverage
