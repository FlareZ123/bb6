import E4B2Index8Root

namespace BB6.Agent48LastHole
open BB6Coverage
open BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- A symbolic zipper prefix transports to the original source semantics,
    retaining its final consultation without computing the absolute head. -/
theorem prefixRead (p : PartialMachine) (n : Nat) (z0 : Z0) (s : Slot)
    (h : run0 p n ⟨0,[],[]⟩=some z0)
    (hs : (z0.q,z0.l.headD false)=s)
    (m : Machine) (hm : compatible p m) :
    ∃ c : Config, run m n blank=some c ∧ readSlot c=s := by
  have hz := run_project p n start
  change (zrun p n start).map project = run0 p n ⟨0,[],[]⟩ at hz
  rw [h] at hz
  cases hrun : zrun p n start with
  | none => simp [hrun] at hz
  | some z =>
    have hp : project z=z0 := by simpa [hrun] using hz
    refine ⟨embed z,?_,?_⟩
    · have hraw := zrun_sound p m hm n start z hrun
      rw [start_embed] at hraw
      exact hraw
    · rw [read_embed]
      change ((project z).q,(project z).l.headD false)=s
      rwa [hp]

theorem totalNever (m : Machine) (htotal : ∀ s, m s≠none) : NeverHalts m := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hc : run m n blank with
    | none =>
      change (run m n blank).isSome=true at ih
      rw [hc] at ih
      contradiction
    | some c =>
      have ht := htotal (readSlot c)
      cases he : m (readSlot c) with
      | none => exact False.elim (ht he)
      | some t =>
        change ((run m n blank).bind (rawStep m)).isSome=true
        rw [hc]
        simp only [Option.bind_some,rawStep,he,Option.map_some,Option.isSome_some]

/-- At the last undefined slot, the halt replacement halts on the next
    attempt; every nonhalt replacement is syntactically total. -/
theorem decided (p : PartialMachine) (s : Slot) (n B : Nat)
    (hn : n+1≤B)
    (honly : ∀ t, t≠s → ∃ mv, p t=some (some mv))
    (hentry : ∀ m, compatible p m → ∃ c : Config, run m n blank=some c ∧ readSlot c=s)
    (m : Machine) (hm : compatible p m) : DecidedBelow B m := by
  by_cases hh : m s=none
  · right
    refine ⟨n,hn,?_⟩
    obtain ⟨c,hc,hr⟩ := hentry m hm
    constructor
    · change (run m n blank).isSome=true
      rw [hc]
      rfl
    · rw [run_append,hc]
      change rawStep m c=none
      rw [rawStep,hr,hh]
      rfl
  · left
    apply totalNever m
    intro t
    by_cases he : t=s
    · simpa [he] using hh
    · obtain ⟨mv,hv⟩ := honly t he
      rw [hm t _ hv]
      simp

#print axioms prefixRead
#print axioms decided
end BB6.Agent48LastHole

namespace BB6.Agent48E4B2Index8
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box6

theorem onlyMissing (s : Slot) (hs : s≠(4,true)) :
    ∃ mv, table s=some (some mv) := by
  rcases s with ⟨q,b⟩
  have h : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by
    have hq := q.isLt
    omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;>
    first | exact ⟨_,rfl⟩ | exact False.elim (hs rfl)

theorem decidedBelow (B : Nat) (hB : firstHole+1≤B) (m : Machine)
    (hm : compatible table m) : DecidedBelow B m :=
  BB6.Agent48LastHole.decided table (4,true) firstHole B hB onlyMissing rootRead m hm

theorem weighted (B : Nat) (hB : firstHole+6≤B) (m : Machine)
    (hm : compatible (fromCodes #[8,22,11,2,17,13,11,8,4,25,14,2]) m) : WeightedBound B m := by
  rw [←table_eq] at hm
  exact ordinary_weighted B (firstHole+1) (by omega) m (decidedBelow (firstHole+1) (by omega) m hm)

#print axioms decidedBelow
#print axioms weighted
end BB6.Agent48E4B2Index8
