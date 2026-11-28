import F412TwoHoleGeneric
import NGramCertificate

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent26F412Tree
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft
open BB6.Agent26F412TwoHole

/-- A bounded-depth certificate; finite data are independently replayed.
    The external leaves are explicit semantic premises, matched by all 12 rows. -/
inductive Tree where
  | bad
  | localWindow (c : BB6.Agent1NGram.Cert)
  | last (n : Nat) (s : Slot)
  | split (n : Nat) (s : Slot) (children : List Tree)
  | external (i : Nat)

def allSlots : List Slot :=
  (List.finRange 6).flatMap fun q => [(q,false),(q,true)]

theorem slot_mem (s : Slot) : s ∈ allSlots := by
  rcases s with ⟨q,b⟩
  apply List.mem_flatMap.mpr
  refine ⟨q,List.mem_finRange q,?_⟩
  cases b <;> simp

def rowOrdinary (x : Option Transition) : Bool :=
  match x with
  | some (some _) => true
  | _ => false

theorem rowOrdinary_sound {x : Option Transition}
    (h : rowOrdinary x = true) : ∃ mv, x = some (some mv) := by
  cases x with
  | none => simp [rowOrdinary] at h
  | some t =>
    cases t with
    | none => simp [rowOrdinary] at h
    | some mv => exact ⟨mv,rfl⟩

def restOK (p : PartialMachine) (s : Slot) : Bool :=
  allSlots.all fun t => if t = s then true else rowOrdinary (p t)

theorem restOK_sound {p : PartialMachine} {s : Slot}
    (h : restOK p s = true) : ∀ t, t ≠ s → ∃ mv, p t = some (some mv) := by
  intro t ht
  have hh := List.all_eq_true.mp h t (slot_mem t)
  exact rowOrdinary_sound (by simpa [ht] using hh)

def tableEq (p q : PartialMachine) : Bool :=
  allSlots.all fun s => decide (p s = q s)

theorem tableEq_sound {p q : PartialMachine} (h : tableEq p q = true) : p = q := by
  funext s
  exact of_decide_eq_true (List.all_eq_true.mp h s (slot_mem s))

theorem bounded_last_hole_at
    (B : Nat)
    (p : PartialMachine) (s : Slot) (n : Nat) (hB : n+6 ≤ B)
    (hroot : p initialSlot = some (some ⟨true,true,1⟩))
    (hunknown : p s = none)
    (hrest : ∀ slot, slot ≠ s → ∃ mv, p slot = some (some mv))
    (hknown : (knownRun p n).isSome = true)
    (hslot : readSlot ((knownRun p n).getD blank) = s) :
    ∀ m, compatible p m → WeightedBound B m := by
  let c : Config := (knownRun p n).getD blank
  have hr : knownRun p n = some c := by
    cases h : knownRun p n with
    | none => simp [h] at hknown
    | some cfg => simp [c,h]
  have hu : p (readSlot c) = none := by
    rw [hslot]
    exact hunknown
  apply last_hole_sound B p n c hroot hr hu
  · intro slot hs
    have hcslot : readSlot c = s := hslot
    rw [hcslot] at hs
    exact hrest slot hs
  · intro d hd
    have hd6 : d < 6 := by
      unfold possibleDelays at hd
      exact List.mem_range.mp (List.mem_filter.mp hd).1
    omega

theorem split_at_hole_at
    (B : Nat)
    (p : PartialMachine) (slot : Slot) (n : Nat) (hB : n+6 ≤ B)
    (hroot : p initialSlot = some (some ⟨true,true,1⟩))
    (hunknown : p slot = none)
    (hknown : (knownRun p n).isSome = true)
    (hslot : readSlot ((knownRun p n).getD blank) = slot)
    (hchildren : ∀ mv : Move, ∀ m : Machine,
      compatible (refine p slot (some mv)) m → WeightedBound B m) :
    ∀ m, compatible p m → WeightedBound B m := by
  intro m hm
  let c : Config := (knownRun p n).getD blank
  have hr : knownRun p n = some c := by
    cases h : knownRun p n with
    | none => simp [h] at hknown
    | some cfg => simp [c,h]
  have hu : p (readSlot c) = none := by
    rw [hslot]
    exact hunknown
  have href := compatible_refine p m slot hm
  cases ht : m slot with
  | none =>
    apply first_hole_weighted_halt B p n c hroot hr hu
    · intro d hd
      have hd6 : d < 6 := by
        unfold possibleDelays at hd
        exact List.mem_range.mp (List.mem_filter.mp hd).1
      omega
    · rw [hslot]
      simpa [ht] using href
  | some mv =>
    exact hchildren mv m (by simpa [ht] using href)

def rootOK (p : PartialMachine) : Bool :=
  decide (p initialSlot = some (some ⟨true,true,1⟩))

def reachOK (p : PartialMachine) (n : Nat) (s : Slot) : Bool :=
  decide (n ≤ 10000) && rootOK p && decide (p s = none) &&
  (knownRun p n).isSome && decide (readSlot ((knownRun p n).getD blank) = s)

def moveIndex (mv : Move) : Nat :=
  12*mv.write.toNat + 6*mv.right.toNat + mv.next.val

def check (external : List PartialMachine) (p : PartialMachine) (t : Tree) :
    Nat → Bool
  | 0 => false
  | fuel+1 =>
    match t with
    | .bad => false
    | .localWindow c => BB6.Agent1NGram.check p c
    | .last n s => reachOK p n s && restOK p s
    | .split n s children => reachOK p n s &&
        fAllMoves.all (fun mv =>
          check external (refine p s (some mv)) (children.getD (moveIndex mv) .bad) fuel)
    | .external i =>
        match external[i]? with
        | none => false
        | some q => tableEq p q

/-- All successful checks are sound for every compatible machine.
    No external leaf can be accepted without an explicit theorem for
    that exact partial transition table. -/
theorem sound (B : Nat) (hB : 10008 ≤ B)
    (external : List PartialMachine)
    (hext : ∀ p ∈ external, ∀ m, compatible p m → WeightedBound B m)
    (p : PartialMachine) (t : Tree) (fuel : Nat)
    (h : check external p t fuel = true) :
    ∀ m, compatible p m → WeightedBound B m := by
  induction fuel generalizing p t with
  | zero => simp [check] at h
  | succ f ih =>
    cases t with
    | bad => simp [check] at h
    | localWindow c =>
      intro m hm
      exact weighted_never B m (BB6.Agent1NGram.never p c h m hm)
    | last n s =>
      simp only [check,Bool.and_eq_true] at h
      have hr := h.1
      simp only [reachOK,rootOK,Bool.and_eq_true,decide_eq_true_eq] at hr
      have hn : n ≤ 10000 := hr.1.1.1.1
      exact bounded_last_hole_at B p s n (by omega)
        hr.1.1.1.2 hr.1.1.2 (restOK_sound h.2) hr.1.2 hr.2
    | split n s children =>
      simp only [check,Bool.and_eq_true] at h
      have hr := h.1
      simp only [reachOK,rootOK,Bool.and_eq_true,decide_eq_true_eq] at hr
      have hn : n ≤ 10000 := hr.1.1.1.1
      apply split_at_hole_at B p s n (by omega) hr.1.1.1.2
        hr.1.1.2 hr.1.2 hr.2
      intro mv
      exact ih _ _ (List.all_eq_true.mp h.2 mv (fAllMoves_complete mv))
    | external i =>
      simp only [check] at h
      cases he : external[i]? with
      | none => simp [he] at h
      | some q =>
        have hpq : p = q := tableEq_sound (by simpa [he] using h)
        subst p
        exact hext q (List.mem_of_getElem? he)

#print axioms sound
end BB6.Agent26F412Tree
