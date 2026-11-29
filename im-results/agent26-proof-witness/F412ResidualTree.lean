import F412TreePointwise
import ZipAuditCore

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent26F412ResidualTree
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft
open BB6.Agent26F412Tree BB6Coverage.Agent10ZipAudit

/-!
A refinement checker for explicitly retained F412 residual cylinders.
A translation cycle uses the already proved half-line checker. Final holes,
branching and local windows reuse the existing weighted source lemmas.
Every external index is checked against all twelve slots. The checker cannot
discharge an unresolved external table without its caller's explicit proof.
-/
inductive ResidualTree where
  | bad
  | cycle (entry period : Nat) (right : Bool) (boundary : Int)
  | localWindow (c : BB6.Agent1NGram.Cert)
  | last (n : Nat) (s : Slot)
  | split (n : Nat) (s : Slot) (children : List ResidualTree)
  | external (i : Nat)

def verify (external : List PartialMachine) (p : PartialMachine)
    (t : ResidualTree) : Nat → Bool
  | 0 => false
  | fuel+1 =>
    match t with
    | .bad => false
    | .cycle e k right b => decide (0 < k) && zipCycle p e k right b
    | .localWindow c => BB6.Agent1NGram.check p c
    | .last n s => reachOK p n s && restOK p s
    | .split n s children => reachOK p n s &&
        fAllMoves.all (fun mv =>
          verify external (refine p s (some mv))
            (children.getD (moveIndex mv) .bad) fuel)
    | .external i =>
        match external[i]? with
        | none => false
        | some q => tableEq p q

theorem soundAt (B : Nat) (hB : 10008 ≤ B)
    (external : List PartialMachine) (m : Machine)
    (hext : ∀ p ∈ external, compatible p m → WeightedBound B m)
    (p : PartialMachine) (t : ResidualTree) (fuel : Nat)
    (h : verify external p t fuel = true) (hm : compatible p m) :
    WeightedBound B m := by
  induction fuel generalizing p t with
  | zero => simp [verify] at h
  | succ f ih =>
    cases t with
    | bad => simp [verify] at h
    | cycle e k right b =>
      simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
      exact weighted_never B m (zipCycle_sound p e k right b h.1 h.2 m hm)
    | localWindow c =>
      exact weighted_never B m (BB6.Agent1NGram.never p c h m hm)
    | last n s =>
      simp only [verify,Bool.and_eq_true] at h
      have hr := h.1
      simp only [reachOK,rootOK,Bool.and_eq_true,decide_eq_true_eq] at hr
      have hn : n ≤ 10000 := hr.1.1.1.1
      exact bounded_last_hole_at B p s n (by omega)
        hr.1.1.1.2 hr.1.1.2 (restOK_sound h.2) hr.1.2 hr.2 m hm
    | split n s children =>
      simp only [verify,Bool.and_eq_true] at h
      have hr := h.1
      simp only [reachOK,rootOK,Bool.and_eq_true,decide_eq_true_eq] at hr
      have hn : n ≤ 10000 := hr.1.1.1.1
      apply split_at_hole_fixed B p s n (by omega) hr.1.1.1.2
        hr.1.1.2 hr.1.2 hr.2 m hm
      intro mv hc
      exact ih _ _ (List.all_eq_true.mp h.2 mv (fAllMoves_complete mv)) hc
    | external i =>
      simp only [verify] at h
      cases he : external[i]? with
      | none => simp [he] at h
      | some q =>
        have hpq : p = q := tableEq_sound (by simpa [he] using h)
        subst p
        exact hext q (List.mem_of_getElem? he) hm

theorem disposition (B : Nat) (hB : 10008 ≤ B)
    (external : List PartialMachine) (m : Machine)
    (p : PartialMachine) (t : ResidualTree) (fuel : Nat)
    (h : verify external p t fuel = true) (hm : compatible p m) :
    WeightedBound B m ∨ ∃ q ∈ external, compatible q m := by
  by_cases ho : ∃ q ∈ external, compatible q m
  · exact Or.inr ho
  · left
    apply soundAt B hB external m _ p t fuel h hm
    intro q hq hc
    exact False.elim (ho ⟨q,hq,hc⟩)

#print axioms soundAt
#print axioms disposition
end BB6.Agent26F412ResidualTree
