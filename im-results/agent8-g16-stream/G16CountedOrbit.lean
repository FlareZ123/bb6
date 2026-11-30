import G16CountedFamily
import G16Bridge

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace G16CountedOrbit
open BB6Coverage G16TapeKernel G16CountedFamily

/-- A finite return to a stack, or a halt after exactly cost ordinary moves. -/
structure Outcome where
  cost : Nat
  next : Option (List Nat)
  deriving Repr, DecidableEq

def addCost (k : Nat) (o : Outcome) : Outcome := ⟨k+o.cost,o.next⟩
def Realizes (m : Machine) (fam : Bool) (a : Fin 6) (z : Z) (o : Outcome) : Prop :=
  match o.next with
  | some s => zrun m o.cost z = some (Cc a fam s)
  | none => ∃ w, zrun m o.cost z = some w ∧ m (w.q,w.r 0)=none

theorem prependRealizes {m fam a z w o k}
    (h : zrun m k z = some w) (g : Realizes m fam a w o) :
    Realizes m fam a z (addCost k o) := by
  unfold Realizes at *
  simp only [addCost]
  cases hn : o.next with
  | none =>
    rw [hn] at g
    obtain ⟨v,hv,hh⟩ := g
    exact ⟨v,join h hv,hh⟩
  | some s =>
    rw [hn] at g
    exact join h g

/-- The top-stage halt is detected at P=2, not at the artificial fuel limit.
    Realization is proved only with positive P and sufficient fuel. -/
def clockTop (c : Clock) (fam : Bool) : Nat → Nat → List Nat → Outcome
  | 0,_,_ => ⟨0,none⟩
  | fuel+1,p,rr =>
    if p=2 then ⟨c.ls2,none⟩
    else if p%2=0 then
      addCost (lsEvenCost c fam (p/2-2))
        (clockTop c fam fuel (p/2-1) ((p/2+1)::rr))
    else ⟨lsOddCost c fam ((p-1)/2)+passCost c rr,
          some (rr.reverse++[(p+1)/2+3,(p+1)/2])⟩

theorem all2_cons {r rr} (hr : 2≤r) (hs : all2 rr) : all2 (r::rr) := by
  intro e he
  simp only [List.mem_cons] at he
  rcases he with rfl|he
  · exact hr
  · exact hs e he

theorem topRealizes {m fam f a c} (H : RawRules m fam f a c)
    (fuel p : Nat) (rr : List Nat) (hf : p≤fuel) (hp : 1≤p)
    (hr : all2 rr) :
    Realizes m fam a (LSf f fam p (rr++tail0)) (clockTop c fam fuel p rr) := by
  induction fuel generalizing p rr with
  | zero => omega
  | succ fuel ih =>
    rw [clockTop]
    by_cases h2 : p=2
    · subst p
      simp only [ite_true,Realizes]
      exact lsHalt H (rr++tail0)
    · rw [if_neg h2]
      by_cases he : p%2=0
      · rw [if_pos he]
        have hj : p=2*(p/2-2)+4 := by omega
        have hk : p/2-1=(p/2-2)+1 := by omega
        have hl : p/2+1=(p/2-2)+3 := by omega
        have h := lsEven H (p/2-2) (rr++tail0)
        rw [← hj,← hk,← hl] at h
        exact prependRealizes h (ih (p/2-1) ((p/2+1)::rr) (by omega)
          (by omega) (all2_cons (by omega) hr))
      · rw [if_neg he]
        have hj : p=2*((p-1)/2)+1 := by omega
        have hk : (p+1)/2+3=(p-1)/2+4 := by omega
        have hl : (p+1)/2=(p-1)/2+1 := by omega
        have h := lsOdd H ((p-1)/2) rr hr
        rw [← hj,← hk,← hl] at h
        exact h

/-- Valid nonempty stack suffix: internal entries ≥3, final entry ≥1. -/
def Valid : List Nat → Prop
  | [] => False
  | [a] => 1≤a
  | a::b::t => 3≤a ∧ Valid (b::t)

def clockCarry (c : Clock) (fam : Bool) : Nat → List Nat → List Nat → Outcome
  | _,[],_ => ⟨0,none⟩
  | r,x::t,rr =>
    if r%2=0 then
      match t with
      | [] => addCost (topStageCost c fam x (r/2-1))
          (clockTop c fam (x+r/2) (x+r/2) ((r/2+2)::rr))
      | q::ll => addCost (evenStageCost c fam x (r/2-1))
          (clockCarry c fam (x+r/2-2) (q::ll) ((r/2+2)::rr))
    else ⟨oddStageCost c fam ((r-3)/2) rr,
           some (rr.reverse++((r+9)/2)::(x+(r+3)/2)::t)⟩

theorem carryRealizes {m fam f a c} (H : RawRules m fam f a c)
    (r x : Nat) (t rr : List Nat) (hr : 2≤r)
    (hv : Valid (x::t)) (hrr : all2 rr) :
    Realizes m fam a (Stage f fam t x r (rr++tail0))
      (clockCarry c fam r (x::t) rr) := by
  induction t generalizing r x rr with
  | nil =>
    rw [clockCarry]
    by_cases he : r%2=0
    · rw [if_pos he]
      have hj : r=2*(r/2-1)+2 := by omega
      have hk : x+r/2=x+(r/2-1)+1 := by omega
      have hl : r/2+2=(r/2-1)+3 := by omega
      have h := topStage H x (r/2-1) (rr++tail0)
      rw [← hj,← hk,← hl] at h
      exact prependRealizes h (topRealizes H (x+r/2) (x+r/2)
        ((r/2+2)::rr) (by omega) (by omega) (all2_cons (by omega) hrr))
    · rw [if_neg he]
      have hj : r=2*((r-3)/2)+3 := by omega
      have hk : (r+9)/2=(r-3)/2+6 := by omega
      have hl : x+(r+3)/2=x+(r-3)/2+3 := by omega
      have h := oddStage H x ((r-3)/2) [] rr hrr
      rw [← hj,← hk,← hl] at h
      exact h
  | cons q ll ih =>
    rw [clockCarry]
    by_cases he : r%2=0
    · rw [if_pos he]
      have hx : 3≤x := hv.1
      have hj : r=2*(r/2-1)+2 := by omega
      have hk : x+r/2-2=x+(r/2-1)-1 := by omega
      have hl : r/2+2=(r/2-1)+3 := by omega
      have h := evenStage H x (r/2-1) q ll (rr++tail0) hx
      rw [← hj,← hk,← hl] at h
      exact prependRealizes h (ih (x+r/2-2) q ((r/2+2)::rr)
        (by omega) hv.2 (all2_cons (by omega) hrr))
    · rw [if_neg he]
      have hj : r=2*((r-3)/2)+3 := by omega
      have hk : (r+9)/2=(r-3)/2+6 := by omega
      have hl : x+(r+3)/2=x+(r-3)/2+3 := by omega
      have h := oddStage H x ((r-3)/2) (q::ll) rr hrr
      rw [← hj,← hk,← hl] at h
      exact h

def clockStep (c : Clock) (fam : Bool) : List Nat → Outcome
  | x::t => addCost (tailCost c fam (x-3)) (clockCarry c fam (x+2) t [])
  | [] => ⟨0,none⟩

theorem stepRealizes {m fam f a c} (H : RawRules m fam f a c)
    (s : List Nat) (hv : Valid s) (hl : 2≤s.length) :
    Realizes m fam a (Cc a fam s) (clockStep c fam s) := by
  cases s with
  | nil => simp at hl
  | cons x t =>
    cases t with
    | nil => simp at hl
    | cons q ll =>
      exact prependRealizes (tailStage H x q ll hv.1)
        (carryRealizes H (x+2) q ll [] (by omega) hv.2 (by simp [all2]))

/-- The accumulated time has a genuine halting query iff the selected
    outcome terminates; a return is a literal source execution prefix. -/
theorem realizedSource {m fam a z o} (H : Realizes m fam a z o) (head : Int) :
    match o.next with
    | some s => ∃ h, run m o.cost (embed head z) = some (embed h (Cc a fam s))
    | none => (run m o.cost (embed head z)).isSome = true ∧
        run m (o.cost+1) (embed head z) = none := by
  unfold Realizes at H
  cases hn : o.next with
  | none =>
    rw [hn] at H
    obtain ⟨w,hw,hh⟩ := H
    exact source_halt m o.cost z w hw hh head
  | some s =>
    rw [hn] at H
    exact source_sound m o.cost z (Cc a fam s) H head

#print axioms stepRealizes
#print axioms realizedSource
end G16CountedOrbit
