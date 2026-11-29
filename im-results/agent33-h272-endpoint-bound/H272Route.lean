import H272Fast
import H272Nested

namespace H272Route
open H272Affine H272Fast H272Nested H272RankBound

structure Hint where
  count : Nat
  stride : Nat
  ops : List Op
  deriving Repr

def initialLine (s : State) : Line := (⟨s.1,0⟩,⟨s.2,1⟩)

@[simp] theorem initialLine_zero (s : State) : (initialLine s).at 0 = s := by
  simp [initialLine,Line.at,Aff.at]

def eval (s : State) (h : Hint) : Option State :=
  let p := initialLine s
  if h.count = 0 then some s
  else if h.count = 1 then (fastWord 0 p h.ops).map (fun q => q.at 0)
  else if fastWord ((h.count-1)*h.stride) p h.ops == some (shifted p h.stride)
       then some ((shifted p (h.count*h.stride)).at 0) else none

theorem eval_sound {s t : State} {h : Hint} (hc : eval s h = some t) : Rch s t := by
  unfold eval at hc
  dsimp only at hc
  split at hc
  next hz => cases hc; exact rch_refl _
  next hz =>
    split at hc
    next h₁ =>
      cases hw : fastWord 0 (initialLine s) h.ops with
      | none => simp [hw] at hc
      | some q =>
        simp only [hw,Option.map_some,Option.some.injEq] at hc
        have hh := fastWord_sound hw (i := 0) (by omega) (by omega)
        simpa [hc] using hh
    next h₁ =>
      split at hc
      next hw =>
        have hw' := beq_iff_eq.mp hw
        cases hc
        let p := initialLine s
        have step (j : Nat) (hj : j < h.count) :
            Rch (p.at (j*h.stride:Nat)) (p.at ((j+1)*h.stride:Nat)) := by
          have hm : j*h.stride ≤ (h.count-1)*h.stride := Nat.mul_le_mul_right _ (by omega)
          have hh := fastWord_sound hw' (i := (j*h.stride:Nat)) (by omega) (by omega)
          rw [shifted_at] at hh
          simpa [p,Nat.add_mul,Int.natCast_add,Int.natCast_mul] using hh
        have all (j : Nat) (hj : j ≤ h.count) : Rch s (p.at (j*h.stride:Nat)) := by
          induction j with
          | zero => simpa [p] using rch_refl s
          | succ j ih => exact rch_trans (ih (by omega)) (step j (by omega))
        simpa [p] using all h.count (by omega)
      next => contradiction

def route (s : State) : List Hint → Option State
  | [] => some s
  | h::hs => (eval s h).bind (fun t => route t hs)

theorem route_sound {s t : State} {hs : List Hint} (hc : route s hs = some t) : Rch s t := by
  induction hs generalizing s with
  | nil => cases hc; exact rch_refl _
  | cons h hs ih =>
    simp only [route] at hc
    cases he : eval s h with
    | none => simp [he] at hc
    | some u => rw [he] at hc; exact rch_trans (eval_sound he) (ih hc)

#print axioms eval_sound
#print axioms route_sound
end H272Route
