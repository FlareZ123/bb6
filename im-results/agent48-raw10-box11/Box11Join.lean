import Box11BranchCore
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent48Box11Join
open BB6Coverage BB6.Agent48Box12 BB6.Agent48PackedFinite
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (index code decode code_ok fromCodes)

structure BoundRow (B : Nat) where
  cs : Array Nat
  bound : ∀ m, Fits BB6.Agent48Box11.baseBox m → compatible (fromCodes cs) m → DecidedBelow B m

def joinCheck {B : Nat} (cs : Array Nat) (s : Slot) (rows : Array (BoundRow B)) : Bool :=
  (List.range 25).all fun v => match rows[v]? with
  | none => false
  | some r => decide (r.cs = cs.setIfInBounds (index s) v)

theorem joinRows_sound {B : Nat} (cs : Array Nat) (s : Slot) (rows : Array (BoundRow B))
    (hs : cs.size = 12) (h : joinCheck cs s rows = true)
    (m : Machine) (hm : Fits BB6.Agent48Box11.baseBox m) (hp : compatible (fromCodes cs) m) : DecidedBelow B m := by
  have hc := code_ok (m s)
  have hh := List.all_eq_true.mp h (code (m s)) (List.mem_range.mpr hc.1)
  cases hr : rows[code (m s)]? with
  | none => simp [hr] at hh
  | some r =>
    rw [hr] at hh
    have he : r.cs = setCode cs s (m s) := of_decide_eq_true hh
    apply r.bound m hm
    rw [he,fromCodes_set cs hs]
    exact compatible_refine _ m s hp

#print axioms joinRows_sound
end BB6.Agent48Box11Join
