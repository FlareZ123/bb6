import H1142Packed

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent6H1142

/-- Literal six-state action, avoiding repeated partial-table decoding in seed replay. -/
def stepF (z : Packed) : Option Packed :=
  let b := z.l % 2 == 1
  match act z.q b with
  | none => none
  | some (d,q) =>
    if d then some ⟨q, z.r % 2 + 2 * ((!b).toNat + 2 * (z.l / 2)), z.r / 2⟩
    else some ⟨q,z.l / 2,(!b).toNat + 2*z.r⟩

theorem action_decode (q : Q) (b : Bool) :
    (p (q,b)).bind id = (act q b).map (fun (d,z) => (⟨!b,d,z⟩ : Move)) := by
  rcases q with ⟨q,hq⟩
  have hq' : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;> rfl

theorem stepF_eq (z : Packed) : stepF z = stepP p z := by
  unfold stepF stepP readP
  rw [action_decode]
  cases h : act z.q (z.l % 2 == 1) with
  | none => simp [h]
  | some dz => rcases dz with ⟨d,q⟩; cases d <;> simp [h,moveP]

def runF : Nat → Packed → Option Packed
  | 0,z => some z
  | n+1,z => (stepF z).bind (runF n)

theorem runF_eq (n : Nat) (z : Packed) : runF n z = runP p n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [runF,runP,stepF_eq]
    cases h : stepP p z <;> simp [ih]

#print axioms runF_eq
end BB6.Agent6H1142.Interaction
