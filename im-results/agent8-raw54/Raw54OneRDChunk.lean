import Raw54OneRDGraft
import ZipThreeHoleAudit
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent8Raw54.OneRDChunk
open BB6Coverage BB6Coverage.Agent50Zipper BB6Coverage.Agent10ZipAudit
open BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent8Raw54.OneRDGraft
open BB6Coverage.Agent31Pump BB6.Agent50TNFPilot

/-- A window certificate composes along exact intermediate zipper configurations. -/
theorem window_add (p : PartialMachine) (right : Bool) (boundary : Int)
    (a b : Nat) (x : Z) :
    zipWindow p right boundary (a+b) x =
      (zipWindow p right boundary a x).bind (zipWindow p right boundary b) := by
  induction a generalizing x with
  | zero => simp [zipWindow]
  | succ a ih =>
    rw [show a+1+b = (a+b)+1 by omega]
    by_cases hx : BB6Coverage.Agent50SideCycle.side right boundary x.h
    · simp only [zipWindow,hx,ite_true]
      cases h : step p x with
      | none => rfl
      | some y => exact ih y
    · simp [zipWindow,hx]

theorem window_join {p : PartialMachine} {right : Bool} {boundary : Int}
    {a b : Nat} {x y z : Z}
    (ha : zipWindow p right boundary a x = some y)
    (hb : zipWindow p right boundary b y = some z) :
    zipWindow p right boundary (a+b) x = some z := by
  rw [window_add,ha]
  exact hb

/-- No simulation of the whole prefix or period is needed in this theorem. -/
theorem chunkCycle {p : PartialMachine} {entry period : Nat} {right : Bool}
    {boundary : Int} {c d : Z} (hp : 0 < period)
    (he : zrun p entry start = some c)
    (hw : zipWindow p right boundary period c = some d)
    (ht : zipTailEq right boundary c d = true) (B : Nat) :
    Cover (WeightedBound B) p := by
  have hc : zipCycle p entry period right boundary = true := by
    simp only [zipCycle,he,hw,ht]
  exact Cover.leaf p (fun m hm => weighted_never B m
    (zipCycle_sound p entry period right boundary hp hc m hm))

/-- Query at the exact checked endpoint of a chunked prefix. -/
theorem chunkLast {p : PartialMachine} {n : Nat} {s : Slot} {z : Z} {B : Nat}
    (hr : zrun p n start = some z)
    (hq : (z.q,z.l.headD false) = s)
    (hh : p s = none) (hw : weightOK p s n B = true)
    (rest : restOK p s = true)
    (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (hno : weightedTNFNoAssignedHalt p) : Cover (WeightedBound B) p := by
  have hcheck : zipCheck B p (.last n s) = true := by
    simp only [zipCheck,zipQueryOK,zipRead,hr,Option.map_some,hq,hh,hw,rest]
    rfl
  exact Cover.leaf p (fun m hm => (certifiedZip B p (.last n s) hf hno hcheck).sound m hm)

#print axioms window_add
#print axioms window_join
#print axioms chunkCycle
#print axioms chunkLast
end BB6.Agent8Raw54.OneRDChunk
