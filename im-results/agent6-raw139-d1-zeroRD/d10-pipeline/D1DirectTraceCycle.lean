import D1Direct
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent6D1DirectTraceCycle
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent6D1Direct BB6.Agent31ThreeHole
open BB6.Agent6D1PackedTable BB6.Agent6D1PackedTree BB6.Agent6NormalizedPrefix
open BB6Coverage.Agent13PackedZipper BB6.Agent3PackedCycle
open BB6.Agent6D1TreeTools BB6.Agent10ZipAudit

theorem run_add (x n k : Nat) (z : H) :
    runD x (n+k) z = (runD x n z).bind (runD x k) := by
  induction n generalizing z with
  | zero => simp [runD]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [runD]
    cases stepD x z with
    | none => rfl
    | some t => exact ih t

theorem join {x n k : Nat} {a b c : H}
    (h : runD x n a = some b) (g : runD x k b = some c) :
    runD x (n+k) a = some c := by
  rw [run_add,h]
  exact g

/-- Turn exact, independently checked packed-run segments into a last-hole
    weighted Cover. The initial table, TNF support, weighted delay and every
    other row still pass the existing source-semantic checker. -/
theorem last_cover (B : Nat) (xs : List Nat) (x cut n : Nat) (s : Slot) (z : H)
    (ht : tableOK (table x) (FAR.fromCodes xs) = true)
    (hs : supportOK (FAR.fromCodes xs) cut = true) (hc : 0 < cut)
    (hf : FAR.fromCodes xs initialSlot = some (some ⟨true,true,1⟩))
    (hr : runD x n startH = some z)
    (hq : queryH B (table x) n s z && restOK (table x) s = true) :
    Cover (WeightedBound B) (FAR.fromCodes xs) := by
  apply BB6.Agent6D1Direct.cover B xs x cut (.closed (.last n s)) ht hs hc hf
  simp only [BB6.Agent6D1Direct.fastRoot, BB6.Agent6D1Direct.fast, leafD, advanceD,
    Nat.zero_le, ite_true, Nat.sub_zero, hr]
  exact hq

theorem window_add (x : Nat) (r : Bool) (b : Int) (n k : Nat) (z : H) :
    windowD x r b (n+k) z = (windowD x r b n z).bind (windowD x r b k) := by
  induction n generalizing z with
  | zero => simp [windowD]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [windowD]
    split
    · cases stepD x z with
      | none => rfl
      | some t => exact ih t
    · rfl

theorem window_join {x n k : Nat} {r : Bool} {b : Int} {a c d : H}
    (h : windowD x r b n a = some c) (g : windowD x r b k c = some d) :
    windowD x r b (n+k) a = some d := by
  rw [window_add,h]
  exact g

theorem cycle_cover (B : Nat) (xs : List Nat) (x cut e k : Nat) (r : Bool) (b : Int)
    (c d : H) (ht : tableOK (table x) (FAR.fromCodes xs) = true)
    (hs : supportOK (FAR.fromCodes xs) cut = true) (hc : 0 < cut)
    (hf : FAR.fromCodes xs initialSlot = some (some ⟨true,true,1⟩))
    (he : runD x e startH = some c) (hw : windowD x r b k c = some d)
    (hk : 0 < k) (htail : tailH r b c d = true) :
    Cover (WeightedBound B) (FAR.fromCodes xs) := by
  apply BB6.Agent6D1Direct.cover B xs x cut (.closed (.cycle e k r b)) ht hs hc hf
  simp only [BB6.Agent6D1Direct.fastRoot, BB6.Agent6D1Direct.fast, leafD, advanceD,
    Nat.zero_le, ite_true, Nat.sub_zero, he, hw, hk, decide_true, Bool.true_and]
  exact htail

#print axioms window_join
#print axioms cycle_cover
#print axioms join
#print axioms last_cover
end BB6.Agent6D1DirectTraceCycle
