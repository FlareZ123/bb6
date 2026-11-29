import Raw54PackedAudit
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent8Raw54.PackedRun
open BB6Coverage BB6Coverage.Agent50Zipper BB6Coverage.Agent31Pump BB6Coverage.Agent10ZipAudit
open BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent50TNFPilot BB6.Agent10ZipAudit
open BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.FARChoice BB6.Agent8Raw54.OneRDBankAudit BB6.Agent8Raw54.PackedAudit
open BB6.Agent48PrefixAudit BB6.Agent47PartialAudit

theorem run_add (p : PartialMachine) (a b : Nat) (z : Cfg) :
    PackedAudit.run p (a+b) z = (PackedAudit.run p a z).bind (PackedAudit.run p b) := by
  induction a generalizing z with
  | zero => simp [PackedAudit.run]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [PackedAudit.run]
    cases PackedAudit.step p z with
    | none => rfl
    | some c => exact ih c

theorem join {p : PartialMachine} {a b n : Nat} {x y z : Cfg}
    (h : a+b=n) (ha : PackedAudit.run p a x = some y) (hb : PackedAudit.run p b y = some z) :
    PackedAudit.run p n x = some z := by
  rw [← h,run_add,ha]
  exact hb

theorem lastCover {p : PartialMachine} {n B : Nat} {s : Slot} {z : Cfg}
    (hr : PackedAudit.run p n PackedAudit.start = some z)
    (hq : PackedAudit.query B p n s z = true)
    (hs : restOK p s = true)
    (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (hn : weightedTNFNoAssignedHalt p) : Cover (WeightedBound B) p := by
  apply PackedAudit.close (bank := #[]) (a := B) (t := .last n s) (ks := []) (Nat.le_refl B)
  · simp [CoarseAudit.verified]
  · exact hf
  · exact hn
  · unfold PackedAudit.prefixCheck PackedAudit.checkAt PackedAudit.advance
    simp only [Nat.zero_le,ite_true,Nat.sub_zero,hr,hq,hs,Bool.true_and]
  · simp [residualKeys,bankResiduals]
  · exact emptyCovered B
#print axioms join
#print axioms lastCover
end BB6.Agent8Raw54.PackedRun
