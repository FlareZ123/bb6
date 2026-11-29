import Raw54RootOneRFChunk
namespace BB6.Agent43.Raw54RootOneRFChunk
open BB6Coverage BB6Coverage.Agent50Zipper BB6Coverage.Agent31Pump BB6Coverage.Agent10ZipAudit
theorem cycle_from_exact (p : PartialMachine) (e k : Nat) (r : Bool) (b : Int) (c d : Z) (he : zrun p e start = some c) (hw : zipWindow p r b k c = some d) (ht : zipTailEq r b c d = true) : zipCycle p e k r b = true := by
  unfold zipCycle
  simp only [he,hw]
  exact ht
end BB6.Agent43.Raw54RootOneRFChunk
