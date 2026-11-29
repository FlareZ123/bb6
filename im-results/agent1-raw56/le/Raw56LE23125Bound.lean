import Raw56LE23125Trace
import CanonicalPartial

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent11Raw56.LE1RC23125
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6Coverage.Agent10ZipAudit BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent31ThreeHole BB6.Agent47CanonicalFrontier

theorem query_to_known (n : Nat)
    (hr : ∃ z, run0 p n ⟨0,[],[]⟩ = some z ∧ (z.q,z.l.headD false) = (1,true)) :
    (knownRun p n).map readSlot = some (1,true) := by
  obtain ⟨c,hc,hs⟩ := hr
  have hz : (zrun p n start).map project = some c :=
    (run_project p n start).trans hc
  rw [knownRun_zip]
  cases he : zrun p n start with
  | none => simp [he] at hz
  | some z =>
    simp only [he,Option.map_some,Option.some.injEq] at hz
    have hq : z.q=c.q := congrArg Z0.q hz
    have hl : z.l=c.l := congrArg Z0.l hz
    simp only [he,Option.map_some,read_embed,hq,hl] at ⊢
    exact congrArg some hs

theorem lastBound (n B : Nat)
    (h : (knownRun p n).map readSlot = some (1,true))
    (hw : weightOK p (1,true) n B = true) :
    ∀ m, compatible p m → WeightedBound B m := by
  cases hrun : knownRun p n with
  | none => simp [hrun] at h
  | some c =>
    have hs : readSlot c = (1,true) := by simpa [hrun] using h
    have root : p initialSlot = some (some ⟨true,true,1⟩) := rfl
    have hh : p (1,true) = none := rfl
    have hrest : restOK p (1,true) = true := by decide
    have cert : WeightedTNFCertificate B p 6 :=
      .lastHole root (support6 _) (by decide) hrun (by simpa [hs] using hh)
        (by simpa [hs] using restOK_sound p (1,true) hrest)
        (by simpa [hs] using weightOK_sound p (1,true) n B hw)
    exact cert.sound

theorem bound (m : Machine) (hm : compatible p m) : WeightedBound 1000000 m :=
  lastBound 246741 1000000 (query_to_known 246741 exactRun) (by decide) m hm

theorem all_quotient (m : Machine) (hm : TNFQuotientCompatible p m) :
    WeightedBound 1000000 m := quotientSafe (by rfl : p initialSlot = some (some ⟨true,true,1⟩)) bound m hm

theorem cover : Cover (WeightedBound 1000000) p :=
  .leaf p (fun m hm => all_quotient m (compatible_quotient hm))

#print axioms query_to_known
#print axioms bound
#print axioms all_quotient
#print axioms cover
end BB6.Agent11Raw56.LE1RC23125
