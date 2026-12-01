import Raw40A1LEE01RA323
import CanonicalPartial
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent42Raw40A1LEE01RA323
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent13BlankDelay
open BB6Coverage.Agent10ZipAudit BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent50TNFPilot
theorem read_query : zipRead table 1402506 = some (5,false) := by
  have hz : (zrun table 1402506 start).map project = some ⟨5,[false,false,true],U 895⟩ := (run_project table 1402506 start).trans query
  cases h : zrun table 1402506 start with
  | none => simp [h] at hz
  | some z =>
    have hq : project z = ⟨5,[false,false,true],U 895⟩ := by simpa only [h,Option.map_some,Option.some.injEq] using hz
    have hq1 := congrArg Z0.q hq
    have hl := congrArg Z0.l hq
    change z.q = 5 at hq1
    change z.l = [false,false,true] at hl
    simp only [zipRead,h,Option.map_some,hq1,hl,List.headD_cons]
theorem checked (cut : Nat) : canonicalCheck 1402507 table cut (.closed (.last 1402506 (5,false))) = true := by
  simp only [canonicalCheck,prefixCheck_eq,zipCheck,zipQueryOK,read_query]
  decide +kernel
#print axioms checked
end BB6.Agent42Raw40A1LEE01RA323
