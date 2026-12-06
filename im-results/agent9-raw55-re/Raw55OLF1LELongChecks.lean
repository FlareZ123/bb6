import Raw55OLF1LE434Replay
import Raw55OLF990ReplayCover
import ZipThreeHoleAudit

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9OLF1LELongChecks
open BB6Coverage BB6Coverage.Agent50Zipper BB6Coverage.Agent31Pump
open BB6Coverage.Agent10ZipAudit BB6.Agent10ZipAudit BB6.Agent31ThreeHole
open BB6.Agent24Raw45Pad BB6.Agent13BlankDelay

/-- Projected exact runs provide the existing zip query check without
evaluating the entire primitive run or even constructing its full tape. -/
theorem zipRead0 (p : PartialMachine) (n : Nat) (z : Z0)
    (h : run0 p n ⟨0,[],[]⟩ = some z) :
    zipRead p n = some (z.q,z.l.headD false) := by
  have hp : (zrun p n start).map project = some z :=
    (run_project p n start).trans h
  have he := congrArg (Option.map (fun x : Z0 => (x.q,x.l.headD false))) hp
  simpa only [Option.map_map, Option.map_some, Function.comp_def, project, zipRead] using he

theorem zipReadReach (p : PartialMachine) (n : Nat) (z : Z0)
    (h : Reach p n ⟨0,[],[]⟩ z) :
    zipRead p n = some (z.q,z.l.headD false) := by
  obtain ⟨w,hw,he⟩ := h
  rw [zipRead0 p n w hw]
  rcases he with ⟨hq,hl,hr⟩
  rw [hq,sideHead hl]

theorem check434 (p : PartialMachine)
    (h : tableOK p BB6.Agent9Raw55OLF1LE434.table = true) :
    zipCheck 84192029983184729 p (.last 84192029983184723 (0,true)) = true := by
  rw [tableOK_sound _ _ h]
  have hr : zipRead BB6.Agent9Raw55OLF1LE434.table 84192029983184723 = some (0,true) :=
    zipRead0 _ _ _ BB6.Agent9Raw55OLF1LE434.lastReached
  simp only [zipCheck,zipQueryOK,hr]
  decide

theorem check990 (p : PartialMachine)
    (h : tableOK p BB6.Agent9Raw55OLF1LE990.table = true) :
    zipCheck 84192029983184729 p (.last 136333196 (0,true)) = true := by
  rw [tableOK_sound _ _ h]
  have hr : zipRead BB6.Agent9Raw55OLF1LE990.table 136333196 = some (0,true) :=
    zipReadReach _ _ _ BB6.Agent9OLF990Gap.lastReached
  simp only [zipCheck,zipQueryOK,hr]
  decide
#print axioms check434
#print axioms check990
end BB6.Agent9OLF1LELongChecks
