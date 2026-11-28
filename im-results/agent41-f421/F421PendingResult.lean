import F421PendingComplete
import F421PendingCount

namespace F421PendingData
open F421PhysicalLedger F421IntervalCertificate F421IntervalFast F421PendingCore F421PendingReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem exact_count : (physicalIterate 4 32750 (initial.map (fun r=>(r.initial,r.credit)))).length=8215 := by
  exact F421PendingCount.replay_count 32750 4 initial suffixStops0 finish suffixEvents0 (by decide) initial_born initial_valid suffixLen0 entire_run

theorem endpoint_count : endpoint.length=8215 := by rw [←exact_endpoint]; exact exact_count

theorem initial_survivor : snapshot 4 32750 initial=[(2359288,3145739)] := by
  have hcheck : (checkRows 4 32750 (empty 15) initial).map (fun s=>s.survivorsRev.reverse)=some [(2359288,3145739)] := by decide +kernel
  cases he : checkRows 4 32750 (empty 15) initial with
  | none => simp [he] at hcheck
  | some s =>
    simp only [he,Option.map_some,Option.some.injEq] at hcheck
    have hh := (checkRows_sound 4 32750 (empty 15) s [] initial (state_empty 15 4 32750) (by decide) he).2.2.2
    simpa only [List.nil_append] using hh.symm.trans hcheck

def factoredEndpoint : List Tag := (2359288,3145739)::output 4 6311921 suffixEvents0

theorem factored_eq : endpoint=factoredEndpoint := by
  rw [endpoint,initial_survivor]
  rfl

#print axioms exact_count
#print axioms endpoint_count
#print axioms factored_eq
end F421PendingData
