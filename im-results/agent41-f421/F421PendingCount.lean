import F421PendingReplay
namespace F421PendingCount
open F421PhysicalLedger F421IntervalCertificate F421IntervalFast F421Pending F421PendingCore F421PendingReplay
/-- The terminal population count follows from the checked final compact state. -/
theorem replay_count (H B : Nat) (initial : List Row) (ss : List Nat) (sf : Core) (es : List Event)
    (hB : 0<B) (hb : Born 0 initial) (hv : validRows B H [] initial) (hlen : ss.length=H)
    (he : run H B 0 (initCore H modelEmpty initial) ss=some (sf,es)) :
    (physicalIterate B H (initial.map (fun r=>(r.initial,r.credit)))).length=sf.base+sf.pending.length := by
  have hm : Model H 0 (initCore H modelEmpty initial) initial := by
    simpa using initialize_model H modelEmpty [] initial (model_empty H 0) hb hv
  obtain ⟨rs,hrlen,hvalid,hplan,hmodel,_⟩:=run_sound H B 0 _ sf initial ss es hB hm he
  have hinit : snapshot B 0 initial=initial.map (fun r=>(r.initial,r.credit)) := initial_snapshot B H [] initial hb hv
  have hfull:=validRows_append B H [] initial rs hv (by simpa using hvalid)
  have hr:=interval_replay B H 0 initial rs hB hfull hb hplan
  rw [hrlen,hlen,Nat.zero_add,hinit] at hr
  rw [hr]
  have hcnt:=model_count H H sf (initial++rs) (by simpa [hlen] using hmodel) (by omega)
  exact (rowsAt_length B H [] (initial++rs)).trans hcnt

#print axioms replay_count
end F421PendingCount
