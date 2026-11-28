import F421PendingCore

set_option linter.unusedSimpArgs false

namespace F421PendingReplay
open F421PhysicalLedger F421IntervalCertificate F421IntervalTree F421IntervalFast F421Pending F421PendingCore

/-- Compact output data are independently checkable in small chunks. -/
def run (H B t : Nat) (s : Core) : List Nat → Option (Core × List Event)
  | [] => some (s,[])
  | stop::ss => do
    let (s',e) ← step H B t s stop
    let (sf,es) ← run H B (t+1) s' ss
    return (sf,e::es)

def output (B last : Nat) : List Event → List Tag
  | [] => []
  | e::es =>
    let q:=eventCredit last e
    if e.rem=0 then output B q es
    else (eventP B e,q)::output B q es

theorem run_append (H B t : Nat) (s s1 s2 : Core) (xs ys : List Nat) (es fs : List Event)
    (hx : run H B t s xs=some (s1,es))
    (hy : run H B (t+xs.length) s1 ys=some (s2,fs)) :
    run H B t s (xs++ys)=some (s2,es++fs) := by
  induction xs generalizing t s es with
  | nil =>
    simp only [run,Option.some.injEq,Prod.mk.injEq] at hx
    rcases hx with ⟨rfl,rfl⟩
    simpa using hy
  | cons x xs ih =>
    cases hs : step H B t s x with
    | none => simp [run,hs] at hx
    | some p =>
      rcases p with ⟨u,e⟩
      cases hr : run H B (t+1) u xs with
      | none => simp [run,hs,hr] at hx
      | some p =>
        rcases p with ⟨v,gs⟩
        simp [run,hs,hr] at hx
        rcases hx with ⟨rfl,rfl⟩
        have htime : t+1+xs.length=t+(x::xs).length := by simp; omega
        rw [←htime] at hy
        have hrec:=ih (t+1) u gs hr hy
        simp [run,hs,hrec]

/-- A successful compact run generates a valid interval ledger and exactly
    the factored surviving output, with no trusted numerical arithmetic. -/
theorem run_sound (H B t : Nat) (s sf : Core) (pre : List Row) (ss : List Nat) (es : List Event)
    (hB : 0<B) (hm : Model H t s pre) (he : run H B t s ss=some (sf,es)) :
    ∃ rs, rs.length=ss.length ∧ validRows B H pre rs ∧ BirthPlan B H t pre rs ∧
      Model H (t+ss.length) sf (pre++rs) ∧
      rowsAt B H pre rs=output B (lastCredit 0 (snapshot B t pre)) es := by
  induction ss generalizing t s pre es with
  | nil =>
    simp only [run,Option.some.injEq,Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩
    exact ⟨[],rfl,trivial,trivial,by simpa using hm,rfl⟩
  | cons stop ss ih =>
    cases hs : step H B t s stop with
    | none => simp [run,hs] at he
    | some p =>
      rcases p with ⟨s',e⟩
      cases hr : run H B (t+1) s' ss with
      | none => simp [run,hs,hr] at he
      | some p =>
        rcases p with ⟨sf',es'⟩
        simp [run,hs,hr] at he
        rcases he with ⟨rfl,rfl⟩
        let r:=birthFrom B t stop (lastCredit 0 (snapshot B t pre)) e
        have hstep:=step_sound H B t s s' stop e pre hB hm hs
        change t<H ∧ Valid B H pre r ∧ BirthStep B t pre r ∧
          Model H (t+1) s' (pre++[r]) ∧ _ at hstep
        obtain ⟨ht,hv,hbirth,hm',hout⟩:=hstep
        obtain ⟨rs,hlen,hvalid,hplan,hmod,hres⟩:=ih (t+1) s' (pre++[r]) es' hm' hr
        refine ⟨r::rs,by simp [hlen],⟨hv,hvalid⟩,⟨ht,hbirth,hplan⟩,?_,?_⟩
        · have htime : t+1+ss.length=t+(stop::ss).length := by simp; omega
          simpa only [htime,List.append_assoc,List.singleton_append] using hmod
        · have ha : active (t+1) r=true := (active_iff _ _).2 (by have := hbirth.1; have := hbirth.2.1; omega)
          rw [snapshot_last_snoc B (t+1) pre r ha] at hres
          have hc : r.credit=eventCredit (lastCredit 0 (snapshot B t pre)) e := rfl
          have hsplit : rowsAt B H pre (r::rs)=
              (if active H r then [(r.initial-spent B pre r H,r.credit)] else [])++rowsAt B H (pre++[r]) rs := by
            by_cases hh : active H r=true <;> simp [rowsAt,hh]
          rw [hsplit,hout,hres,hc]
          by_cases hh : e.rem=0 <;> simp [output,hh]

def addInitial (H : Nat) (s : Core) (r : Row) : Core :=
  if r.stop≤H then ⟨s.base,insertStop r.stop s.pending⟩ else ⟨s.base+1,s.pending⟩

def initCore (H : Nat) (s : Core) : List Row → Core
  | [] => s
  | r::rs => initCore H (addInitial H s r) rs

theorem initialize_model (H : Nat) (s : Core) (pre rs : List Row)
    (hm : Model H 0 s pre) (hb : Born 0 rs) (hv : validRows B H pre rs) :
    Model H 0 (initCore H s rs) (pre++rs) := by
  induction rs generalizing s pre with
  | nil => simpa [initCore] using hm
  | cons r rs ih =>
    have hstep : Model H 0 (addInitial H s r) (pre++[r]) :=
      model_append H 0 s pre r hm (hb r (by simp)) (by have := hv.1.1; omega) hv.1.2.1
    have htail : Born 0 rs := fun r hr=>hb r (by simp [hr])
    simpa [initCore,List.append_assoc] using ih (addInitial H s r) (pre++[r]) hstep htail hv.2

/-- Source-independent exact endpoint theorem. Initial rows are verified by
    the small initial interval checker; compact chunks check all births. -/
theorem replay (H B : Nat) (initial : List Row) (ss : List Nat) (sf : Core) (es : List Event)
    (hB : 0<B) (hb : Born 0 initial) (hv : validRows B H [] initial) (hlen : ss.length=H)
    (he : run H B 0 (initCore H modelEmpty initial) ss=some (sf,es)) :
    physicalIterate B H (initial.map (fun r=>(r.initial,r.credit))) =
      snapshot B H initial ++ output B (recordLast 0 initial) es := by
  have hm : Model H 0 (initCore H modelEmpty initial) initial := by
    simpa using initialize_model H modelEmpty [] initial (model_empty H 0) hb hv
  obtain ⟨rs,hrlen,hvalid,hplan,_,houtput⟩:=run_sound H B 0 _ sf initial ss es hB hm he
  have hinit : snapshot B 0 initial=initial.map (fun r=>(r.initial,r.credit)) := initial_snapshot B H [] initial hb hv
  have hfull:=validRows_append B H [] initial rs hv (by simpa using hvalid)
  have hr:=interval_replay B H 0 initial rs hB hfull hb hplan
  rw [hrlen,hlen,Nat.zero_add,hinit] at hr
  rw [hr]
  have he' : lastCredit 0 (snapshot B 0 initial)=recordLast 0 initial := by rw [hinit,initial_credit]
  rw [he'] at houtput
  simp only [snapshot,rowsAt_append,List.nil_append] at *
  rw [houtput]

#print axioms run_append
#print axioms run_sound
#print axioms replay
end F421PendingReplay
