import F421IntervalCertificate
import F421IntervalTree

set_option linter.unusedSimpArgs false

namespace F421IntervalFast
open F421PhysicalLedger F421IntervalCertificate F421IntervalTree

/-- The tree's weight at cycle t is 2^(number of older live rows). -/
def Models {d : Nat} (tr : Tree d) (pre : List Row) : Prop :=
  WellFormed tr ∧ ∀ t, t<2^d → value tr 0 t=2^activeCount t pre

theorem model_empty (d : Nat) : Models (.uniform d 1) [] := by
  refine ⟨trivial,?_⟩
  intro t _; rfl

theorem model_snoc {d : Nat} (tr : Tree d) (pre : List Row) (r : Row)
    (h : Models tr pre) : Models (doubleRange d tr 0 r.birth r.stop) (pre++[r]) := by
  have hc:=doubleRange_correct d tr 0 r.birth r.stop h.1
  refine ⟨hc.1,?_⟩
  intro t ht
  rw [hc.2 t (by omega) (by simpa using ht),h.2 t ht,activeCount_snoc]
  by_cases ha : r.birth≤t ∧ t<r.stop
  · have hb := (active_iff t r).2 ha
    simp [ha,hb,Nat.pow_succ,Nat.mul_comm]
  · have hb := (inactive_iff t r).2 ha
    simp [ha,hb]

theorem query_model {d : Nat} (tr : Tree d) (pre : List Row) (lo hi : Nat)
    (h : Models tr pre) : query tr 0 lo hi =
      sumN (clip lo hi (fun t=>2^activeCount t pre)) 0 (2^d) := by
  rw [query_correct tr 0 lo hi h.1]
  apply sumN_congr
  intro t _ ht
  simp only [clip]
  rw [h.2 t (by simpa using ht)]

theorem sumN_clip_cut (f : Nat→Nat) (lo hi T N : Nat) (hh : hi≤T) (hT : T≤N) :
    sumN (clip lo hi f) 0 N=sumN (clip lo hi f) 0 T := by
  rw [show N=T+(N-T) by omega,sumN_add]
  have he : sumN (clip lo hi f) (0+T) (N-T)=sumN (fun _=>0) (0+T) (N-T) := by
    apply sumN_congr
    intro t ht _
    simp [clip,show ¬(lo≤t ∧ t<hi) by omega]
  rw [he,sumN_const]
  simp

theorem query_point {d : Nat} (tr : Tree d) (pre : List Row) (t : Nat)
    (h : Models tr pre) (ht : t<2^d) : query tr 0 t (t+1)=2^activeCount t pre := by
  rw [query_model tr pre t (t+1) h,sumN_clip_cut _ t (t+1) (t+1) (2^d) (by omega) (by omega)]
  simp only [sumN,clip,Nat.zero_add,Nat.le_refl,true_and,Nat.lt_succ_self,ite_true]
  have he : sumN (clip t (t+1) (fun x=>2^activeCount x pre)) 0 t = sumN (fun _=>0) 0 t := by
    apply sumN_congr
    intro x _ hx
    simp [clip,show ¬(t≤x ∧ x<t+1) by omega]
  rw [he,sumN_const]
  simp

theorem spent_sum (B : Nat) (pre : List Row) (r : Row) (T : Nat) :
    spent B pre r T=sumN (clip r.birth r.stop (fun t=>2^activeCount t pre)) 0 T*(2*B) := by
  induction T with
  | zero => simp [spent,sumN]
  | succ T ih =>
    simp only [spent,sumN,ih,Nat.add_mul,Nat.zero_add,clip]
    by_cases h : r.birth≤T ∧ T<r.stop
    · have hb := (active_iff T r).2 h
      simp only [hb,ite_true,h,rate]
      congr 1
      ac_rfl
    · have hb := (inactive_iff T r).2 h
      simp [hb,h]

/-- The fast range query is exactly the spent quantity in the mathematical
    interval certificate; it includes neither births nor deaths outside [0,T). -/
theorem spent_query {d : Nat} (tr : Tree d) (B : Nat) (pre : List Row) (r : Row) (T : Nat)
    (h : Models tr pre) (hT : T≤2^d) :
    spent B pre r T=query tr 0 r.birth (min r.stop T)*(2*B) := by
  rw [spent_sum,query_model tr pre r.birth (min r.stop T) h,
    sumN_clip_cut _ r.birth (min r.stop T) T (2^d) (Nat.min_le_right _ _) hT]
  congr 1
  apply sumN_congr
  intro t _ ht
  have ht' : t<T := by omega
  simp [clip,show (r.birth≤t ∧ t<r.stop) ↔ (r.birth≤t ∧ t<min r.stop T) by omega]

structure State (d : Nat) where
  tree : Tree d
  last : Nat
  survivorsRev : List Tag

def empty (d : Nat) : State d := ⟨.uniform d 1,0,[]⟩

def recordLast (p : Nat) : List Row → Nat
  | [] => p
  | r::rs => recordLast r.credit rs

theorem recordLast_snoc (p : Nat) (pre : List Row) (r : Row) :
    recordLast p (pre++[r])=r.credit := by
  induction pre generalizing p with
  | nil => rfl
  | cons x xs ih => exact ih x.credit

theorem lastCredit_append (p : Nat) (xs ys : List Tag) :
    lastCredit p (xs++ys)=lastCredit (lastCredit p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨l,c⟩; exact ih c

theorem snapshot_snoc_active (B t : Nat) (pre : List Row) (r : Row) (ha : active t r=true) :
    snapshot B t (pre++[r]) = snapshot B t pre++[(r.initial-spent B pre r t,r.credit)] := by
  simp [snapshot,rowsAt_append,rowsAt,ha]

theorem snapshot_snoc_inactive (B t : Nat) (pre : List Row) (r : Row) (ha : active t r=false) :
    snapshot B t (pre++[r])=snapshot B t pre := by
  simp [snapshot,rowsAt_append,rowsAt,ha]

theorem snapshot_last_snoc (B t : Nat) (pre : List Row) (r : Row) (ha : active t r=true) :
    lastCredit 0 (snapshot B t (pre++[r]))=r.credit := by
  rw [snapshot_snoc_active B t pre r ha,lastCredit_append]
  rfl

def StateModel {d : Nat} (B H : Nat) (st : State d) (pre : List Row) : Prop :=
  Models st.tree pre ∧ st.last=recordLast 0 pre ∧ st.survivorsRev.reverse=snapshot B H pre

theorem state_empty (d B H : Nat) : StateModel B H (empty d) [] := by
  exact ⟨model_empty d,rfl,rfl⟩

/-- One interval check, independent of the lifetime recurrence. Failure
    rejects the supplied certificate; success retains exact survivors. -/
def addRow {d : Nat} (B H : Nat) (st : State d) (r : Row) : Option (State d) :=
  if r.birth<r.stop ∧ r.stop≤H+1 ∧ r.birth≤H then
    let cost := query st.tree 0 r.birth (min r.stop H)*(2*B)
    if r.stop≤H then
      if cost=r.initial then some ⟨doubleRange d st.tree 0 r.birth r.stop,r.credit,st.survivorsRev⟩ else none
    else
      if cost<r.initial then some ⟨doubleRange d st.tree 0 r.birth r.stop,r.credit,(r.initial-cost,r.credit)::st.survivorsRev⟩ else none
  else none

theorem addRow_sound {d : Nat} (B H : Nat) (st st' : State d) (pre : List Row) (r : Row)
    (h : StateModel B H st pre) (hH : H≤2^d) (he : addRow B H st r=some st') :
    Valid B H pre r ∧ StateModel B H st' (pre++[r]) := by
  unfold addRow at he
  split at he
  next hg =>
    have hmod:=model_snoc st.tree pre r h.1
    have hlast:=recordLast_snoc 0 pre r
    have hcost:=spent_query st.tree B pre r H h.1 hH
    by_cases hd : r.stop≤H
    · simp only [ite_eq_left hd] at he
      split at he
      next hc =>
        have hq:=spent_query st.tree B pre r r.stop h.1 (by omega)
        have hmin : min r.stop H=r.stop := Nat.min_eq_left hd
        have hc' : spent B pre r r.stop=r.initial := by
          rw [hq,Nat.min_self,←hmin]
          exact hc
        cases he
        have ha : active H r=false := (inactive_iff H r).2 (by omega)
        exact ⟨⟨hg.1,hg.2.1,by simp [hd,hc']⟩,
          hmod,hlast.symm,by rw [snapshot_snoc_inactive B H pre r ha]; exact h.2.2⟩
      next hc => contradiction
    · simp only [ite_eq_right hd] at he
      split at he
      next hc =>
        have hc' : spent B pre r H<r.initial := by rw [hcost]; exact hc
        cases he
        have ha : active H r=true := (active_iff H r).2 (by omega)
        refine ⟨⟨hg.1,hg.2.1,by simp [hd,hc']⟩,hmod,hlast.symm,?_⟩
        rw [snapshot_snoc_active B H pre r ha]
        simp only [List.reverse_cons,h.2.2,hcost]
      next hc => contradiction
  next hg => contradiction

def checkRows {d : Nat} (B H : Nat) (st : State d) : List Row → Option (State d)
  | [] => some st
  | r::rs => (addRow B H st r).bind fun s => checkRows B H s rs

theorem checkRows_sound {d : Nat} (B H : Nat) (st st' : State d) (pre rs : List Row)
    (h : StateModel B H st pre) (hH : H≤2^d) (he : checkRows B H st rs=some st') :
    validRows B H pre rs ∧ StateModel B H st' (pre++rs) := by
  induction rs generalizing pre st with
  | nil => simp only [checkRows,Option.some.injEq] at he; subst st'; exact ⟨trivial,by simpa using h⟩
  | cons r rs ih =>
    simp only [checkRows] at he
    cases hstep : addRow B H st r with
    | none => simp [hstep] at he
    | some s =>
      simp only [hstep,Option.bind_some] at he
      have hlocal:=addRow_sound B H st s pre r h hH hstep
      have hf:=ih s (pre++[r]) hlocal.2 he
      exact ⟨⟨hlocal.1,hf.1⟩,by simpa [List.append_assoc] using hf.2⟩

/-- Compute a new birth's physical mass and immutable cumulative credit
    from a point query at the preceding cycle, before any death in that cycle. -/
def birthRow {d : Nat} (B t stop : Nat) (st : State d) : Row :=
  let w := query st.tree 0 t (t+1)
  ⟨t+1,stop,4*B*w,st.last+(16*w-1)⟩

def checkBirths {d : Nat} (B H : Nat) (t : Nat) (st : State d) : List Nat → Option (State d)
  | [] => some st
  | stop::ss => if t<H then
    (addRow B H st (birthRow B t stop st)).bind fun s => checkBirths B H (t+1) s ss
    else none

theorem checkBirths_sound {d : Nat} (B H t : Nat) (st st' : State d) (pre : List Row) (ss : List Nat)
    (h : StateModel B H st pre) (hH : H≤2^d)
    (hlast : st.last=lastCredit 0 (snapshot B t pre)) (he : checkBirths B H t st ss=some st') :
    ∃ rs, rs.length=ss.length ∧ validRows B H pre rs ∧ BirthPlan B H t pre rs ∧
      StateModel B H st' (pre++rs) := by
  induction ss generalizing t st pre with
  | nil =>
    simp only [checkBirths,Option.some.injEq] at he
    subst st'
    exact ⟨[],rfl,trivial,trivial,by simpa using h⟩
  | cons stop ss ih =>
    simp only [checkBirths] at he
    split at he
    next ht =>
      let r:=birthRow B t stop st
      cases hs : addRow B H st r with
      | none => change (addRow B H st r).bind _=some st' at he; simp [hs] at he
      | some s =>
        change (addRow B H st r).bind _=some st' at he
        simp only [hs,Option.bind_some] at he
        have hlocal:=addRow_sound B H st s pre r h hH hs
        have hw:=query_point st.tree pre t h.1 (by omega)
        have hbirth : BirthStep B t pre r := by
          refine ⟨rfl,hlocal.1.1,?_,?_⟩
          · simp [r,birthRow,hw]
          · simp [r,birthRow,hw,hlast]
        have ha : active (t+1) r=true := (active_iff _ _).2 (by have := hbirth.1; have := hbirth.2.1; omega)
        have hlast' : s.last=lastCredit 0 (snapshot B (t+1) (pre++[r])) := by
          rw [hlocal.2.2.1,recordLast_snoc,snapshot_last_snoc B (t+1) pre r ha]
        obtain ⟨rs,hlen,hvalid,hplan,hfinal⟩:=ih (t+1) s (pre++[r]) hlocal.2 hlast' he
        exact ⟨r::rs,by simp [hlen],⟨hlocal.1,hvalid⟩,⟨ht,hbirth,hplan⟩,
          by simpa [List.append_assoc] using hfinal⟩
    next ht => contradiction

theorem validRows_append (B H : Nat) (pre xs ys : List Row)
    (hx : validRows B H pre xs) (hy : validRows B H (pre++xs) ys) :
    validRows B H pre (xs++ys) := by
  induction xs generalizing pre with
  | nil => simpa using hy
  | cons r rs ih =>
    refine ⟨hx.1,ih (pre++[r]) hx.2 ?_⟩
    simpa [List.append_assoc] using hy

theorem initial_snapshot (B H : Nat) (pre rs : List Row)
    (hb : Born 0 rs) (hv : validRows B H pre rs) :
    rowsAt B 0 pre rs=rs.map (fun r=>(r.initial,r.credit)) := by
  induction rs generalizing pre with
  | nil => rfl
  | cons r rs ih =>
    have h0 := hb r (by simp)
    have ha : active 0 r=true := (active_iff _ _).2 (by have := hv.1.1; omega)
    have htail : Born 0 rs := fun r hr => hb r (by simp [hr])
    simp [rowsAt,ha,spent,ih (pre++[r]) htail hv.2]

theorem initial_credit (p : Nat) (rs : List Row) :
    lastCredit p (rs.map (fun r=>(r.initial,r.credit)))=recordLast p rs := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih => exact ih r.credit

/-- Complete checker. It never evaluates the full lifetime sequence, and
    takes O(number of records * log horizon) tree operations. -/
def check (d B H : Nat) (initial : List Row) (stops : List Nat) : Option (List Tag) := do
  let s ← checkRows B H (empty d) initial
  let s' ← checkBirths B H 0 s stops
  return s'.survivorsRev.reverse

/-- Soundness of the fast checker against the exact physical recurrence. -/
theorem check_sound (d B H : Nat) (initial : List Row) (stops : List Nat) (out : List Tag)
    (hB : 0<B) (hH : H≤2^d) (hlen : stops.length=H) (hb : Born 0 initial)
    (he : check d B H initial stops=some out) :
    physicalIterate B H (initial.map (fun r=>(r.initial,r.credit)))=out := by
  unfold check at he
  cases hi : checkRows B H (empty d) initial with
  | none => simp [hi] at he
  | some s =>
    simp only [hi,Option.bind_some] at he
    have hm := checkRows_sound B H (empty d) s [] initial (state_empty d B H) hH hi
    have hmodel : StateModel B H s initial := by simpa using hm.2
    have hinit : snapshot B 0 initial=initial.map (fun r=>(r.initial,r.credit)) := initial_snapshot B H [] initial hb hm.1
    have hlast : s.last=lastCredit 0 (snapshot B 0 initial) := by rw [hinit,initial_credit,hmodel.2.1]
    cases hf : checkBirths B H 0 s stops with
    | none => simp [hf] at he
    | some sf =>
      change (checkBirths B H 0 s stops).bind (fun s' => some s'.survivorsRev.reverse) = some out at he
      rw [hf] at he
      change some sf.survivorsRev.reverse = some out at he
      injection he with he
      obtain ⟨rs,hrlen,hvalid,hplan,hend⟩:=checkBirths_sound B H 0 s sf initial stops hmodel hH hlast hf
      have hv := validRows_append B H [] initial rs hm.1 (by simpa using hvalid)
      have hr:=interval_replay B H 0 initial rs hB hv hb hplan
      rw [hrlen,hlen,Nat.zero_add,hinit,←hend.2.2] at hr
      exact hr.trans he

#print axioms spent_query
#print axioms addRow_sound
#print axioms check_sound
end F421IntervalFast
