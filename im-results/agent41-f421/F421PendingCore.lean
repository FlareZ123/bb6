import F421Pending

set_option linter.unusedSimpArgs false

namespace F421PendingCore
open F421PhysicalLedger F421IntervalCertificate F421IntervalTree F421IntervalFast F421Pending

/-- Older rows' future presence is the permanent count plus pending deaths. -/
structure Core where
  base : Nat
  pending : List Nat
  deriving DecidableEq, Repr

structure Event where
  count : Nat
  base : Nat
  rem : Nat
  deriving DecidableEq, Repr

def Model (H t : Nat) (s : Core) (pre : List Row) : Prop :=
  s.pending.Pairwise (·≤·) ∧ (∀ x∈s.pending,t<x ∧ x≤H) ∧
  (∀ u,t≤u → u≤H → activeCount u pre=s.base+alive u s.pending)

theorem model_count (H t : Nat) (s : Core) (pre : List Row)
    (h : Model H t s pre) (ht : t≤H) : activeCount t pre=s.base+s.pending.length := by
  rw [h.2.2 t (by omega) ht,alive_all t s.pending (fun x hx=>(h.2.1 x hx).1)]

def modelEmpty : Core := ⟨0,[]⟩

theorem model_empty (H t : Nat) : Model H t modelEmpty [] := by
  simp [Model,modelEmpty,activeCount,alive]

theorem model_append (H t : Nat) (s : Core) (pre : List Row) (r : Row)
    (h : Model H t s pre) (hb : r.birth≤t) (hs : t<r.stop) (hH : r.stop≤H+1) :
    Model H t (if r.stop≤H then ⟨s.base,insertStop r.stop s.pending⟩ else ⟨s.base+1,s.pending⟩) (pre++[r]) := by
  by_cases hd : r.stop≤H
  · simp only [ite_eq_left hd,Model]
    refine ⟨insert_sorted _ _ h.1,?_,?_⟩
    · intro x hx
      rcases (insert_mem _ _ _).1 hx with hx|hx
      · subst x; exact ⟨hs,hd⟩
      · exact h.2.1 x hx
    · intro u hu huH
      rw [activeCount_snoc,h.2.2 u hu huH,insert_alive]
      by_cases hx : u<r.stop
      · have ha : active u r=true := (active_iff _ _).2 ⟨by omega,hx⟩
        simp [ha,hx,Nat.add_assoc]
      · have ha : active u r=false := (inactive_iff _ _).2 (by omega)
        simp [ha,hx]
  · simp only [ite_eq_right hd,Model]
    refine ⟨h.1,h.2.1,?_⟩
    intro u hu huH
    have ha : active u r=true := (active_iff _ _).2 (by omega)
    rw [activeCount_snoc,h.2.2 u hu huH,ha]
    simp only [ite_true]
    omega

theorem model_expire (H t u : Nat) (s : Core) (pre : List Row)
    (h : Model H t s pre) (hu : t≤u) : Model H u ⟨s.base,expire u s.pending⟩ pre := by
  refine ⟨expire_sorted u _ h.1,?_,?_⟩
  · intro x hx
    exact ⟨expire_future u _ x hx,(h.2.1 x (List.mem_filter.mp hx).1).2⟩
  · intro v hv hvH
    rw [alive_expire u v _ hv]
    exact h.2.2 v (by omega) hvH

/-- Clip a sum to precisely the interval in which a row exists. -/
theorem clipped_interval (f : Nat→Nat) (a b T : Nat) (ha : a≤min b T) :
    sumN (clip a b f) 0 T=sumN f a (min b T-a) := by
  let e:=min b T
  have he : e≤T := Nat.min_le_right _ _
  change sumN (clip a b f) 0 T=sumN f a (e-a)
  have hz : sumN (clip a b f) (0+e) (T-e)=sumN (fun _=>0) (0+e) (T-e) := by
    apply sumN_congr
    intro u hu huT
    simp [clip,show ¬(a≤u ∧ u<b) by dsimp [e] at *; omega]
  have hzero : sumN (clip a b f) 0 a=sumN (fun _=>0) 0 a := by
    apply sumN_congr
    intro u _ hu
    simp [clip,show ¬(a≤u ∧ u<b) by omega]
  calc
    _=sumN (clip a b f) 0 e+sumN (clip a b f) (0+e) (T-e) := by
      exact (congrArg (sumN (clip a b f) 0) (show T=e+(T-e) by omega)).trans (sumN_add _ _ _ _)
    _=sumN (clip a b f) 0 e := by rw [hz,sumN_const,Nat.zero_mul,Nat.add_zero]
    _=sumN (clip a b f) 0 a+sumN (clip a b f) (0+a) (e-a) := by
      exact (congrArg (sumN (clip a b f) 0) (show e=a+(e-a) by omega)).trans (sumN_add _ _ _ _)
    _=sumN (clip a b f) a (e-a) := by simp only [hzero,sumN_const,Nat.zero_mul,Nat.zero_add]
    _=sumN f a (e-a) := by
      apply sumN_congr
      intro u hu huE
      simp [clip,show a≤u ∧ u<b by dsimp [e] at *; omega]

theorem spent_model (B H t T : Nat) (s : Core) (pre : List Row) (r : Row)
    (h : Model H t s pre) (hb : r.birth=t) (ht : t≤min r.stop T) (hT : T≤H) :
    spent B pre r T=(2*B*2^s.base)*gapCost t (min r.stop T) s.pending := by
  rw [spent_sum,hb,clipped_interval _ _ _ _ ht]
  have hsum : sumN (fun u=>2^activeCount u pre) t (min r.stop T-t) =
      sumN (fun u=>2^alive u s.pending*2^s.base) t (min r.stop T-t) := by
    apply sumN_congr
    intro u hu hu'
    rw [h.2.2 u hu (by omega),Nat.pow_add,Nat.mul_comm]
  rw [hsum,sumN_mul,←gapCost_correct t _ s.pending h.1 (fun x hx=>Nat.le_of_lt (h.2.1 x hx).1) ht]
  ac_rfl

/-- The only numerical tests are relative to the permanent-population factor.
    A 32750-cycle certificate never needs to put the enormous total physical
    mass or Q credit into a decision state. -/
def step (H _B t : Nat) (s : Core) (stop : Nat) : Option (Core × Event) :=
  if t<H ∧ t+1<stop ∧ stop≤H+1 then
    let es:=expire (t+1) s.pending
    let n:=s.pending.length
    let initial:=2^(n+1)
    let cost:=gapCost (t+1) (min stop H) es
    let cnt:=s.base+n
    if stop≤H then
      if cost=initial then some (⟨s.base,insertStop stop es⟩,⟨cnt,s.base,0⟩) else none
    else
      if cost<initial then some (⟨s.base+1,es⟩,⟨cnt,s.base,initial-cost⟩) else none
  else none

/-- A birth event specifies an exponent for cumulative Q-credit, and a
    factored residual P coordinate. Dead events carry zero remainder. -/
def eventCredit (last : Nat) (e : Event) := last+(16*2^e.count-1)
def eventP (B : Nat) (e : Event) := (2*B*2^e.base)*e.rem

def birthFrom (B t stop last : Nat) (e : Event) : Row :=
  ⟨t+1,stop,4*B*2^e.count,eventCredit last e⟩

theorem step_sound (H B t : Nat) (s s' : Core) (stop : Nat) (e : Event) (pre : List Row)
    (hB : 0<B) (h : Model H t s pre)
    (he : step H B t s stop=some (s',e)) :
    let r:=birthFrom B t stop (lastCredit 0 (snapshot B t pre)) e
    t<H ∧ Valid B H pre r ∧ BirthStep B t pre r ∧ Model H (t+1) s' (pre++[r]) ∧
    (if active H r then [(r.initial-spent B pre r H,r.credit)] else []) =
    (if e.rem=0 then [] else [(eventP B e,r.credit)]) := by
  unfold step at he
  split at he
  next hg =>
    let es:=expire (t+1) s.pending
    let n:=s.pending.length
    let init:=2^(n+1)
    let cost:=gapCost (t+1) (min stop H) es
    let cnt:=s.base+n
    have hc : activeCount t pre=cnt := model_count H t s pre h (by omega)
    have hm := model_expire H t (t+1) s pre h (by omega)
    have hscale : 4*B*2^cnt=(2*B*2^s.base)*init := by
      dsimp [cnt,init]
      rw [Nat.pow_add,Nat.pow_succ,show 4=2*2 by decide]
      ac_rfl
    by_cases hd : stop≤H
    · simp only [ite_eq_left hd] at he
      split at he
      next hcost =>
        change cost=init at hcost
        cases he
        let r:=birthFrom B t stop (lastCredit 0 (snapshot B t pre)) ⟨cnt,s.base,0⟩
        change t<H ∧ Valid B H pre r ∧ BirthStep B t pre r ∧ Model H (t+1) ⟨s.base,insertStop stop es⟩ (pre++[r]) ∧ _
        have hs : spent B pre r stop=(2*B*2^s.base)*cost := by
          have hh:=spent_model B H (t+1) stop ⟨s.base,es⟩ pre r hm rfl (by dsimp [r,birthFrom]; omega) hd
          simpa [r,birthFrom,Nat.min_eq_left hd,cost] using hh
        have hsp : spent B pre r r.stop=r.initial := by
          change spent B pre r stop=4*B*2^cnt
          rw [hs,hcost,←hscale]
        refine ⟨hg.1,⟨hg.2.1,hg.2.2,by simpa [r,birthFrom,hd] using hsp⟩,?_,?_,?_⟩
        · exact ⟨rfl,hg.2.1,by simp [r,birthFrom,hc],by simp [r,birthFrom,eventCredit,hc]⟩
        · have hh:=model_append H (t+1) ⟨s.base,es⟩ pre r hm (by exact Nat.le_refl _) hg.2.1 hg.2.2
          simpa [r,birthFrom,hd] using hh
        · have ha : active H r=false := (inactive_iff _ _).2 (by dsimp [r,birthFrom]; omega)
          change (if active H r then _ else []) = []
          simp [ha]
      next hn => contradiction
    · simp only [ite_eq_right hd] at he
      split at he
      next hcost =>
        change cost<init at hcost
        cases he
        let r:=birthFrom B t stop (lastCredit 0 (snapshot B t pre)) ⟨cnt,s.base,init-cost⟩
        change t<H ∧ Valid B H pre r ∧ BirthStep B t pre r ∧ Model H (t+1) ⟨s.base+1,es⟩ (pre++[r]) ∧ _
        have hs : spent B pre r H=(2*B*2^s.base)*cost := by
          exact spent_model B H (t+1) H ⟨s.base,es⟩ pre r hm rfl (by dsimp [r,birthFrom]; omega) (by omega)
        have hi : r.initial=(2*B*2^s.base)*init := hscale
        have hsp : spent B pre r H<r.initial := by
          rw [hs,hi]
          exact Nat.mul_lt_mul_of_pos_left hcost (Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))
        refine ⟨hg.1,⟨hg.2.1,hg.2.2,by simpa [r,birthFrom,hd] using hsp⟩,?_,?_,?_⟩
        · exact ⟨rfl,hg.2.1,by simp [r,birthFrom,hc],by simp [r,birthFrom,eventCredit,hc]⟩
        · have hh:=model_append H (t+1) ⟨s.base,es⟩ pre r hm (by exact Nat.le_refl _) hg.2.1 hg.2.2
          simpa [r,birthFrom,hd] using hh
        · have ha : active H r=true := (active_iff _ _).2 (by dsimp [r,birthFrom]; omega)
          have hn : init-cost≠0 := by omega
          change (if active H r then [(r.initial-spent B pre r H,r.credit)] else []) =
            (if init-cost=0 then [] else [(eventP B ⟨cnt,s.base,init-cost⟩,r.credit)])
          simp only [ha,ite_true,hn,ite_eq_right,eventP,Event.base,Event.rem]
          rw [hi,hs,Nat.mul_sub]
          rfl
      next hn => contradiction
  next hn => contradiction

#print axioms step_sound
end F421PendingCore
