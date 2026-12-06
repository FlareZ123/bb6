import H013ControlMixedTail

namespace H013Separator

def NetView.kinds (v : NetView) : List FrameKind := v.tokens.map ExtendedToken.kind

def NetView.fresh (v : NetView) : Nat := reserveCapacity v.kinds (2^(v.width-1))

def NetView.budget (v : NetView) : Nat := min v.size v.fresh

theorem NetView.advance_kinds (v : NetView) (r : Nat) :
    (v.advance r).kinds=v.kinds := rfl

theorem NetView.advance_fresh (v : NetView) (r : Nat) :
    (v.advance r).fresh=v.fresh := rfl

theorem NetView.advance_budget (v : NetView) (r : Nat) :
    v.budget-r≤(v.advance r).budget := by
  unfold NetView.budget
  rw [NetView.advance_fresh]
  simp only [NetView.advance]
  omega

theorem NetView.push_kinds (v : NetView) (t : ExtendedToken) :
    (v.push t).kinds=t.kind::v.kinds := by
  cases t <;> simp [NetView.push,NetView.kinds,ExtendedToken.kind]
  all_goals by_cases h : v.size%2=0 <;> simp [h,ExtendedToken.kind]

theorem NetView.push_width (v : NetView) (t : ExtendedToken) :
    (v.push t).width=v.width := by
  cases t <;> rfl

theorem NetView.push_fresh (v : NetView) (t : ExtendedToken) :
    (v.push t).fresh=t.kind.reserve v.fresh := by
  unfold NetView.fresh
  rw [v.push_kinds,v.push_width]
  rfl

theorem NetView.push_size_ge (v : NetView) (t : ExtendedToken) :
    t.kind.reserve v.size≤(v.push t).size := by
  cases t <;> simp [NetView.push,ExtendedToken.kind,FrameKind.reserve]
  all_goals first | omega | exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem NetView.push_budget (v : NetView) (t : ExtendedToken) :
    t.kind.reserve v.budget≤(v.push t).budget := by
  have H := v.push_size_ge t
  unfold NetView.budget
  rw [v.push_fresh]
  exact Nat.le_min.mpr ⟨Nat.le_trans (t.kind.reserve_mono (Nat.min_le_left ..)) H,
    t.kind.reserve_mono (Nat.min_le_right ..)⟩

theorem NetView.fNext_kinds (v : NetView) (t : ExtendedToken) :
    (v.fNext t).kinds=t.kind::v.kinds := by
  by_cases h : t=.first
  · subst t
    rw [NetView.fNext,if_pos rfl,NetView.push_kinds,NetView.advance_kinds]
  · rw [NetView.fNext,if_neg h,NetView.push_kinds]

theorem NetView.fNext_width (v : NetView) (t : ExtendedToken) :
    (v.fNext t).width=v.width := by
  by_cases h : t=.first
  · subst t
    simp [NetView.fNext,NetView.push_width,NetView.advance]
  · simp [NetView.fNext,h,NetView.push_width]

theorem NetView.fNext_fresh (v : NetView) (t : ExtendedToken) :
    (v.fNext t).fresh=t.kind.reserve v.fresh := by
  unfold NetView.fresh
  rw [v.fNext_kinds,v.fNext_width]
  rfl

theorem NetView.fNext_budget (v : NetView) (t : ExtendedToken) :
    t.kind.reserve v.budget≤(v.fNext t).budget := by
  by_cases h : t=.first
  · subst t
    unfold NetView.budget
    rw [v.fNext_fresh]
    simp [NetView.fNext,NetView.advance,NetView.push,ExtendedToken.kind,FrameKind.reserve]
    omega
  · simpa [NetView.fNext,h] using v.push_budget t

theorem NetView.pad_size_lower (v : NetView) (n : Nat) :
    2^n*(2*v.size-1)≤(v.pad n).size := by
  cases h : v.tokens with
  | nil =>
    simp [NetView.pad,h,Nat.pow_succ]
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  | cons t ts =>
    cases t <;> simp [NetView.pad,h,Nat.pow_succ]
    all_goals first | (rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)) | exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem NetView.pad_fresh_lower (v : NetView) (n : Nat) (hw : 0<v.width) :
    2^n*(2*v.fresh-1)≤(v.pad n).fresh := by
  cases h : v.tokens with
  | nil =>
    simp [NetView.pad,h,NetView.fresh,NetView.kinds,reserveCapacity]
    rw [show v.width+n=(v.width-1)+(n+1) by omega,Nat.pow_add,Nat.pow_succ]
    rw [show 2^(v.width-1)*(2^n*2)=2^n*(2*2^(v.width-1)) by ac_rfl]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  | cons t ts =>
    cases t with
    | counter k =>
      simp [NetView.pad,h,NetView.fresh,NetView.kinds,reserveCapacity,ExtendedToken.kind,FrameKind.reserve,Nat.pow_add,Nat.pow_succ]
      rw [show 2^n*2*2^k*(reserveCapacity (ts.map ExtendedToken.kind) (2^(v.width-1))-1)=
        2^n*(2*(2^k*(reserveCapacity (ts.map ExtendedToken.kind) (2^(v.width-1))-1))) by ac_rfl]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    | sealed k =>
      simp [NetView.pad,h,NetView.fresh,NetView.kinds,reserveCapacity,ExtendedToken.kind,FrameKind.reserve,Nat.pow_add,Nat.pow_succ]
      rw [show 2^n*2*2^k*(reserveCapacity (ts.map ExtendedToken.kind) (2^(v.width-1))-1)=
        2^n*(2*(2^k*(reserveCapacity (ts.map ExtendedToken.kind) (2^(v.width-1))-1))) by ac_rfl]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    | first =>
      simp [NetView.pad,h,NetView.fresh,NetView.kinds,reserveCapacity,ExtendedToken.kind,FrameKind.reserve]
      exact Nat.mul_le_mul_left _ (by omega)
    | second =>
      simp [NetView.pad,h,NetView.fresh,NetView.kinds,reserveCapacity,ExtendedToken.kind,FrameKind.reserve]
      exact Nat.mul_le_mul_left _ (by omega)
    | pass =>
      simp [NetView.pad,h,NetView.fresh,NetView.kinds,reserveCapacity,ExtendedToken.kind,FrameKind.reserve,Nat.pow_succ]
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)

theorem NetView.pad_width (v : NetView) (n : Nat) :
    v.width≤(v.pad n).width := by
  cases h : v.tokens with
  | nil => simp [NetView.pad,h]; omega
  | cons t ts => cases t <;> simp [NetView.pad,h]

theorem NetView.pad_budget (v : NetView) (n : Nat) (hw : 0<v.width) :
    2^n*(2*v.budget-1)≤(v.pad n).budget := by
  have h1 := v.pad_size_lower n
  have h2 := v.pad_fresh_lower n hw
  unfold NetView.budget
  apply Nat.le_min.mpr
  constructor
  · apply Nat.le_trans _ h1
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.min_le_left ..)) _)
  · apply Nat.le_trans _ h2
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.min_le_right ..)) _)

/-- Credit only for the numerical guards and a stable terminal reserve.
Unlike the earlier source-level strict credit, this does not need
a local-capacity margin for dormant closure. -/
def RecoveryView.ledger (v : RecoveryView) (c : Nat) : Prop :=
  match v with
  | .stable q net =>
      0<net.width ∧ c≤net.budget ∧ ((q=.e ∨ q=.f2) → 2*c≤net.budget+1)
  | .dormant d =>
      0<d.localNet.width ∧ 0<d.tailNet.width ∧
      ∃ c0, c=reserveCapacity d.localNet.kinds c0 ∧ 2*c0≤d.activate.budget+1

theorem NetView.c0Next_width (v : NetView) (t : ExtendedToken) :
    v.width≤(v.c0Next t).width := by
  cases t <;> simp [NetView.c0Next,NetView.push_width,NetView.advance]
  · exact (v.advance 1).pad_width _
  · exact (v.advance 1).pad_width _

theorem NetView.c0Next_budget (v : NetView) (t : ExtendedToken) (hw : 0<v.width)
    (c : Nat) (hc : c≤v.budget) (hf : 0<t.kind.reserve c) :
    t.kind.reserve c≤(v.c0Next t).budget ∧
      ((t.c0Mode=.e ∨ t.c0Mode=.f2) → 2*(t.kind.reserve c)≤(v.c0Next t).budget+1) := by
  have hc2 := frame_reserve_pos_ge_two t.kind hf
  have ha : c-1≤(v.advance 1).budget := Nat.le_trans (Nat.sub_le_sub_right hc _) (v.advance_budget 1)
  cases t with
  | counter n =>
    simp [NetView.c0Next,ExtendedToken.c0Mode]
    unfold NetView.budget
    rw [NetView.push_fresh]
    simp [NetView.push,ExtendedToken.kind,FrameKind.reserve,NetView.advance_fresh]
    apply Nat.mul_le_mul_left
    exact Nat.le_min.mpr ⟨Nat.sub_le_sub_right (Nat.le_trans hc (Nat.min_le_left ..)) _,
      Nat.sub_le_sub_right (Nat.le_trans hc (Nat.min_le_right ..)) _⟩
  | second =>
    simp [NetView.c0Next,ExtendedToken.c0Mode]
    unfold NetView.budget
    rw [NetView.push_fresh]
    change c/2≤min ((v.size-1+1)/2) (v.fresh/2)
    unfold NetView.budget at hc
    omega
  | first =>
    simp [NetView.c0Next,ExtendedToken.c0Mode,ExtendedToken.kind,FrameKind.reserve]
    omega
  | sealed n =>
    simp [NetView.c0Next,ExtendedToken.c0Mode,ExtendedToken.kind,FrameKind.reserve]
    have h := (v.advance 1).pad_budget (n+1) (by exact hw)
    rw [Nat.pow_succ] at h
    apply Nat.le_trans _ h
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  | pass =>
    simp [NetView.c0Next,ExtendedToken.c0Mode,ExtendedToken.kind,FrameKind.reserve]
    have h := (v.advance 1).pad_budget 0 (by exact hw)
    simp at h
    omega

theorem DormantView.activate_budget_lower (d : DormantView) :
    (d.d.token d.localNet.width d.odd).kind.reserve
      (d.tailNet.budget-d.d.demand)≤d.activate.budget := by
  unfold DormantView.activate
  exact Nat.le_trans ((d.d.token d.localNet.width d.odd).kind.reserve_mono
    (d.tailNet.advance_budget d.d.demand)) ((d.tailNet.advance d.d.demand).push_budget _)

theorem DormantView.activate_width (d : DormantView) :
    d.activate.width=d.tailNet.width := by
  simp [DormantView.activate,NetView.push_width,NetView.advance]

theorem DormantView.tail_guard_of_positive (d : DormantView)
    (h : 0<d.activate.budget) : d.d.demand<d.tailNet.size := by
  by_cases hn : d.d.demand<d.tailNet.size
  · exact hn
  · exfalso
    have hz : d.tailNet.size-d.d.demand=0 := by omega
    have hs : d.activate.size=0 := by
      unfold DormantView.activate
      cases t : d.d.token d.localNet.width d.odd <;> simp [NetView.push,NetView.advance,hz]
    unfold NetView.budget at h
    simp [hs] at h

theorem eView_ledger (v : NetView) (t : ExtendedToken) (c : Nat)
    (hw : 0<v.width) (hc : 2*c≤v.budget+1) (hf : 0<t.kind.reserve c) :
    (eView t v).ledger (t.kind.reserve c) := by
  have h2 := frame_reserve_pos_ge_two t.kind hf
  cases t with
  | counter n =>
    let d : DormantView := ⟨⟨[],2^(n+2-1),n+2⟩,.bare,false,v⟩
    change 0<d.localNet.width ∧ 0<d.tailNet.width ∧ ∃ c0,
      (ExtendedToken.counter n).kind.reserve c=reserveCapacity d.localNet.kinds c0 ∧
      2*c0≤d.activate.budget+1
    refine ⟨by simp [d],hw,_,rfl,?_⟩
    have H := d.activate_budget_lower
    simp [d,ActivationKind.token,ActivationKind.demand,ExtendedToken.kind,FrameKind.reserve,Nat.pow_succ] at H ⊢
    rw [Nat.mul_assoc] at H
    have hm := Nat.mul_le_mul_left (2^n) (show 2*(c-1)≤2*(v.budget-1-1) by omega)
    rw [show 2^n*(2*(c-1))=2*(2^n*(c-1)) by ac_rfl] at hm
    omega
  | sealed n =>
    let d : DormantView := ⟨⟨[],2^(n+1-1),n+1⟩,.one,false,v⟩
    change 0<d.localNet.width ∧ 0<d.tailNet.width ∧ ∃ c0,
      (ExtendedToken.sealed n).kind.reserve c=reserveCapacity d.localNet.kinds c0 ∧
      2*c0≤d.activate.budget+1
    refine ⟨by simp [d],hw,_,rfl,?_⟩
    have H := d.activate_budget_lower
    simp [d,ActivationKind.token,ActivationKind.demand,ExtendedToken.kind,FrameKind.reserve,Nat.pow_succ] at H ⊢
    rw [Nat.mul_assoc] at H
    have hm := Nat.mul_le_mul_left (2^n) (show 2*(c-1)≤2*(v.budget-1-1) by omega)
    rw [show 2^n*(2*(c-1))=2*(2^n*(c-1)) by ac_rfl] at hm
    omega
  | first =>
    let d : DormantView := ⟨⟨[],1,1⟩,.bare,true,v⟩
    change 0<d.localNet.width ∧ 0<d.tailNet.width ∧ ∃ c0,
      (ExtendedToken.first).kind.reserve c=reserveCapacity d.localNet.kinds c0 ∧
      2*c0≤d.activate.budget+1
    refine ⟨by simp [d],hw,_,rfl,?_⟩
    have H := d.activate_budget_lower
    simp [d,ActivationKind.token,ActivationKind.demand,ExtendedToken.kind,FrameKind.reserve] at H ⊢
    omega
  | second =>
    let d : DormantView := ⟨⟨[],1,1⟩,.bare,false,v⟩
    change 0<d.localNet.width ∧ 0<d.tailNet.width ∧ ∃ c0,
      (ExtendedToken.second).kind.reserve c=reserveCapacity d.localNet.kinds c0 ∧
      2*c0≤d.activate.budget+1
    refine ⟨by simp [d],hw,_,rfl,?_⟩
    have H := d.activate_budget_lower
    simp [d,ActivationKind.token,ActivationKind.demand,ExtendedToken.kind,FrameKind.reserve] at H ⊢
    omega
  | pass =>
    let d : DormantView := ⟨⟨[],1,1⟩,.one,true,v⟩
    change 0<d.localNet.width ∧ 0<d.tailNet.width ∧ ∃ c0,
      ExtendedToken.pass.kind.reserve c=reserveCapacity d.localNet.kinds c0 ∧
      2*c0≤d.activate.budget+1
    refine ⟨by simp [d],hw,_,rfl,?_⟩
    have H := d.activate_budget_lower
    simp [d,ActivationKind.token,ActivationKind.demand,ExtendedToken.kind,FrameKind.reserve] at H ⊢
    omega

theorem f2Seal_ledger (v : NetView) (n c : Nat)
    (hw : 0<v.width) (hc : 2*c≤v.budget+1) (hf : 0<(FrameKind.sealed n).reserve c) :
    (initialDormant .two (n+1) false v).ledger ((FrameKind.sealed n).reserve c) := by
  let d : DormantView := ⟨⟨[],2^(n+1-1),n+1⟩,.two,false,v⟩
  have h2 := frame_reserve_pos_ge_two (.sealed n) hf
  change 0<d.localNet.width ∧ 0<d.tailNet.width ∧ ∃ c0,
    (FrameKind.sealed n).reserve c=reserveCapacity d.localNet.kinds c0 ∧
    2*c0≤d.activate.budget+1
  refine ⟨by simp [d],hw,_,rfl,?_⟩
  have H := d.activate_budget_lower
  simp [d,ActivationKind.token,ActivationKind.demand,ExtendedToken.kind,FrameKind.reserve,Nat.pow_succ] at H ⊢
  rw [Nat.mul_assoc] at H
  have hm := Nat.mul_le_mul_left (2^n) (show 2*(c-1)≤2*(v.budget-1) by omega)
  rw [show 2^n*(2*(c-1))=2*(2^n*(c-1)) by ac_rfl] at hm
  omega

theorem f2Pass_ledger (v : NetView) (c : Nat)
    (hw : 0<v.width) (hc : 2*c≤v.budget+1) (hf : 0<FrameKind.pass.reserve c) :
    (initialDormant .two 1 true v).ledger (FrameKind.pass.reserve c) := by
  let d : DormantView := ⟨⟨[],1,1⟩,.two,true,v⟩
  change 0<d.localNet.width ∧ 0<d.tailNet.width ∧ ∃ c0,
    FrameKind.pass.reserve c=reserveCapacity d.localNet.kinds c0 ∧
    2*c0≤d.activate.budget+1
  refine ⟨by simp [d],hw,_,rfl,?_⟩
  have H := d.activate_budget_lower
  simp [d,ActivationKind.token,ActivationKind.demand,ExtendedToken.kind,FrameKind.reserve] at H ⊢
  omega

theorem reserveCapacity_input_pos (ks : List FrameKind) (s : Nat)
    (h : 0<reserveCapacity ks s) : 0<s := by
  by_cases hs : s=0
  · simp [hs,reserveCapacity_zero] at h
  · omega

theorem tokenReserve_input_pos (ts : List ExtendedToken) (s : Nat)
    (h : 0<tokenReserve ts s) : 0<s :=
  reserveCapacity_input_pos _ _ h

theorem tokenReserve_reverse_kinds (ts : List ExtendedToken) (s : Nat) :
    tokenReserve ts.reverse s=reserveCapacity (ts.map ExtendedToken.kind) s := by
  simp [tokenReserve,List.map_reverse]

theorem recoveryViewStep_ledger (v : RecoveryView) (t : ExtendedToken)
    (ts : List ExtendedToken) (c : Nat) (hc : v.ledger c)
    (hf : 0<tokenReserve (t::ts) c) :
    ∃ u us c', recoveryViewStep v (t::ts)=some (u,us) ∧ u.ledger c' ∧
      tokenReserve (t::ts) c=tokenReserve us c' := by
  have hp : 0<t.kind.reserve c := tokenReserve_input_pos _ _ (by rwa [← tokenReserve_cons])
  have h2 := frame_reserve_pos_ge_two t.kind hp
  cases v with
  | stable q net =>
    obtain ⟨hw,hb,hstrong⟩ := hc
    have hs : c≤net.size := Nat.le_trans hb (Nat.min_le_left ..)
    cases q with
    | c0 =>
      have hfit : 1<net.size := by omega
      obtain ⟨hr,hm⟩ := net.c0Next_budget t hw c hb hp
      refine ⟨.stable t.c0Mode (net.c0Next t),ts,t.kind.reserve c,by simp [recoveryViewStep,hfit],?_,tokenReserve_cons ..⟩
      exact ⟨Nat.lt_of_lt_of_le hw (net.c0Next_width t),hr,hm⟩
    | f =>
      have hfit : ¬ (t=.first ∧ net.size≤1) := by omega
      refine ⟨.stable .f (net.fNext t),ts,t.kind.reserve c,by simp [recoveryViewStep,hfit],?_,tokenReserve_cons ..⟩
      exact ⟨by rwa [NetView.fNext_width],Nat.le_trans (t.kind.reserve_mono hb) (net.fNext_budget t),by simp⟩
    | e =>
      exact ⟨eView t net,ts,t.kind.reserve c,rfl,eView_ledger net t c hw (hstrong (Or.inl rfl)) hp,tokenReserve_cons ..⟩
    | f2 =>
      have H := hstrong (Or.inr rfl)
      cases t with
      | counter n =>
        refine ⟨_,ts,(ExtendedToken.counter n).kind.reserve c,rfl,?_,tokenReserve_cons ..⟩
        change 0<(net.push (.sealed (n+1))).width ∧
          (ExtendedToken.counter n).kind.reserve c≤(net.push (.sealed (n+1))).budget ∧
          ((RecoveryMode.f=.e ∨ RecoveryMode.f=.f2) → _)
        refine ⟨by rwa [NetView.push_width],?_,by simp⟩
        apply Nat.le_trans _ (net.push_budget (.sealed (n+1)))
        simp [ExtendedToken.kind,FrameKind.reserve,Nat.pow_succ]
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      | first =>
        refine ⟨_,ts,ExtendedToken.first.kind.reserve c,rfl,?_,tokenReserve_cons ..⟩
        change 0<(net.push .pass).width ∧ ExtendedToken.first.kind.reserve c≤(net.push .pass).budget ∧
          ((RecoveryMode.f=.e ∨ RecoveryMode.f=.f2) → _)
        refine ⟨by rwa [NetView.push_width],?_,by simp⟩
        apply Nat.le_trans _ (net.push_budget .pass)
        simp [ExtendedToken.kind,FrameKind.reserve]
        omega
      | second =>
        refine ⟨_,ts,ExtendedToken.second.kind.reserve c,rfl,?_,tokenReserve_cons ..⟩
        change 0<(net.push (.sealed 0)).width ∧ ExtendedToken.second.kind.reserve c≤(net.push (.sealed 0)).budget ∧
          ((RecoveryMode.f=.e ∨ RecoveryMode.f=.f2) → _)
        refine ⟨by rwa [NetView.push_width],?_,by simp⟩
        apply Nat.le_trans _ (net.push_budget (.sealed 0))
        simp [ExtendedToken.kind,FrameKind.reserve]
        omega
      | sealed n =>
        exact ⟨initialDormant .two (n+1) false net,ts,_,rfl,
          f2Seal_ledger net n c hw H hp,tokenReserve_cons ..⟩
      | pass =>
        exact ⟨initialDormant .two 1 true net,ts,_,rfl,
          f2Pass_ledger net c hw H hp,tokenReserve_cons ..⟩
  | dormant d =>
    obtain ⟨hw,ht,c0,hc0,hb⟩ := hc
    by_cases h : t=.first ∧ d.localNet.size≤1
    · obtain ⟨rfl,hsmall⟩ := h
      have h0 := reserveCapacity_input_pos _ _ (by rw [← hc0]; omega : 0<reserveCapacity d.localNet.kinds c0)
      have hd : d.d.demand<d.tailNet.size := d.tail_guard_of_positive (by omega)
      refine ⟨.stable d.frontier d.activate,d.localNet.tokens.reverse++(.second::ts),c0,
        by simp [recoveryViewStep,hsmall,hd],?_,?_⟩
      · exact ⟨by rwa [DormantView.activate_width],by omega,fun _ => hb⟩
      · rw [tokenReserve_cons,tokenReserve_append,tokenReserve_cons,tokenReserve_reverse_kinds]
        rw [← show c=reserveCapacity (d.localNet.tokens.map ExtendedToken.kind) c0 from hc0]
        rfl
    · refine ⟨.dormant {d with localNet:=d.localNet.fNext t},ts,t.kind.reserve c,
        by simp [recoveryViewStep,h],?_,tokenReserve_cons ..⟩
      refine ⟨by rwa [NetView.fNext_width],ht,c0,?_,?_⟩
      · rw [NetView.fNext_kinds,hc0]
        rfl
      · simpa [DormantView.activate,NetView.fNext_width] using hb

theorem finishRecovery_ledger (v : RecoveryView) (ts : List ExtendedToken)
    (c : Nat) (hc : v.ledger c) (hf : 0<tokenReserve ts c) :
    ∃ u, finishRecovery v ts=some u ∧ u.ledger (tokenReserve ts c) := by
  cases ts with
  | nil => exact ⟨v,finishRecovery_nil _,hc⟩
  | cons t ts =>
    obtain ⟨u,us,c',hstep,hc',heq⟩ := recoveryViewStep_ledger v t ts c hc hf
    obtain ⟨w,hw,hcr⟩ := finishRecovery_ledger u us c' hc' (heq ▸ hf)
    refine ⟨w,?_,heq.symm ▸ hcr⟩
    rw [finishRecovery_step hstep,hw]
termination_by v.workFuel ts
decreasing_by
  subst_vars
  exact recoveryViewStep_fuel hstep

#print axioms recoveryViewStep_ledger
#print axioms finishRecovery_ledger
#print axioms NetView.pad_budget
#print axioms NetView.fNext_budget
end H013Separator
