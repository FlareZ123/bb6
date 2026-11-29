/- Primitive-step and tape-word bounds for the pinned transducer. -/

private def clockPending : St → Nat | .t1 => 1 | _ => 0
private def clockDSize : DOut → Nat
  | .dturn w v => w.length+v.length
  | .dhalt => 0
  | .dovf v => v.length+1

private theorem clockDscanSize (w : List L2) : ∀ s v,
    clockDSize (dscan s w v) ≤ w.length+v.length+clockPending s+1 := by
  induction w with
  | nil => intro s v; cases s <;> simp [dscan, clockDSize, clockPending] <;> omega
  | cons x w ih =>
    intro s v
    cases x <;> cases s
    · have h := ih .t0 (.b::v)
      simp only [dscan, clockPending, List.length_cons] at h ⊢
      omega
    · simp [dscan,clockDSize,clockPending]; omega
    · have h := ih .t2 (.a::v)
      simp only [dscan, clockPending, List.length_cons] at h ⊢
      omega
    · have h := ih .t1 v
      simp only [dscan, clockPending, List.length_cons] at h ⊢
      omega
    · have h := ih .t2 (.c::.a::v)
      simp only [dscan, clockPending, List.length_cons] at h ⊢
      omega
    · have h := ih .t0 (.b::v)
      simp only [dscan, clockPending, List.length_cons] at h ⊢
      omega

private theorem clockOscanSize (v : List P3) : ∀ carry acc u,
    oscan carry v acc = some u → u.length = v.length+acc.length := by
  induction v with
  | nil =>
    intro carry acc u h
    rcases fin2_cases carry with rfl | rfl
    · simp [oscan] at h; subst u; simp
    · simp [oscan] at h
  | cons x v ih =>
    intro carry acc u h
    simp only [oscan] at h
    cases hs : aletter carry (lcP x) with
    | none => simp [hs] at h
    | some y =>
      simp only [hs] at h
      have hlen := ih (rcP x) (y::acc) u h
      simp only [List.length_cons] at hlen ⊢
      omega

private def CDGood (k : Nat) (c : Cfg (Fin 2) (Fin 6)) (o : DOut)
    (r : ListBlank (Fin 2)) : Prop :=
  match o with
  | .dturn w v => CReach tm k c (cfgR (some 0) (encL w) (encR v r))
  | .dhalt => CHalt tm k c
  | .dovf v => CReach tm k c (cfgL (some 2) default (encR v r))

private theorem cdGood_weaken {a b : Nat} {c : Cfg (Fin 2) (Fin 6)}
    {o : DOut} {r : ListBlank (Fin 2)} (h : CDGood a c o r) (hab : a ≤ b) :
    CDGood b c o r := by
  cases o with
  | dturn w v => exact cReach_weaken h hab
  | dhalt => exact cHalt_weaken h hab
  | dovf v => exact cReach_weaken h hab

private theorem cdGood_join {a b : Nat} {c d : Cfg (Fin 2) (Fin 6)}
    {o : DOut} {r : ListBlank (Fin 2)} (h₁ : CReach tm a c d) (h₂ : CDGood b d o r) :
    CDGood (a+b) c o r := by
  cases o with
  | dturn w v => exact cReach_trans h₁ h₂
  | dhalt => exact cHalt_trans h₁ h₂
  | dovf v => exact cReach_trans h₁ h₂

private theorem clockDscan (w : List L2) : ∀ s v r,
    CDGood (11*(w.length+1)) (dconf s w v r) (dscan s w v) r := by
  induction w with
  | nil =>
    intro s v r
    cases s with
    | t0 => exact cReach_weaken (clock_rule_D_grow (encR v r)) (by decide)
    | t1 => exact cHalt_weaken (clock_rule_D_halt (encR v r)) (by decide)
    | t2 => exact cReach_weaken (cReach_refl tm _) (by decide)
  | cons x w ih =>
    intro s v r
    cases x <;> cases s
    · exact cdGood_weaken (cdGood_join (clock_rule_D_a (encL w) (encR v r)) (ih .t0 (.b::v) r)) (by simp only [List.length_cons]; omega)
    · exact cReach_weaken (clock_rule_D_ab (encL w) (encR v r)) (by simp only [List.length_cons]; omega)
    · exact cdGood_weaken (cdGood_join (clock_rule_C_a (encL w) (encR v r)) (ih .t2 (.a::v) r)) (by simp only [List.length_cons]; omega)
    · exact cdGood_weaken (ih .t1 v r) (by simp only [List.length_cons]; omega)
    · exact cdGood_weaken (cdGood_join (clock_rule_D_bb (encL w) (encR v r)) (ih .t2 (.c::.a::v) r)) (by simp only [List.length_cons]; omega)
    · exact cdGood_weaken (cdGood_join (clock_rule_C_b (encL w) (encR v r)) (ih .t0 (.b::v) r)) (by simp only [List.length_cons]; omega)

private theorem clockApass (v : List P3) :
    ∀ w r, CReach tm (6*v.length) (cfgR (some 0) (encL w) (encR v r))
      (cfgR (some 0) (encL (List.reverseAux (v.map sig) w)) r) := by
  induction v with
  | nil => intro w r; exact cReach_refl tm _
  | cons x v ih =>
    intro w r
    cases x
    · exact cReach_weaken (cReach_trans (clock_rule_A_a (encL w) (encR v r)) (ih (.b::w) r)) (by simp only [List.length_cons]; omega)
    · exact cReach_weaken (cReach_trans (clock_rule_A_b (encL w) (encR v r)) (ih (.a::w) r)) (by simp only [List.length_cons]; omega)
    · exact cReach_weaken (cReach_trans (clock_rule_A_c (encL w) (encR v r)) (ih (.b::w) r)) (by simp only [List.length_cons]; omega)
