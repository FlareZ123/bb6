/- Counted RunWin adapters for the exact group-247 source.
   Appended within the upstream machine namespace. -/
private def CReach (M : Machine (Fin 2) (Fin 6)) (k : Nat)
    (c d : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ n, n ≤ k ∧ ReachesIn M n c d

private def CHalt (M : Machine (Fin 2) (Fin 6)) (k : Nat)
    (c : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ d, CReach M k c d ∧ (step M d).isNone

private theorem cReach_weaken {M : Machine (Fin 2) (Fin 6)} {a b : Nat}
    {c d : Cfg (Fin 2) (Fin 6)} (hr : CReach M a c d) (hab : a ≤ b) :
    CReach M b c d := by
  obtain ⟨n, hn, h⟩ := hr
  exact ⟨n, Nat.le_trans hn hab, h⟩

private theorem cReach_trans {M : Machine (Fin 2) (Fin 6)} {a b : Nat}
    {c d e : Cfg (Fin 2) (Fin 6)} (h₁ : CReach M a c d) (h₂ : CReach M b d e) :
    CReach M (a+b) c e := by
  obtain ⟨n,hn,hr⟩ := h₁
  obtain ⟨m,hm,hs⟩ := h₂
  exact ⟨n+m, Nat.add_le_add hn hm, ReachesIn.trans hr hs⟩

private theorem cReach_refl (M : Machine (Fin 2) (Fin 6)) (c : Cfg (Fin 2) (Fin 6)) :
    CReach M 0 c c := ⟨0, Nat.le_refl _, ReachesIn.zero M c⟩

private theorem cHalt_weaken {M : Machine (Fin 2) (Fin 6)} {a b : Nat}
    {c : Cfg (Fin 2) (Fin 6)} (hr : CHalt M a c) (hab : a ≤ b) :
    CHalt M b c := by
  obtain ⟨d,hr,hh⟩ := hr
  exact ⟨d,cReach_weaken hr hab,hh⟩

private theorem cHalt_trans {M : Machine (Fin 2) (Fin 6)} {a b : Nat}
    {c d : Cfg (Fin 2) (Fin 6)} (hr : CReach M a c d) (hh : CHalt M b d) :
    CHalt M (a+b) c := by
  obtain ⟨e,hs,hh⟩ := hh
  exact ⟨e,cReach_trans hr hs,hh⟩

private theorem clock_symRun_open_star_of_eq (Lt Rt : ListBlank (Fin 2)) (M : Machine (Fin 2) (Fin 6))
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (s₁ s₂ : SymCfg (Fin 2) (Fin 6)) (n : Nat)
    (h₁ : c₁ = s₁.eval Lt Rt) (h₂ : s₂.eval Lt Rt = c₂)
    (h : symRun false false M s₁ n = some s₂) :
    CReach M n c₁ c₂ := by
  rw [h₁,←h₂]
  exact ⟨n,Nat.le_refl _,symRun_multiStep false false M Lt Rt (by simp) (by simp) n s₁ s₂ h⟩

private theorem clock_symRun_blankL_star_of_eq (Rt : ListBlank (Fin 2)) (M : Machine (Fin 2) (Fin 6))
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (s₁ s₂ : SymCfg (Fin 2) (Fin 6)) (n : Nat)
    (h₁ : c₁ = s₁.eval default Rt) (h₂ : s₂.eval default Rt = c₂)
    (h : symRun true false M s₁ n = some s₂) :
    CReach M n c₁ c₂ := by
  rw [h₁,←h₂]
  exact ⟨n,Nat.le_refl _,symRun_multiStep true false M default Rt (by simp) (by simp) n s₁ s₂ h⟩

private theorem clock_symRun_blankR_star_of_eq (Lt : ListBlank (Fin 2)) (M : Machine (Fin 2) (Fin 6))
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (s₁ s₂ : SymCfg (Fin 2) (Fin 6)) (n : Nat)
    (h₁ : c₁ = s₁.eval Lt default) (h₂ : s₂.eval Lt default = c₂)
    (h : symRun false true M s₁ n = some s₂) :
    CReach M n c₁ c₂ := by
  rw [h₁,←h₂]
  exact ⟨n,Nat.le_refl _,symRun_multiStep false true M Lt default (by simp) (by simp) n s₁ s₂ h⟩

private theorem clock_symRun_blank_star_of_eq (M : Machine (Fin 2) (Fin 6))
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (s₁ s₂ : SymCfg (Fin 2) (Fin 6)) (n : Nat)
    (h₁ : c₁ = s₁.eval default default) (h₂ : s₂.eval default default = c₂)
    (h : symRun true true M s₁ n = some s₂) :
    CReach M n c₁ c₂ := by
  rw [h₁,←h₂]
  exact ⟨n,Nat.le_refl _,symRun_multiStep true true M default default (by simp) (by simp) n s₁ s₂ h⟩

private theorem clock_symRun_blankR_plus_of_eq (Lt : ListBlank (Fin 2)) (M : Machine (Fin 2) (Fin 6))
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (s₁ s₂ : SymCfg (Fin 2) (Fin 6)) (n : Nat)
    (h₁ : c₁ = s₁.eval Lt default) (h₂ : s₂.eval Lt default = c₂)
    (h : symRun false true M s₁ (n+1) = some s₂) :
    CReach M (n+1) c₁ c₂ :=
  clock_symRun_blankR_star_of_eq Lt M s₁ s₂ (n+1) h₁ h₂ h
