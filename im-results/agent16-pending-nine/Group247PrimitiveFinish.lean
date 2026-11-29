/- Composition from one sweep to a complete primitive halting run. -/
private theorem clockRevAuxLen {α : Type} (u v : List α) : (List.reverseAux u v).length = u.length+v.length := by
  induction u generalizing v with
  | nil => simp [List.reverseAux]
  | cons a u ih => simp [List.reverseAux]; omega

private def ClockGood (u : List L2) (o : Out) : Prop :=
  match o with
  | .next u' => CReach tm (32*(u.length+4)) (recCfg u) (recCfg u') ∧ u'.length ≤ u.length+2
  | .halt => CHalt tm (32*(u.length+4)) (recCfg u)
  | .stuck => True

private theorem clockSweep (u : List L2) : ClockGood u (sweep u) := by
  cases u with
  | nil => trivial
  | cons x w =>
    cases x
    · trivial
    · simp only [sweep]
      have h0 : CReach tm 6 (recCfg (.b :: w)) (dconf .t0 w [.b, .c] default) :=
        clock_rule_B_start (encL w)
      have hd := clockDscan w .t0 [.b,.c] default
      have hsize := clockDscanSize w .t0 [.b,.c]
      cases hm : dscan .t0 w [.b,.c] with
      | dturn w' v =>
        simp only [hm, CDGood] at hd
        simp [hm,clockDSize,clockPending] at hsize
        refine ⟨?_,?_⟩
        · apply cReach_weaken (cReach_trans h0 (cReach_trans hd
            (cReach_trans (clockApass v w' default)
            (clock_rule_A_end (encL (List.reverseAux (v.map sig) w'))))))
          simp only [List.length_cons]
          omega
        · simp only [clockRevAuxLen, List.length_map, List.length_cons]
          omega
      | dhalt =>
        simp only [hm,CDGood] at hd
        exact cHalt_weaken (cHalt_trans h0 hd) (by simp only [List.length_cons]; omega)
      | dovf v =>
        simp only [hm,CDGood] at hd
        simp [hm,clockDSize,clockPending] at hsize
        cases v with
        | nil => trivial
        | cons x v' =>
          simp only [ovf]
          have hfx : lcP x = 0 ∨ lcP x = 1 := by cases x <;> simp [lcP]
          rcases hfx with hlc | hlc
          · simp only [hlc]; trivial
          · simp only [hlc]
            cases ho : oscan 0 (x :: v') [.a] with
            | none => trivial
            | some u' =>
              have hos : CReach tm (6*(x::v').length+1)
                  (cfgR (some 0) (pushL .a default)
                      (ListBlank.cons 0
                      (ListBlank.cons 1 (ListBlank.cons (rcP x) (encR v' default)))))
                  (recCfg u') := by
                simpa [encL, encR, hlc] using clockOscan (x :: v') 0 [.a] u' ho
              have hd' : CReach tm (11*(w.length+1)) (dconf .t0 w [.b,.c] default)
                  (cfgL (some 2) default
                      (ListBlank.cons 1 (ListBlank.cons (rcP x) (encR v' default)))) := by
                simpa [encR, hlc] using hd
              have hedge := clock_rule_C_edge (ListBlank.cons (rcP x) (encR v' default))
              have hlen := clockOscanSize (x::v') 0 [.a] u' ho
              refine ⟨?_,?_⟩
              · apply cReach_weaken (cReach_trans h0 (cReach_trans hd' (cReach_trans hedge hos)))
                simp only [List.length_cons] at *
                omega
              · simp only [List.length_cons] at *
                omega

private theorem clockRunHalt (n : Nat) (u : List L2) (hr : runSim n u = .halt) :
    CHalt tm (32*n*(u.length+n+3)) (recCfg u) := by
  induction n generalizing u with
  | zero => simp [runSim] at hr
  | succ n ih =>
    have hg := clockSweep u
    simp only [runSim] at hr
    cases hs : sweep u with
    | next u' =>
      simp only [hs] at hr
      simp only [hs, ClockGood] at hg
      have hc := cHalt_trans hg.1 (ih u' hr)
      apply cHalt_weaken hc
      calc
        32*(u.length+4)+32*n*(u'.length+n+3)
            ≤ 32*(u.length+4)+32*n*(u.length+n+5) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left (32*n) (by have := hg.2; omega)) _
        _ = 32*(n+1)*(u.length+(n+1)+3) := by ring
    | halt =>
      simp only [hs,ClockGood] at hg
      exact cHalt_weaken hg
        (Nat.mul_le_mul (by omega : 32 ≤ 32*(n+1)) (by omega))
    | stuck => simp [hs] at hr

public section

/-- Primitive successful moves plus final halt query plus six spare steps
    are strictly below the symbolic tower of height 54. -/
theorem group247_score_bound :
    ∃ k : Nat, k+7 < BB6.Agent16.Group247Envelope.tower 54 ∧
      ∃ c : Cfg (Fin 2) (Fin 6), ReachesIn target k (init []) c ∧ (step target c).isNone := by
  obtain ⟨n,hn,hr⟩ := clockHaltSweeps
  have hclock := clockRunHalt n U0 hr
  have hinit : CReach tm 31 (init []) (recCfg U0) := clock_sim_init
  obtain ⟨c,⟨k,hk,hreach⟩,hstop⟩ := cHalt_trans hinit hclock
  have hlen : U0.length = 4 := rfl
  rw [hlen] at hk
  have hb := BB6.Agent16.Group247Envelope.primitive_tower (by decide : 3 ≤ 52) hn
  rw [tm_eq_target_tm, target_tm_eq_target] at hreach hstop
  rw [show 4+n+3=n+7 by omega] at hk
  have hk' : k+7 ≤ 32+32*n*(n+7)+6 := by omega
  exact ⟨k, Nat.lt_of_le_of_lt hk' hb, c, hreach, hstop⟩

end

#print axioms group247_score_bound
