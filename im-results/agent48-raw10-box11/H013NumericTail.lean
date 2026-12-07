import H013CarryAllowance

namespace H013Separator

theorem recoveryViewStep_append (v : RecoveryView) (t : ExtendedToken)
    (ts us : List ExtendedToken) :
    recoveryViewStep v (t::(ts++us)) =
      (recoveryViewStep v (t::ts)).map (fun p => (p.1,p.2++us)) := by
  cases v with
  | stable q v =>
    cases q with
    | c0 => by_cases h : 1<v.size <;> simp [recoveryViewStep,h]
    | f => by_cases h : t=.first ∧ v.size≤1 <;> simp [recoveryViewStep,h]
    | e => rfl
    | f2 => cases t <;> rfl
  | dormant v =>
    by_cases h : t=.first ∧ v.localNet.size≤1
    · by_cases hf : v.d.demand<v.tailNet.size <;> simp [recoveryViewStep,h,hf,List.append_assoc]
    · simp [recoveryViewStep,h]

theorem finishRecovery_append (v : RecoveryView) (ts us : List ExtendedToken) :
    finishRecovery v (ts++us)=(finishRecovery v ts).bind (fun w => finishRecovery w us) := by
  cases ts with
  | nil => simp [finishRecovery_nil]
  | cons t ts =>
    cases he : recoveryViewStep v (t::ts) with
    | none =>
      have hf : recoveryViewStep v (t::(ts++us))=none := by
        simp [recoveryViewStep_append,he]
      rw [List.cons_append,finishRecovery,finishRecovery]
      split
      · split
        · rfl
        · rename_i a b ha; rw [he] at ha; contradiction
      · rename_i a b ha; rw [hf] at ha; contradiction
    | some p =>
      obtain ⟨w,ws⟩ := p
      have hf : recoveryViewStep v (t::(ts++us))=some (w,ws++us) := by
        simp [recoveryViewStep_append,he]
      rw [List.cons_append,finishRecovery_step hf,finishRecovery_step he]
      exact finishRecovery_append w ws us
termination_by v.workFuel ts
decreasing_by exact recoveryViewStep_fuel (by subst_vars; assumption)

theorem fNext_first_bits (v : NetView) (h : 0<v.size) :
    v.fNext .first=
      ⟨(if v.size%2=0 then ExtendedToken.first else .second)::v.tokens,
        v.size/2,v.width⟩ := by
  simp only [NetView.fNext,NetView.advance,NetView.push]
  by_cases hp : v.size%2=0
  · have ho : ¬ (v.size-1)%2=0 := by omega
    simp [hp,ho]
    omega
  · have ho : (v.size-1)%2=0 := by omega
    simp [hp,ho]
    omega

theorem fNext_second_bits (v : NetView) :
    v.fNext .second=
      ⟨(if (v.size+1)%2=0 then ExtendedToken.first else .second)::v.tokens,
        (v.size+1)/2,v.width⟩ := by
  simp only [NetView.fNext,show ExtendedToken.second≠.first from by decide,
    ite_false,NetView.push]
  by_cases hp : v.size%2=0
  · have ho : ¬ (v.size+1)%2=0 := by omega
    simp [hp,ho]
  · have ho : (v.size+1)%2=0 := by omega
    simp [hp,ho]

/-- A positive final carry is both the correct arithmetic criterion
for a whole F suffix and sufficient for all individual F guards. -/
theorem finishRecovery_f_bits (v : NetView) (s n : Nat)
    (hs : s<2^n) (hfit : 2^n≤v.size+s) :
    finishRecovery (.stable .f v) (aExceptionBits s n)=
      some (.stable .f ⟨(aExceptionBits (v.size+s) n).reverse++v.tokens,
        (v.size+s)/2^n,v.width⟩) := by
  induction n generalizing v s with
  | zero =>
    have hz : s=0 := by simp at hs; omega
    simp [hz,aExceptionBits,finishRecovery_nil]
  | succ n ih =>
    have hp : 2^n*2≤v.size+s := by simpa [Nat.pow_succ] using hfit
    have hn : s/2<2^n := by rw [Nat.pow_succ] at hs; omega
    simp only [aExceptionBits]
    by_cases he : s%2=0
    · simp only [if_pos he]
      have hv : 1<v.size := by rw [Nat.pow_succ] at hs; omega
      have H : recoveryViewStep (.stable .f v) (.first::aExceptionBits (s/2) n)=
          some (.stable .f (v.fNext .first),aExceptionBits (s/2) n) := by
        simp [recoveryViewStep,hv]
      rw [finishRecovery_step H,fNext_first_bits v (by omega)]
      let u : NetView := ⟨(if v.size%2=0 then ExtendedToken.first else .second)::v.tokens,
        v.size/2,v.width⟩
      change finishRecovery (.stable .f u) (aExceptionBits (s/2) n)=_
      rw [ih u (s/2) hn (by dsimp [u]; omega)]
      have hpar : (v.size+s)%2=v.size%2 := by omega
      have hd : (v.size+s)/2=v.size/2+s/2 := by omega
      have hq : (v.size+s)/(2^n*2)=(v.size/2+s/2)/2^n := by
        rw [Nat.mul_comm (2^n) 2,← Nat.div_div_eq_div_mul,hd]
      simp [u,hpar,hd,hq,List.reverse_cons,List.append_assoc,Nat.pow_succ]
    · simp only [if_neg he]
      have H : recoveryViewStep (.stable .f v) (.second::aExceptionBits (s/2) n)=
          some (.stable .f (v.fNext .second),aExceptionBits (s/2) n) := rfl
      rw [finishRecovery_step H,fNext_second_bits]
      let u : NetView := ⟨(if (v.size+1)%2=0 then ExtendedToken.first else .second)::v.tokens,
        (v.size+1)/2,v.width⟩
      change finishRecovery (.stable .f u) (aExceptionBits (s/2) n)=_
      rw [ih u (s/2) hn (by dsimp [u]; omega)]
      have hpar : (v.size+s)%2=(v.size+1)%2 := by omega
      have hd : (v.size+s)/2=(v.size+1)/2+s/2 := by omega
      have hq : (v.size+s)/(2^n*2)=((v.size+1)/2+s/2)/2^n := by
        rw [Nat.mul_comm (2^n) 2,← Nat.div_div_eq_div_mul,hd]
      simp [u,hpar,hd,hq,List.reverse_cons,List.append_assoc,Nat.pow_succ]

/-- Numeric dormant carry collapse. It performs the same replay as
the exact recovery evaluator, not just the same projected control.
The activation guard is constant while the local ripple runs. -/
theorem finishRecovery_dormant_bits (v : DormantView) (s n : Nat)
    (hv : 0<v.localNet.size) (hfit : v.localNet.size+s<2^n) :
    finishRecovery (.dormant v) (aExceptionBits s n)=
      if v.d.demand<v.tailNet.size then
        finishRecovery (.stable v.frontier v.activate)
          (v.localNet.tokens.reverse++aExceptionBits (v.localNet.size+s) n)
      else none := by
  induction n generalizing v s with
  | zero => simp at hfit; omega
  | succ n ih =>
    have hp : v.localNet.size+s<2^n*2 := by simpa [Nat.pow_succ] using hfit
    simp only [aExceptionBits]
    by_cases he : s%2=0
    · simp only [if_pos he]
      by_cases hg : v.localNet.size≤1
      · have hv' : v.localNet.size=1 := by omega
        have hpar : ¬ (v.localNet.size+s)%2=0 := by omega
        have hd : (v.localNet.size+s)/2=s/2 := by omega
        by_cases hf : v.d.demand<v.tailNet.size
        · have H : recoveryViewStep (.dormant v) (.first::aExceptionBits (s/2) n)=
              some (.stable v.frontier v.activate,
                v.localNet.tokens.reverse++(.second::aExceptionBits (s/2) n)) := by
            simp [recoveryViewStep,hg,hf]
          rw [finishRecovery_step H]
          simp [hf,hpar,hd]
        · have H : recoveryViewStep (.dormant v) (.first::aExceptionBits (s/2) n)=none := by
            simp [recoveryViewStep,hg,hf]
          rw [finishRecovery]
          rw [if_neg hf]
          split <;> simp_all
      · have H : recoveryViewStep (.dormant v) (.first::aExceptionBits (s/2) n)=
            some (.dormant {v with localNet:=v.localNet.fNext .first},aExceptionBits (s/2) n) := by
          simp [recoveryViewStep,hg]
        rw [finishRecovery_step H,fNext_first_bits v.localNet hv]
        let u : DormantView := {v with localNet:=⟨
          (if v.localNet.size%2=0 then ExtendedToken.first else .second)::v.localNet.tokens,
          v.localNet.size/2,v.localNet.width⟩}
        change finishRecovery (.dormant u) (aExceptionBits (s/2) n)=_
        rw [ih u (s/2) (by dsimp [u]; omega) (by dsimp [u]; omega)]
        have hpar : (v.localNet.size+s)%2=v.localNet.size%2 := by omega
        have hd : (v.localNet.size+s)/2=v.localNet.size/2+s/2 := by omega
        simp [u,hpar,hd,List.reverse_cons,List.append_assoc,
          DormantView.frontier,DormantView.activate]
    · simp only [if_neg he]
      have H : recoveryViewStep (.dormant v) (.second::aExceptionBits (s/2) n)=
          some (.dormant {v with localNet:=v.localNet.fNext .second},aExceptionBits (s/2) n) := rfl
      rw [finishRecovery_step H,fNext_second_bits]
      let u : DormantView := {v with localNet:=⟨
        (if (v.localNet.size+1)%2=0 then ExtendedToken.first else .second)::v.localNet.tokens,
        (v.localNet.size+1)/2,v.localNet.width⟩}
      change finishRecovery (.dormant u) (aExceptionBits (s/2) n)=_
      rw [ih u (s/2) (by dsimp [u]; omega) (by dsimp [u]; omega)]
      have hpar : (v.localNet.size+s)%2=(v.localNet.size+1)%2 := by omega
      have hd : (v.localNet.size+s)/2=(v.localNet.size+1)/2+s/2 := by omega
      simp [u,hpar,hd,List.reverse_cons,List.append_assoc,
        DormantView.frontier,DormantView.activate]


/-- The extra closure token is exactly addition of the radix unit. -/
theorem aExceptionBits_add_top (s n : Nat) :
    aExceptionBits (s+2^n) (n+1)=aExceptionBits s n++
      [if (s/2^n)%2=0 then ExtendedToken.second else .first] := by
  induction n generalizing s with
  | zero =>
    simp [aExceptionBits]
    split <;> split <;> simp_all <;> omega
  | succ n ih =>
    have hp : (s+2^(n+1))%2=s%2 := by rw [Nat.pow_succ]; omega
    have hd : (s+2^(n+1))/2=s/2+2^n := by rw [Nat.pow_succ]; omega
    have hq : s/2^(n+1)=s/2/2^n := by
      rw [Nat.pow_succ,Nat.mul_comm,← Nat.div_div_eq_div_mul]
    simp only [aExceptionBits,hp,hd,hq,List.cons_append]
    split <;> congr 1 <;> exact ih (s/2)

theorem finishRecovery_f_close_bits (v : NetView) (s n : Nat)
    (hs : s<2^n) (hfit : 2^n≤v.size+s) :
    (finishRecovery (.stable .f v) (aExceptionBits s n)).bind rootViewClose=
      some (.stable .f ⟨(aExceptionBits (v.size+s+2^n) (n+1)).reverse++v.tokens,
        (v.size+s+2^n)/2^(n+1),v.width⟩) := by
  rw [finishRecovery_f_bits v s n hs hfit]
  have hq : (v.size+s+2^n)/2^n=(v.size+s)/2^n+1 := by
    exact Nat.add_div_right _ (Nat.two_pow_pos _)
  have he : (v.size+s+2^n)/2^(n+1)=((v.size+s)/2^n+1)/2 := by
    rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,hq]
  simp [rootViewClose,NetView.push,aExceptionBits_add_top,he,List.reverse_append,List.append_assoc]


theorem finishRecovery_e_bits (v : NetView) (s n : Nat)
    (hfit : s/2+1<2^n) :
    finishRecovery (.stable .e v) (aExceptionBits s (n+1))=
      if 1<v.size then
        if s%2=0 then
          finishRecovery (.stable .e ((v.advance 1).push .second))
            (aExceptionBits (s/2+1) n)
        else
          finishRecovery (.stable .c0 ((v.advance 1).push (.counter 0)))
            (aExceptionBits (s/2+1) n)
      else none := by
  simp only [aExceptionBits]
  by_cases he : s%2=0
  · simp only [he,ite_true]
    have H : recoveryViewStep (.stable .e v) (.first::aExceptionBits (s/2) n)=
        some (.dormant ⟨⟨[],1,1⟩,.bare,true,v⟩,aExceptionBits (s/2) n) := rfl
    rw [finishRecovery_step H,finishRecovery_dormant_bits _ _ _ (by change 0<1; decide) (by simpa [Nat.add_comm] using hfit)]
    simp [ActivationKind.demand,DormantView.frontier,DormantView.activate,ActivationKind.token,Nat.add_comm]
  · simp only [he,ite_false]
    have H : recoveryViewStep (.stable .e v) (.second::aExceptionBits (s/2) n)=
        some (.dormant ⟨⟨[],1,1⟩,.bare,false,v⟩,aExceptionBits (s/2) n) := rfl
    rw [finishRecovery_step H,finishRecovery_dormant_bits _ _ _ (by change 0<1; decide) (by simpa [Nat.add_comm] using hfit)]
    simp [ActivationKind.demand,DormantView.frontier,DormantView.activate,ActivationKind.token,Nat.add_comm]

#print axioms finishRecovery_e_bits

#print axioms finishRecovery_f_close_bits

#print axioms finishRecovery_append
#print axioms finishRecovery_f_bits
#print axioms finishRecovery_dormant_bits
end H013Separator
