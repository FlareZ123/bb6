import H013ExactEpoch
import H013DyadicStair

namespace H013Separator
open H013Dyadic

def _root_.H013Dyadic.Stair.addOffset (f : Stair) (r : Int) : Stair :=
  {f with offset := f.offset+r}

theorem _root_.H013Dyadic.Stair.eval_addOffset (f : Stair) (x r : Int) :
    (f.addOffset r).eval x=f.eval x+r := by
  simp [Stair.addOffset,Stair.eval,Int.add_assoc]

/-- Staircase for twice the exact push size requirement minus one. -/
def pushStair (t : ExtendedToken) : Stair :=
  match t with
  | .first | .second => ⟨1,0,0,-1⟩
  | .counter n | .sealed n => ⟨1,n+1,2^(n+1)-1,-1⟩
  | .pass => ⟨1,1,2,-1⟩

theorem ceilPow_cast (n b : Nat) :
    (ceilPow n b : Int)=((b:Int)+(2^n-1))/2^n := by
  have H := Nat.two_pow_pos n
  unfold ceilPow
  rw [Int.natCast_ediv,Int.ofNat_sub (by omega),Int.natCast_add,Int.natCast_pow]
  change ((b:Int)+(2:Int)^n-1)/(2:Int)^n=((b:Int)+((2:Int)^n-1))/(2:Int)^n
  rw [show (b:Int)+(2:Int)^n-1=(b:Int)+((2:Int)^n-1) by omega]

theorem pushStair_eval (t : ExtendedToken) (b : Nat) :
    (pushStair t).eval b=2*(pushSizeNeed t b:Int)-1 := by
  cases t <;> simp [pushStair,Stair.eval,pushSizeNeed,ceilPow_cast,Int.natCast_ediv,Int.natCast_add] <;> omega

def needStairOne (v : ExactControl) (t : ExtendedToken) : Stair :=
  match v with
  | .stable .c0 =>
    match t with
    | .first => ⟨0,0,0,2⟩
    | .second | .counter _ => (pushStair t).addOffset 2
    | .sealed n => ⟨0,n+2,2^(n+2)-1,2⟩
    | .pass => ⟨0,1,1,2⟩
  | .stable .f => (pushStair t).addOffset (if t=.first then 2 else 0)
  | .stable .e => Stair.identity
  | .stable .f2 =>
    match t with
    | .counter n => pushStair (.sealed (n+1))
    | .first => pushStair .pass
    | .second => pushStair (.sealed 0)
    | _ => Stair.identity
  | .dormant net d odd =>
    if t=.first ∧ net.size≤1 then
      (pushStair (d.token net.width odd)).addOffset (2*(d.demand:Int))
    else Stair.identity

private theorem need_cast_add (t : ExtendedToken) (r b : Nat) (hb : 0<b) :
    (↑(2*(r+pushSizeNeed t b)-1):Int)=2*(r:Int)+2*(pushSizeNeed t b:Int)-1 := by
  have H := pushSizeNeed_pos t hb
  rw [Int.ofNat_sub (by omega)]
  simp [Int.natCast_mul,Int.natCast_add,Int.mul_add]

theorem needStairOne_eval (v : ExactControl) (t : ExtendedToken) (b : Nat) (hb : 0<b) :
    (needStairOne v t).eval b=(exactNeedOne v t b:Int) := by
  cases v with
  | stable q =>
    cases q with
    | c0 =>
      cases t with
      | first => simp [needStairOne,exactNeedOne,Stair.eval]
      | second => rw [needStairOne,Stair.eval_addOffset,pushStair_eval,exactNeedOne,need_cast_add _ _ _ hb]; omega
      | counter n => rw [needStairOne,Stair.eval_addOffset,pushStair_eval,exactNeedOne,need_cast_add _ _ _ hb]; omega
      | sealed n => simp [needStairOne,exactNeedOne,Stair.eval,ceilPow_cast]
      | pass => simp [needStairOne,exactNeedOne,Stair.eval,ceilPow_cast]
    | f =>
      simp only [needStairOne,exactNeedOne,Stair.eval_addOffset,pushStair_eval,need_cast_add _ _ _ hb]
      split <;> simp <;> omega
    | e => simp [needStairOne,exactNeedOne,Stair.eval_identity]
    | f2 =>
      cases t with
      | first =>
        have H := need_cast_add .pass 0 b hb
        simpa [needStairOne,exactNeedOne,pushStair_eval] using H.symm
      | second =>
        have H := need_cast_add (.sealed 0) 0 b hb
        simpa [needStairOne,exactNeedOne,pushStair_eval] using H.symm
      | counter n =>
        have H := need_cast_add (.sealed (n+1)) 0 b hb
        simpa [needStairOne,exactNeedOne,pushStair_eval] using H.symm
      | sealed n => simp [needStairOne,exactNeedOne,Stair.eval_identity]
      | pass => simp [needStairOne,exactNeedOne,Stair.eval_identity]
  | dormant net d odd =>
    by_cases h : t=.first ∧ net.size≤1
    · simp [needStairOne,exactNeedOne,h,Stair.eval_addOffset,pushStair_eval,need_cast_add _ _ _ hb]
      omega
    · simp [needStairOne,exactNeedOne,h,Stair.eval_identity]

/-- All positive target credits share a single four-parameter exact
threshold. The recursion follows the existing guard-free control,
including every dormant replay, just once. -/
def needStair (v : ExactControl) (ts : List ExtendedToken) : Stair :=
  match ts with
  | [] => Stair.identity
  | t::rest =>
    let p := exactStep v t rest
    (needStairOne v t).comp (needStair p.1 p.2)
termination_by v.project.embed.workFuel ts
decreasing_by exact exactStep_fuel v t rest

theorem needStair_eval (v : ExactControl) (ts : List ExtendedToken) (b : Nat) (hb : 0<b) :
    (needStair v ts).eval b=(exactNeed v ts b:Int) := by
  cases ts with
  | nil => rw [needStair,exactNeed_nil,Stair.eval_identity]
  | cons t ts =>
    rw [needStair,Stair.eval_comp,exactNeed_step,needStair_eval _ _ b hb]
    exact needStairOne_eval _ _ _ (exactNeed_pos _ _ hb)
termination_by v.project.embed.workFuel ts
decreasing_by exact exactStep_fuel v t ts

theorem exactNeed_le_stair_iff (v : ExactControl) (ts : List ExtendedToken)
    (b a : Nat) (hb : 0<b) :
    exactNeed v ts b≤a ↔ (b:Int)≤(needStair v ts).maxInput a := by
  rw [← Int.ofNat_le,← needStair_eval _ _ _ hb,Stair.eval_le_iff]

/-- The maximal terminal main credit is explicit; if it is nonpositive,
there is no recovery ending at positive credit. -/
theorem recovery_credit_stair_iff (v : RecoveryView) (ts : List ExtendedToken)
    (b : Nat) (hb : 0<b) :
    (∃ u, finishRecovery v ts=some u ∧ b≤u.mainCredit) ↔
      (b:Int)≤(needStair v.exactControl ts).maxInput v.mainCredit := by
  rw [finishRecovery_exactNeed v ts hb,exactNeed_le_stair_iff _ _ _ _ hb]

theorem stableEpoch_stair_iff (v : NetView) :
    (∃ r, scalarEpoch (.stable .f v)=some (.stable .f r)) ↔
      (controlFinish (.stable .c0) v.epochTokens).isStableSafe ∧
        1≤(needStair (.stable .c0) v.epochTokens).maxInput (2^(v.width+1)) := by
  rw [stableEpoch_iff,exactNeed_le_stair_iff _ _ _ _ (by decide : 0<1)]
  simp [Int.natCast_pow]

#print axioms needStair_eval
#print axioms recovery_credit_stair_iff
#print axioms stableEpoch_stair_iff

end H013Separator
