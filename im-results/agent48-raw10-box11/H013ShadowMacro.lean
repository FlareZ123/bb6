import H013StairEpoch
import H013StairLocal
import H013ControlMixedTail

namespace H013Separator
open H013Dyadic

/-- Exact guard-free controller together with its signed credit
shadow. This machine retains the delimiter at each dormant birth. -/
def shadowFinish (v : ExactControl) (ts : List ExtendedToken) (y : Int) :
    ExactControl × Int :=
  match ts with
  | [] => (v,y)
  | t::rest =>
    let p := exactStep v t rest
    shadowFinish p.1 p.2 ((needStairOne v t).maxInput y)
termination_by v.project.embed.workFuel ts
decreasing_by exact exactStep_fuel v t rest

theorem shadowFinish_nil (v : ExactControl) (y : Int) :
    shadowFinish v [] y=(v,y) := by rw [shadowFinish]

theorem shadowFinish_step (v : ExactControl) (t : ExtendedToken)
    (ts : List ExtendedToken) (y : Int) :
    shadowFinish v (t::ts) y =
      shadowFinish (exactStep v t ts).1 (exactStep v t ts).2
        ((needStairOne v t).maxInput y) := by rw [shadowFinish]

theorem shadowFinish_project (v : ExactControl) (ts : List ExtendedToken) (y : Int) :
    (shadowFinish v ts y).1.project=controlFinish v.project ts := by
  cases ts with
  | nil => simp [shadowFinish_nil,controlFinish_nil]
  | cons t ts =>
    rw [shadowFinish_step,shadowFinish_project,controlFinish_step,← exactStep_project]
termination_by v.project.embed.workFuel ts
decreasing_by exact exactStep_fuel v t ts

theorem shadowFinish_value (v : ExactControl) (ts : List ExtendedToken) (y : Int) :
    (shadowFinish v ts y).2=(needStair v ts).maxInput y := by
  cases ts with
  | nil => simp [shadowFinish_nil,needStair,Stair.maxInput_identity]
  | cons t ts =>
    rw [shadowFinish_step,shadowFinish_value,needStair,Stair.maxInput_comp]
termination_by v.project.embed.workFuel ts
decreasing_by exact exactStep_fuel v t ts

theorem exactStep_append (v : ExactControl) (t : ExtendedToken)
    (ts us : List ExtendedToken) :
    exactStep v t (ts++us)=((exactStep v t ts).1,(exactStep v t ts).2++us) := by
  cases v with
  | stable q => cases q <;> cases t <;> rfl
  | dormant v d o =>
    by_cases h : t=.first ∧ v.size≤1 <;> simp [exactStep,h,List.append_assoc]

theorem shadowFinish_append (v : ExactControl) (ts us : List ExtendedToken) (y : Int) :
    shadowFinish v (ts++us) y =
      shadowFinish (shadowFinish v ts y).1 us (shadowFinish v ts y).2 := by
  cases ts with
  | nil => simp [shadowFinish_nil]
  | cons t ts =>
    rw [List.cons_append,shadowFinish_step,exactStep_append]
    simp only
    rw [shadowFinish_step v t ts]
    exact shadowFinish_append (exactStep v t ts).1 (exactStep v t ts).2 us _
termination_by v.project.embed.workFuel ts
decreasing_by
  subst_vars
  exact exactStep_fuel v t ts

/-- Width is unchanged by ordinary local F pushes. -/
private theorem local_first (v : NetView) (h : 1<v.size) :
    v.fNext .first=
      ⟨(if v.size%2=0 then ExtendedToken.first else .second)::v.tokens,
        v.size/2,v.width⟩ := by
  simp only [NetView.fNext,if_pos rfl,NetView.advance,NetView.push]
  by_cases he : v.size%2=0
  · have ho : ¬ (v.size-1)%2=0 := by omega
    simp [he,ho]
    omega
  · have ho : (v.size-1)%2=0 := by omega
    simp [he,ho]
    omega

private theorem local_second (v : NetView) :
    v.fNext .second=
      ⟨(if (v.size+1)%2=0 then ExtendedToken.first else .second)::v.tokens,
        (v.size+1)/2,v.width⟩ := by
  simp only [NetView.fNext,show ExtendedToken.second≠.first from by decide,
    if_false,NetView.push]
  by_cases he : v.size%2=0
  · have ho : ¬ (v.size+1)%2=0 := by omega
    simp [he,ho]
  · have ho : (v.size+1)%2=0 := by omega
    simp [he,ho]

def dormantActivationStair (v : NetView) (d : ActivationKind) (odd : Bool) : Stair :=
  (pushStair (d.token v.width odd)).addOffset (2*(d.demand:Int))

/-- The arithmetic carry macro is also exact for the signed shadow.
While the local buffer consumes bits, the shadow stays unchanged.
The unique activation applies its single delimiter-dependent threshold,
then replays the original mixed buffer on the incremented binary suffix. -/
theorem shadowFinish_dormant_add (v : NetView) (d : ActivationKind) (odd : Bool)
    (s n : Nat) (hv : 0<v.size) (h : v.size+s<2^n) (y : Int) :
    shadowFinish (.dormant v d odd) (aExceptionBits s n) y =
      shadowFinish (.stable (if odd then .e else .c0))
        (v.tokens.reverse++aExceptionBits (v.size+s) n)
        ((dormantActivationStair v d odd).maxInput y) := by
  induction n generalizing v s with
  | zero => simp at h; omega
  | succ n ih =>
    have hp : v.size+s<2^n*2 := by simpa [Nat.pow_succ] using h
    simp only [aExceptionBits]
    by_cases he : s%2=0
    · simp only [if_pos he]
      rw [shadowFinish_step]
      by_cases hg : v.size≤1
      · have hv' : v.size=1 := by omega
        have hpar : ¬ (v.size+s)%2=0 := by omega
        have hd : (v.size+s)/2=s/2 := by omega
        simp [exactStep,needStairOne,dormantActivationStair,hg,hpar,hd]
      · have hfit : 1<v.size := by omega
        simp only [exactStep,needStairOne,true_and,hg,if_false,local_first v hfit,
          Stair.maxInput_identity]
        have hpos : 0<v.size/2 := by omega
        have hbound : v.size/2+s/2<2^n := by omega
        let u : NetView := ⟨(if v.size%2=0 then ExtendedToken.first else .second)::v.tokens,
          v.size/2,v.width⟩
        change shadowFinish (.dormant u d odd) (aExceptionBits (s/2) n) y=_
        rw [ih u (s/2) hpos hbound]
        have hpar : (v.size+s)%2=v.size%2 := by omega
        have hd : (v.size+s)/2=v.size/2+s/2 := by omega
        simp [u,hpar,hd,List.reverse_cons,List.append_assoc,dormantActivationStair]
    · simp only [if_neg he]
      rw [shadowFinish_step]
      simp only [exactStep,needStairOne,show ¬ (ExtendedToken.second=ExtendedToken.first ∧ v.size≤1) from by simp,if_false,local_second,
        Stair.maxInput_identity]
      have hpos : 0<(v.size+1)/2 := by omega
      have hbound : (v.size+1)/2+s/2<2^n := by omega
      let u : NetView := ⟨(if (v.size+1)%2=0 then ExtendedToken.first else .second)::v.tokens,
        (v.size+1)/2,v.width⟩
      change shadowFinish (.dormant u d odd) (aExceptionBits (s/2) n) y=_
      rw [ih u (s/2) hpos hbound]
      have hpar : (v.size+s)%2=(v.size+1)%2 := by omega
      have hd : (v.size+s)/2=(v.size+1)/2+s/2 := by omega
      simp [u,hpar,hd,List.reverse_cons,List.append_assoc,dormantActivationStair]

#print axioms shadowFinish_project
#print axioms shadowFinish_value
#print axioms shadowFinish_append
#print axioms shadowFinish_dormant_add
end H013Separator
