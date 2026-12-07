import H013ControlMixedTail
import H013ExponentCharge

namespace H013Separator

/-- Birth bound for a fresh dormant register, depending only on the
kind of the token which opens it. -/
def FrameKind.birthBound : FrameKind → Nat
  | .counter n => 2^(n+1)
  | .sealed n => 2^n
  | .double | .pass => 1

/-- Process a kind word in chronological order with optimistic capacities. -/
def nominalFold (ks : List FrameKind) (s : Nat) : Nat :=
  match ks with
  | [] => s
  | k::rest => nominalFold rest (k.nominal s)

theorem nominalFold_mono (ks : List FrameKind) {s t : Nat} (h : s≤t) :
    nominalFold ks s≤nominalFold ks t := by
  induction ks generalizing s t with
  | nil => exact h
  | cons k ks ih => exact ih (k.nominal_mono h)

/-- Sum of the maximal carried capacities associated with all possible
dormant births. Unlike a bound using total counter width, this
accounts for the contractions by intervening doubler tokens. -/
def carryAllowance : List FrameKind → Nat
  | [] => 0
  | k::ks => nominalFold ks k.birthBound+carryAllowance ks

theorem carryAllowance_tail (k : FrameKind) (ks : List FrameKind) :
    carryAllowance ks≤carryAllowance (k::ks) := by
  simp [carryAllowance]

theorem NetView.fNext_kinds (v : NetView) (t : ExtendedToken) :
    (v.fNext t).tokens.map ExtendedToken.kind=t.kind::v.tokens.map ExtendedToken.kind := by
  cases t <;> simp [NetView.fNext,NetView.push,NetView.advance,ExtendedToken.kind]
  all_goals first | (by_cases hp : (v.size-1)%2=0 <;> simp [hp]) |
    (by_cases hp : v.size%2=0 <;> simp [hp])

theorem NetView.fNext_le_nominal (v : NetView) (t : ExtendedToken) :
    (v.fNext t).size≤t.kind.nominal v.size := by
  cases t <;> simp [NetView.fNext,NetView.push,NetView.advance,ExtendedToken.kind,FrameKind.nominal]
  omega

/-- The accounting includes the live dormant buffer (whose kinds
will be replayed) and its maximal capacity after processing the
remaining word. No assumption on main capacity is made. -/
def ControlView.carryAllowance (v : ControlView) (ts : List ExtendedToken) : Nat :=
  match v with
  | .stable _ => H013Separator.carryAllowance (ts.map ExtendedToken.kind)
  | .dormant net _ =>
    H013Separator.carryAllowance ((net.tokens.reverse++ts).map ExtendedToken.kind)+
      nominalFold (ts.map ExtendedToken.kind) net.size

theorem controlStep_carryAllowance (v : ControlView) (t : ExtendedToken) (ts : List ExtendedToken) :
    let (u,us) := controlStep v t ts
    u.carryAllowance us≤v.carryAllowance (t::ts) := by
  cases v with
  | stable q =>
    cases q <;> cases t <;> simp [controlStep,ControlView.carryAllowance,ControlView.freshDormant,
      carryAllowance,FrameKind.birthBound,ExtendedToken.kind,Nat.pow_succ] <;> omega
  | dormant v odd =>
    by_cases h : t=.first ∧ v.size≤1
    · obtain ⟨rfl,hv⟩ := h
      cases odd <;> simp [controlStep,hv,ControlView.carryAllowance,ExtendedToken.kind,List.map_append]
    · simp only [controlStep,h,ite_false,ControlView.carryAllowance]
      have hk : ((v.fNext t).tokens.reverse++ts).map ExtendedToken.kind=
          (v.tokens.reverse++t::ts).map ExtendedToken.kind := by
        simp only [List.map_append,List.map_reverse,NetView.fNext_kinds,List.reverse_cons,List.map_cons,List.append_assoc,List.singleton_append]
      rw [hk]
      exact Nat.add_le_add_left (nominalFold_mono _ (v.fNext_le_nominal t)) _

theorem controlFinish_carryAllowance (v : ControlView) (ts : List ExtendedToken) :
    (controlFinish v ts).carryAllowance []≤v.carryAllowance ts := by
  cases ts with
  | nil => simp [controlFinish_nil]
  | cons t ts =>
    rw [controlFinish_step]
    let p := controlStep v t ts
    exact Nat.le_trans (controlFinish_carryAllowance p.1 p.2) (controlStep_carryAllowance v t ts)
termination_by v.embed.workFuel ts
decreasing_by
  subst_vars
  exact controlStep_fuel v t ts

theorem controlFinish_dormant_allowance {q : RecoveryMode} {ts : List ExtendedToken}
    {v : NetView} {odd : Bool} (h : controlFinish (.stable q) ts=.dormant v odd) :
    carryAllowance (v.tokens.reverse.map ExtendedToken.kind)+v.size≤
      carryAllowance (ts.map ExtendedToken.kind) := by
  have H := controlFinish_carryAllowance (.stable q) ts
  rw [h] at H
  simpa [ControlView.carryAllowance,nominalFold] using H

private theorem binary_safe_start' (q : RecoveryMode) (s n : Nat)
    (hs : 2<s) (h : 4*(s-2)<2^n) :
    (controlFinish (.stable q) (aExceptionBits s n)).isStableSafe := by
  simpa [carryAllowance] using
    (controlFinish_mixed_binary_safe q [] s n hs (by simpa [tokenWidth] using h))

/-- The available carry allowance pays for every dormant prefix
activation, including repeated replay of mixed buffers. -/
theorem controlFinish_binary_allowance (q : RecoveryMode) (ts : List ExtendedToken)
    (s n : Nat) (hs : 2<s)
    (h : 4*(s+carryAllowance (ts.map ExtendedToken.kind)-2)<2^n) :
    (controlFinish (.stable q) (ts++aExceptionBits s n)).isStableSafe := by
  rw [controlFinish_append]
  cases he : controlFinish (.stable q) ts with
  | stable r =>
    exact binary_safe_start' r s n hs (by omega)
  | dormant v odd =>
    obtain ⟨hl,_,hp,_⟩ := controlFinish_stable_dormant_bound q ts v odd he
    have H := controlFinish_dormant_allowance he
    have hc : v.size+s<2^n := by omega
    rw [controlFinish_dormant_add v odd s n hp hc]
    apply controlFinish_binary_allowance _ v.tokens.reverse (v.size+s) n
    · omega
    · omega
termination_by ts.length
decreasing_by simpa using hl

#print axioms controlStep_carryAllowance
#print axioms controlFinish_dormant_allowance
#print axioms controlFinish_binary_allowance
end H013Separator
