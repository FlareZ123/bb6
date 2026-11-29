import H1142LeftRound

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142

/-- The 51-phase boundary schedule of the certified left script. -/
abbrev Phase := Fin 51

def pairAt (i : Phase) : Pair := outerWord.getD i.val (0,0)
def nextPhase (i : Phase) : Phase := ⟨(i.val+1)%51, by omega⟩
def future : Nat → Phase → List Pair
  | 0, _ => []
  | n+1, i => pairAt i :: future n (nextPhase i)

def advance : Nat → Phase → Phase
  | 0, i => i
  | n+1, i => advance n (nextPhase i)

theorem future_add (n m : Nat) (i : Phase) :
    future (n+m) i = future n i ++ future m (advance n i) := by
  induction n generalizing i with
  | zero => simp [future,advance]
  | succ n ih =>
    rw [show n+1+m=n+m+1 by omega]
    simp only [future,advance,List.cons_append,ih]

theorem future_round : future 51 0 = outerWord := by decide +kernel
theorem advance_round : advance 51 0 = 0 := by decide +kernel

theorem Script.append {a b : List Pair} {u v w : List Bool}
    (h : Script a u v) (g : Script b v w) : Script (a++b) u w := by
  induction h with
  | nil => exact g
  | cons he _ ih => exact Script.cons he (ih g)

theorem Script.prefix {a b : List Pair} {u w : List Bool}
    (h : Script (a++b) u w) : ∃ v, Script a u v := by
  induction a generalizing u w with
  | nil => exact ⟨u,Script.nil _⟩
  | cons ac a ih =>
    rcases ac with ⟨q,c⟩
    cases h with
    | cons he ht =>
      obtain ⟨v,hv⟩ := ih ht
      exact ⟨v,Script.cons he hv⟩

theorem future_prefix {n m : Nat} {i : Phase} {u w : List Bool}
    (hle : n ≤ m) (h : Script (future m i) u w) : ∃ v, Script (future n i) u v := by
  rw [show m=n+(m-n) by omega,future_add] at h
  exact Script.prefix h

theorem round_stock (n k : Nat) (u : List Bool) :
    Script (future (51*n) 0)
      (leftShape k (List.replicate (6*n) false ++ u))
      (leftShape (k+n) u) := by
  induction n generalizing k u with
  | zero => simpa [future] using Script.nil (leftShape k u)
  | succ n ih =>
    have h := left_round_growth k (List.replicate (6*n) false ++ u)
    have g := ih (k+1) u
    have H := Script.append h g
    rw [show 51*(n+1)=51+51*n by omega,future_add,future_round,advance_round]
    rw [show 6*(n+1)=6+6*n by omega,← List.replicate_append_replicate,List.append_assoc]
    rw [show k+(n+1)=k+1+n by omega]
    exact H

/-- The right half has its own strict-left stack. The scanned cell is the
    head of r, with implicit zero padding when r is empty. The schedule
    advances only at a left-boundary crossing, never during a right excursion. -/
structure RightState where
  phase : Phase
  q : Q
  l : List Bool
  r : List Bool
  deriving DecidableEq, Repr

def rightStep (s : RightState) : Option RightState :=
  let b := s.r.headD false
  match act s.q b with
  | none => none
  | some (true,q) => some ⟨s.phase,q,(!b)::s.l,s.r.tail⟩
  | some (false,q) =>
    match s.l with
    | c::l => some ⟨s.phase,q,l,c::(!b)::s.r.tail⟩
    | [] =>
      let ac := pairAt s.phase
      if q=ac.1 then some ⟨nextPhase s.phase,ac.2,[],(!b)::s.r.tail⟩ else none

def rightRun : Nat → RightState → Option RightState
  | 0, s => some s
  | n+1, s => (rightStep s).bind (rightRun n)

/-- Lift a right configuration with the original left half supplied separately. -/
def lift (u : List Bool) (s : RightState) : Z0 :=
  cfg s.q (s.r.headD false::(s.l++u)) s.r.tail

theorem step_right_pad {a z : Q} {b : Bool} (h : act a b = some (true,z))
    (u r : List Bool) :
    run0 p 1 (cfg a (b::u) r) = some (cfg z (r.headD false::(!b)::u) r.tail) := by
  rcases a with ⟨a,ha⟩
  have hq : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;>
    simp [act] at h <;> subst z <;> rfl

/-- A successful right driver step is a positive number of original moves.
    It consumes a left excursion only at the boundary. The remaining stock
    needs at most n excursions, independently of the elapsed primitive clock. -/
theorem rightStep_sound (n : Nat) {s t : RightState} {u v : List Bool}
    (h : rightStep s = some t) (hs : Script (future (n+1) s.phase) u v) :
    ∃ k u' v', 0 < k ∧ run0 p k (lift u s) = some (lift u' t) ∧
      Script (future n t.phase) u' v' := by
  rcases s with ⟨i,a,l,r⟩
  cases ha : act a (r.headD false) with
  | none => simp only [rightStep,ha,Option.some.injEq,reduceCtorEq] at h
  | some dq =>
    rcases dq with ⟨d,q⟩
    cases d with
    | true =>
      simp only [rightStep,ha,Option.some.injEq,reduceCtorEq] at h
      subst t
      obtain ⟨v',hv'⟩ := future_prefix (show n≤n+1 by omega) hs
      exact ⟨1,u,v',by decide,step_right_pad ha (l++u) r.tail,hv'⟩
    | false =>
      cases l with
      | cons c l =>
        simp only [rightStep,ha,Option.some.injEq,reduceCtorEq] at h
        subst t
        obtain ⟨v',hv'⟩ := future_prefix (show n≤n+1 by omega) hs
        exact ⟨1,u,v',by decide,step_far ha (c::(l++u)) r.tail,hv'⟩
      | nil =>
        by_cases hb : q=(pairAt i).1
        · simp only [rightStep,ha,ite_eq_left,ite_eq_right,hb,ite_true,ite_false,Option.some.injEq,reduceCtorEq] at h
          subst t
          change Script (pairAt i::future n (nextPhase i)) u v at hs
          cases e : pairAt i with
          | mk aa cc =>
            rw [e] at hs hb
            subst q
            cases hs with
            | @cons _ _ _ _ u' _ k he ht =>
              refine ⟨1+k,u',v,by omega,?_,?_⟩
              · have h1 := step_far ha u r.tail
                have h2 := he.2 (!(r.headD false)) r.tail
                simpa [lift,e] using join0 h1 h2
              · simpa [e] using ht
        · simp only [rightStep,ha,ite_eq_left,ite_eq_right,hb,ite_true,ite_false,Option.some.injEq,reduceCtorEq] at h

/-- Run any finite prefix of the right driver using a bounded left stock. -/
theorem rightRun_sound (n : Nat) {s t : RightState} {u v : List Bool}
    (h : rightRun n s = some t) (hs : Script (future n s.phase) u v) :
    ∃ k u', n ≤ k ∧ run0 p k (lift u s) = some (lift u' t) := by
  induction n generalizing s t u v with
  | zero =>
    simp [rightRun] at h
    subst t
    exact ⟨0,u,by omega,rfl⟩
  | succ n ih =>
    cases hstep : rightStep s with
    | none => simp [rightRun,hstep] at h
    | some s' =>
      have hrun : rightRun n s' = some t := by simpa [rightRun,hstep] using h
      obtain ⟨k,u',v',hk,hkRun,hstock⟩ := rightStep_sound n hstep hs
      obtain ⟨j,w,hj,hjRun⟩ := ih hrun hstock
      exact ⟨k+j,w,by omega,join0 hkRun hjRun⟩

#print axioms round_stock
#print axioms rightRun_sound
end BB6.Agent6H1142.Interaction
