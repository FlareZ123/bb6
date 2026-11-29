import SweepPumping
import WeightedTNF
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent46F258
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

def table : PartialMachine
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true)  => some (some ⟨false,true,0⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true)  => some (some ⟨false,true,5⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true)  => some (some ⟨true,false,4⟩)
  | (3,false) => some (some ⟨false,false,4⟩)
  | (3,true)  => none
  | (4,false) => some (some ⟨true,false,5⟩)
  | (4,true)  => some (some ⟨true,false,4⟩)
  | (5,false) => some (some ⟨true,true,0⟩)
  | (5,true)  => some (some ⟨false,false,2⟩)
  | _ => none

/-- Active cell belongs to the stack being scanned: right in A, left in E. -/
inductive Frame where
  | a (l r : List Bool)
  | e (l r : List Bool)
  deriving DecidableEq, Repr

def Frame.render : Frame → Z0
  | .a l r => ⟨0,r.headD false::l,r.tail⟩
  | .e l r => ⟨4,l,r⟩

def advance : Frame → Option (Nat × Frame)
  | .a l (true::r) => some (1,.a (false::l) r)
  | .a l (false::true::false::r) => some (3,.a (true::false::true::l) r)
  | .a l [false,true] => some (3,.a (true::false::true::l) [])
  | .a l (false::true::true::r) => some (5,.e (false::true::l) (false::r))
  | .a l (false::false::true::r) => some (3,.e (true::true::l) (true::r))
  | .a _ (false::false::false::true::_) => none
  | .a l (false::false::false::false::r) => some (4,.e (false::true::true::l) (false::r))
  | .a l [] => some (4,.e (false::true::true::l) [false])
  | .a l [false] => some (4,.e (false::true::true::l) [false])
  | .a l [false,false] => some (4,.e (false::true::true::l) [false])
  | .a l [false,false,false] => some (4,.e (false::true::true::l) [false])
  | .e (true::l) r => some (1,.e l (true::r))
  | .e (false::true::true::l) r => some (3,.e l (true::false::true::r))
  | .e (false::true::false::l) r => some (4,.e (false::l) (false::true::r))
  | .e [false,true] r => some (4,.e [false] (false::true::r))
  | .e (false::false::l) r => some (2,.a (true::l) (true::r))
  | .e [] r => some (2,.a [true] (true::r))
  | .e [false] r => some (2,.a [true] (true::r))

theorem advance_sound {c : Frame} {n : Nat} {d : Frame}
    (h : advance c = some (n,d)) : 0 < n ∧ run0 table n c.render = some d.render := by
  fun_cases advance c <;> simp only [advance,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at h
  all_goals obtain ⟨rfl,rfl⟩ := h; exact ⟨by decide,rfl⟩

theorem advance_bad {c : Frame} (h : advance c = none) :
    ∃ z, run0 table 3 c.render = some z ∧ z.q = 3 ∧ z.l.headD false = true := by
  fun_cases advance c <;> simp only [advance,reduceCtorEq] at h
  exact ⟨_,rfl,rfl,rfl⟩

def seed : Frame := .e [false,true,true] [false]
theorem entry : run0 table 4 ⟨0,[],[]⟩ = some seed.render := rfl

inductive Reach : Frame → Prop
  | seed : Reach seed
  | step {c d n} : Reach c → advance c = some (n,d) → Reach d

theorem reach_sound {c : Frame} (h : Reach c) :
    ∃ n, run0 table n ⟨0,[],[]⟩ = some c.render := by
  induction h with
  | seed => exact ⟨4,entry⟩
  | step _ hs ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨_,join0 hn (advance_sound hs).2⟩

theorem never_of_safe_reach (hSafe : ∀ c, Reach c → (advance c).isSome = true)
    (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have live : ∀ k, ∃ n c, k ≤ n ∧ Reach c ∧
      run0 table n ⟨0,[],[]⟩ = some c.render := by
    intro k
    induction k with
    | zero => exact ⟨4,seed,by omega,.seed,entry⟩
    | succ k ih =>
      obtain ⟨a,c,ha,hc,hRun⟩ := ih
      have hs := hSafe c hc
      cases he : advance c with
      | none => simp [he] at hs
      | some p =>
        rcases p with ⟨b,d⟩
        have h := advance_sound he
        exact ⟨a+b,d,by omega,.step hc he,join0 hRun h.2⟩
  intro k
  obtain ⟨n,c,hn,_,hr⟩ := live k
  have hz : (BB6Coverage.Agent50Zipper.zrun table n start).map project = some c.render :=
    (run_project table n start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun table n start with
  | none => simp [h] at hz
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm n start z h
    rw [start_embed] at H
    rw [show n=k+(n-k) by omega,run_append] at H
    cases he : run m k blank with
    | none => simp [he] at H
    | some d => rfl

theorem never_of_invariant (P : Frame → Prop) (hseed : P seed)
    (hsafe : ∀ c, P c → (advance c).isSome = true)
    (hstep : ∀ c d n, P c → advance c = some (n,d) → P d)
    (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_safe_reach _ m hm
  intro c hc
  apply hsafe c
  induction hc with
  | seed => exact hseed
  | step _ hs ih => exact hstep _ _ _ ih hs

theorem safe_reach_of_never (m : Machine) (hm : compatible table m)
    (hhalt : m (3,true) = none) (hNever : NeverHalts m) :
    ∀ c, Reach c → (advance c).isSome = true := by
  intro c hc
  cases ha : advance c with
  | some x => rfl
  | none =>
    obtain ⟨a,ha'⟩ := reach_sound hc
    obtain ⟨z,hb,hq,hbit⟩ := advance_bad ha
    have hr : run0 table (a+3) ⟨0,[],[]⟩ = some z := join0 ha' hb
    have hz : (BB6Coverage.Agent50Zipper.zrun table (a+3) start).map project = some z :=
      (run_project table (a+3) start).trans hr
    cases h : BB6Coverage.Agent50Zipper.zrun table (a+3) start with
    | none => simp [h] at hz
    | some t =>
      have he : project t = z := by simpa [h] using hz
      have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm (a+3) start t h
      rw [start_embed] at H
      have hqs : t.q = 3 := by simpa [project] using (congrArg Z0.q he).trans hq
      have hbs : t.l.headD false = true := by
        simpa [project] using (congrArg (fun x : Z0 => x.l.headD false) he).trans hbit
      have hs : readSlot (BB6Coverage.Agent50Zipper.embed t) = (3,true) := by
        rw [BB6Coverage.Agent50Zipper.read_embed,hqs,hbs]
      have hNone : run m (a+3+1) blank = none := by
        change (run m (a+3) blank).bind (rawStep m) = none
        rw [H]
        simp [rawStep,hs,hhalt]
      have hh := hNever (a+3+1)
      simp [hNone] at hh

theorem exact_reduction (m : Machine) (hm : compatible table m) (hhalt : m (3,true) = none) :
    NeverHalts m ↔ ∀ c, Reach c → (advance c).isSome = true :=
  ⟨safe_reach_of_never m hm hhalt,fun h => never_of_safe_reach h m hm⟩

#print axioms advance_sound
#print axioms advance_bad
#print axioms exact_reduction
#print axioms never_of_invariant
end BB6.Agent46F258
