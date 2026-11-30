import SweepPumping
import WeightedTNF
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent46F200
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

def table : PartialMachine
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true)  => some (some ⟨false,false,5⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true)  => some (some ⟨false,true,1⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true)  => some (some ⟨true,false,4⟩)
  | (3,false) => some (some ⟨false,false,4⟩)
  | (3,true)  => some (some ⟨false,true,0⟩)
  | (4,false) => some (some ⟨true,false,2⟩)
  | (4,true)  => some (some ⟨true,false,0⟩)
  | (5,false) => some (some ⟨false,false,3⟩)
  | _ => none

inductive Frame where
  | a (l r : List Bool)
  | b (l r : List Bool)
  | e (l r : List Bool)
  deriving DecidableEq, Repr

/-- A/B scan right, E scans left. Both stacks are nearest-cell first. -/
def Frame.render : Frame → Z0
  | .a l r => ⟨0,r.headD false::l,r.tail⟩
  | .b l r => ⟨1,r.headD false::l,r.tail⟩
  | .e l r => ⟨4,l,r⟩

def advance : Frame → Option (Nat × Frame)
  | .a l [] => some (1,.b (true::l) [])
  | .a l (false::r) => some (1,.b (true::l) r)
  | .a (true::_) (true::_) => none
  | .a (false::true::l) (true::r) => some (3,.a (false::l) (false::false::r))
  | .a (false::false::l) (true::r) => some (3,.e l (false::false::false::r))
  | .a [false] (true::r) => some (3,.e [] (false::false::false::r))
  | .a [] (true::r) => some (3,.e [] (false::false::false::r))
  | .b l (true::r) => some (1,.b (false::l) r)
  | .b l (false::true::r) => some (2,.e (true::l) (true::r))
  | .b l (false::false::true::r) => some (3,.a (false::false::true::l) r)
  | .b l (false::false::false::r) => some (3,.e (false::true::l) (false::r))
  | .b l [] => some (3,.e (false::true::l) [false])
  | .b l [false] => some (3,.e (false::true::l) [false])
  | .b l [false,false] => some (3,.e (false::true::l) [false])
  | .e (false::false::l) r => some (3,.a (false::false::l) r)
  | .e [] r => some (3,.a [false,false] r)
  | .e [false] r => some (3,.a [false,false] r)
  | .e (false::true::l) r => some (2,.e l (true::true::r))
  | .e (true::false::l) r => some (2,.b (true::l) (true::r))
  | .e [true] r => some (2,.b [true] (true::r))
  | .e (true::true::true::_) _ => none
  | .e (true::true::false::true::l) r => some (4,.a (false::l) (false::false::true::r))
  | .e (true::true::false::false::l) r => some (4,.e l (false::false::false::true::r))
  | .e [true,true,false] r => some (4,.e [] (false::false::false::true::r))
  | .e [true,true] r => some (4,.e [] (false::false::false::true::r))

theorem advance_sound {c : Frame} {n : Nat} {d : Frame}
    (h : advance c = some (n,d)) : 0 < n ∧ run0 table n c.render = some d.render := by
  fun_cases advance c <;> simp only [advance,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at h
  all_goals obtain ⟨rfl,rfl⟩ := h; exact ⟨by decide,rfl⟩

theorem advance_bad {c : Frame} (h : advance c = none) :
    ∃ k z, (k = 1 ∨ k = 2) ∧ run0 table k c.render = some z ∧ z.q = 5 ∧ z.l.headD false = true := by
  fun_cases advance c <;> simp only [advance,reduceCtorEq] at h
  · exact ⟨1,_,Or.inl rfl,rfl,rfl,rfl⟩
  · exact ⟨2,_,Or.inr rfl,rfl,rfl,rfl⟩

def seed : Frame := .b [true] []
theorem entry : run0 table 1 ⟨0,[],[]⟩ = some seed.render := rfl

inductive Reach : Frame → Prop
  | seed : Reach seed
  | step {c d n} : Reach c → advance c = some (n,d) → Reach d

theorem reach_sound {c : Frame} (h : Reach c) :
    ∃ n, run0 table n ⟨0,[],[]⟩ = some c.render := by
  induction h with
  | seed => exact ⟨1,entry⟩
  | step _ hs ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨_,join0 hn (advance_sound hs).2⟩

theorem never_of_safe_reach (hSafe : ∀ c, Reach c → (advance c).isSome = true)
    (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have live : ∀ k, ∃ n c, k ≤ n ∧ Reach c ∧
      run0 table n ⟨0,[],[]⟩ = some c.render := by
    intro k
    induction k with
    | zero => exact ⟨1,seed,by omega,.seed,entry⟩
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
    (hhalt : m (5,true) = none) (hNever : NeverHalts m) :
    ∀ c, Reach c → (advance c).isSome = true := by
  intro c hc
  cases ha : advance c with
  | some x => rfl
  | none =>
    obtain ⟨a,ha'⟩ := reach_sound hc
    obtain ⟨k,z,_,hb,hq,hbit⟩ := advance_bad ha
    have hr : run0 table (a+k) ⟨0,[],[]⟩ = some z := join0 ha' hb
    have hz : (BB6Coverage.Agent50Zipper.zrun table (a+k) start).map project = some z :=
      (run_project table (a+k) start).trans hr
    cases h : BB6Coverage.Agent50Zipper.zrun table (a+k) start with
    | none => simp [h] at hz
    | some t =>
      have he : project t = z := by simpa [h] using hz
      have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm (a+k) start t h
      rw [start_embed] at H
      have hqs : t.q = 5 := by simpa [project] using (congrArg Z0.q he).trans hq
      have hbs : t.l.headD false = true := by
        simpa [project] using (congrArg (fun x : Z0 => x.l.headD false) he).trans hbit
      have hs : readSlot (BB6Coverage.Agent50Zipper.embed t) = (5,true) := by
        rw [BB6Coverage.Agent50Zipper.read_embed,hqs,hbs]
      have hNone : run m (a+k+1) blank = none := by
        change (run m (a+k) blank).bind (rawStep m) = none
        rw [H]
        simp [rawStep,hs,hhalt]
      have hh := hNever (a+k+1)
      simp [hNone] at hh

theorem exact_reduction (m : Machine) (hm : compatible table m) (hhalt : m (5,true) = none) :
    NeverHalts m ↔ ∀ c, Reach c → (advance c).isSome = true :=
  ⟨safe_reach_of_never m hm hhalt,fun h => never_of_safe_reach h m hm⟩

/-- The A-right bad branch is unreachable: every return to A has
    a zero in the cell immediately to its left. -/
def aLeftZero : Frame → Prop
  | .a l _ => l.headD false = false
  | _ => True

theorem advance_aLeftZero {c d : Frame} {n : Nat}
    (h : advance c = some (n,d)) : aLeftZero d := by
  fun_cases advance c <;> simp only [advance,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at h
  all_goals obtain ⟨rfl,rfl⟩ := h; trivial

theorem reachable_aLeftZero {c : Frame} (h : Reach c) : aLeftZero c := by
  cases h with
  | seed => trivial
  | step _ hstep => exact advance_aLeftZero hstep

def eDanger : Frame → Prop
  | .e (true::true::true::_) _ => True
  | _ => False

/-- Only the E-left triple-one cylinder needs to be excluded in a
    future nonhalting argument. -/
theorem safe_iff_no_eDanger {c : Frame} (h : Reach c) :
    (advance c).isSome = true ↔ ¬ eDanger c := by
  have hz := reachable_aLeftZero h
  fun_cases advance c <;> simp [advance,aLeftZero,eDanger] at hz ⊢

theorem reduction_single_danger (m : Machine) (hm : compatible table m)
    (hhalt : m (5,true) = none) :
    NeverHalts m ↔ ∀ c, Reach c → ¬ eDanger c := by
  rw [exact_reduction m hm hhalt]
  exact ⟨fun h c hc => (safe_iff_no_eDanger hc).mp (h c hc),
    fun h c hc => (safe_iff_no_eDanger hc).mpr (h c hc)⟩

#print axioms reachable_aLeftZero
#print axioms reduction_single_danger
#print axioms advance_sound
#print axioms advance_bad
#print axioms exact_reduction
#print axioms never_of_invariant
end BB6.Agent46F200
