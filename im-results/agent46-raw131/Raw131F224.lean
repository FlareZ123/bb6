import SweepPumping
import WeightedTNF
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent46Raw131F224
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

/-- Raw131 archived F224. D1 is unassigned. -/
def table : PartialMachine
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true)  => some (some ⟨true,true,0⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true)  => some (some ⟨false,true,4⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true)  => some (some ⟨true,false,4⟩)
  | (3,false) => some (some ⟨false,false,4⟩)
  | (3,true)  => none
  | (4,false) => some (some ⟨true,false,5⟩)
  | (4,true)  => some (some ⟨false,false,2⟩)
  | (5,false) => some (some ⟨false,true,0⟩)
  | (5,true)  => some (some ⟨true,false,2⟩)
  | _ => none

def root (r : List Bool) : Z0 := ⟨0,[true,false],r⟩
theorem entry : run0 table 9 ⟨0,[],[]⟩ = some (root [true,true,true,false]) := by decide

def A (l r : List Bool) : Z0 := ⟨0,true::l,r⟩
def C (l r : List Bool) : Z0 := ⟨2,true::l,r⟩

theorem scan1 (L R : List Bool) :
    run0 table 1 (A L (true::R)) = some (A (true::L) R) := rfl
theorem scan010 (L R : List Bool) :
    run0 table 5 (A L (false::true::false::R)) =
      some (A (false::true::true::L) R) := rfl
theorem scan010Short (L : List Bool) :
    run0 table 5 (A L [false,true]) =
      some (A (false::true::true::L) []) := rfl
theorem turn011 (L R : List Bool) :
    run0 table 8 (A L (false::true::true::R)) =
      some (C L (true::true::false::R)) := rfl
theorem turn001 (L R : List Bool) :
    run0 table 5 (A L (false::false::true::R)) =
      some (C (true::L) (false::true::R)) := rfl
theorem turn0000 (L R : List Bool) :
    run0 table 7 (A L (false::false::false::false::R)) =
      some (C (true::L) (true::true::false::R)) := rfl
theorem danger0001 (L R : List Bool) :
    run0 table 4 (A L (false::false::false::true::R)) =
      some ⟨3,true::false::true::true::true::L,R⟩ := rfl

theorem turnEmpty (L : List Bool) :
    run0 table 7 (A L []) = some (C (true::L) [true,true,false]) := rfl
theorem turnShort1 (L : List Bool) :
    run0 table 7 (A L [false]) = some (C (true::L) [true,true,false]) := rfl
theorem turnShort2 (L : List Bool) :
    run0 table 7 (A L [false,false]) = some (C (true::L) [true,true,false]) := rfl
theorem turnShort3 (L : List Bool) :
    run0 table 7 (A L [false,false,false]) = some (C (true::L) [true,true,false]) := rfl


/-- Each already transferred zero is followed to the left by at least two
    ones; the last zero is the blank sentinel. -/
inductive StackOK : List Bool → Prop
  | base : StackOK [false]
  | one {L} : StackOK L → StackOK (true::L)
  | block {L} : StackOK L → StackOK (false::true::true::L)

/-- The only right-phase danger: scan through ones or 010 blocks, then 0001.
    The current A cell is always 1 and is excluded from the argument. -/
inductive Bad : List Bool → Prop
  | stop (R) : Bad (false::false::false::true::R)
  | one {R} : Bad R → Bad (true::R)
  | block {R} : Bad R → Bad (false::true::false::R)

/-- Deterministic rightward macro, including implicit blank padding.
    The final C cell is 1 and is excluded from the resulting left tail. -/
inductive Scan : List Bool → List Bool → Nat → List Bool → List Bool → Prop
  | one {L R n U V} : Scan (true::L) R n U V → Scan L (true::R) (1+n) U V
  | block {L R n U V} : Scan (false::true::true::L) R n U V →
      Scan L (false::true::false::R) (5+n) U V
  | blockShort {L n U V} : Scan (false::true::true::L) [] n U V →
      Scan L [false,true] (5+n) U V
  | turn1 (L R) : Scan L (false::true::true::R) 8 L (true::true::false::R)
  | turn2 (L R) : Scan L (false::false::true::R) 5 (true::L) (false::true::R)
  | turn3 (L R) : Scan L (false::false::false::false::R) 7 (true::L) (true::true::false::R)
  | empty (L) : Scan L [] 7 (true::L) [true,true,false]
  | short1 (L) : Scan L [false] 7 (true::L) [true,true,false]
  | short2 (L) : Scan L [false,false] 7 (true::L) [true,true,false]
  | short3 (L) : Scan L [false,false,false] 7 (true::L) [true,true,false]

theorem scan_sound {L R n U V} (h : Scan L R n U V) :
    run0 table n (A L R) = some (C U V) := by
  induction h with
  | one _ ih => exact join0 (scan1 _ _) ih
  | block _ ih => exact join0 (scan010 _ _) ih
  | blockShort _ ih => exact join0 (scan010Short _) ih
  | turn1 => exact turn011 _ _
  | turn2 => exact turn001 _ _
  | turn3 => exact turn0000 _ _
  | empty => exact turnEmpty _
  | short1 => exact turnShort1 _
  | short2 => exact turnShort2 _
  | short3 => exact turnShort3 _

theorem scan_stack {L R n U V} (h : Scan L R n U V) (hL : StackOK L) :
    StackOK U := by
  induction h with
  | one _ ih => exact ih (.one hL)
  | block _ ih => exact ih (.block hL)
  | blockShort _ ih => exact ih (.block hL)
  | turn1 => exact hL
  | _ => exact .one hL

theorem scan_total (L R : List Bool) :
    Bad R ∨ ∃ n U V, Scan L R n U V := by
  match R with
  | [] => exact .inr ⟨7,_,_,.empty L⟩
  | true::R =>
    rcases scan_total (true::L) R with h | ⟨n,U,V,h⟩
    · exact .inl (.one h)
    · exact .inr ⟨1+n,U,V,.one h⟩
  | [false] => exact .inr ⟨7,_,_,.short1 L⟩
  | [false,true] => exact .inr ⟨12,_,_,.blockShort (.empty _)⟩
  | [false,false] => exact .inr ⟨7,_,_,.short2 L⟩
  | false::true::true::R => exact .inr ⟨8,_,_,.turn1 L R⟩
  | false::true::false::R =>
    rcases scan_total (false::true::true::L) R with h | ⟨n,U,V,h⟩
    · exact .inl (.block h)
    · exact .inr ⟨5+n,U,V,.block h⟩
  | false::false::true::R => exact .inr ⟨5,_,_,.turn2 L R⟩
  | [false,false,false] => exact .inr ⟨7,_,_,.short3 L⟩
  | false::false::false::true::R => exact .inl (.stop R)
  | false::false::false::false::R => exact .inr ⟨7,_,_,.turn3 L R⟩
termination_by R.length

theorem scan_positive {L R n U V} (h : Scan L R n U V) : 0 < n := by
  cases h <;> omega

/-- The left sweep has two modes: E, and C with a known zero immediately
    to its right. Both are safe on StackOK, with the latter carrying
    an explicit zero at the head of the right stack. -/
def backStart (g : Bool) (L R : List Bool) : Z0 := ⟨if g then 2 else 4,L,R⟩

inductive Sweep : Bool → List Bool → List Bool → Nat → List Bool → Prop
  | ebase (R) : Sweep false [false] R 2 R
  | gbase (R) : Sweep true [false] (false::R) 4 (false::R)
  | eone {L R n V} : Sweep true L (false::R) n V →
      Sweep false (true::L) R (1+n) V
  | gone {L R n V} : Sweep false L (true::false::R) n V →
      Sweep true (true::L) (false::R) (1+n) V
  | eblock {L R n V} : Sweep false L (true::true::true::R) n V →
      Sweep false (false::true::true::L) R (3+n) V
  | gblock {L R n V} : Sweep false L (true::true::true::false::R) n V →
      Sweep true (false::true::true::L) (false::R) (5+n) V

theorem ebase (R : List Bool) :
    run0 table 2 (backStart false [false] R) = some (root R) := rfl
theorem gbase (R : List Bool) :
    run0 table 4 (backStart true [false] (false::R)) = some (root (false::R)) := rfl
theorem eone (L R : List Bool) :
    run0 table 1 (backStart false (true::L) R) =
      some (backStart true L (false::R)) := rfl
theorem gone (L R : List Bool) :
    run0 table 1 (backStart true (true::L) (false::R)) =
      some (backStart false L (true::false::R)) := rfl
theorem eblock (L R : List Bool) :
    run0 table 3 (backStart false (false::true::true::L) R) =
      some (backStart false L (true::true::true::R)) := rfl
theorem gblock (L R : List Bool) :
    run0 table 5 (backStart true (false::true::true::L) (false::R)) =
      some (backStart false L (true::true::true::false::R)) := rfl

theorem sweep_sound {g L R n V} (h : Sweep g L R n V) :
    run0 table n (backStart g L R) = some (root V) := by
  induction h with
  | ebase => exact ebase _
  | gbase => exact gbase _
  | eone _ ih => exact join0 (eone _ _) ih
  | gone _ ih => exact join0 (gone _ _) ih
  | eblock _ ih => exact join0 (eblock _ _) ih
  | gblock _ ih => exact join0 (gblock _ _) ih

theorem sweep_total {L} (hL : StackOK L) :
    (∀ R, ∃ n V, Sweep false L R n V) ∧
    (∀ R, ∃ n V, Sweep true L (false::R) n V) := by
  induction hL with
  | base => exact ⟨fun R => ⟨2,R,.ebase R⟩,fun R => ⟨4,false::R,.gbase R⟩⟩
  | one _ ih =>
    constructor
    · intro R
      obtain ⟨n,V,h⟩ := ih.2 R
      exact ⟨1+n,V,.eone h⟩
    · intro R
      obtain ⟨n,V,h⟩ := ih.1 (true::false::R)
      exact ⟨1+n,V,.gone h⟩
  | block _ ih =>
    constructor
    · intro R
      obtain ⟨n,V,h⟩ := ih.1 (true::true::true::R)
      exact ⟨3+n,V,.eblock h⟩
    · intro R
      obtain ⟨n,V,h⟩ := ih.1 (true::true::true::false::R)
      exact ⟨5+n,V,.gblock h⟩

/-- The exact root-to-root relation on finite right stacks. -/
def Macro (R V : List Bool) (n : Nat) : Prop :=
  ∃ a b U W, Scan [false] R a U W ∧ Sweep false U (true::W) b V ∧ n = a+1+b

theorem cToE (L R : List Bool) :
    run0 table 1 (C L R) = some (backStart false L (true::R)) := rfl

theorem macro_sound {R V n} (h : Macro R V n) :
    0 < n ∧ run0 table n (root R) = some (root V) := by
  obtain ⟨a,b,U,W,hs,hb,rfl⟩ := h
  exact ⟨by omega,join0 (join0 (scan_sound hs) (cToE U W)) (sweep_sound hb)⟩

theorem macro_total_of_not_bad (R : List Bool) (h : ¬ Bad R) :
    ∃ n V, Macro R V n := by
  rcases scan_total [false] R with hb | ⟨a,U,W,hs⟩
  · exact False.elim (h hb)
  · have hU := scan_stack hs StackOK.base
    obtain ⟨b,V,hb⟩ := (sweep_total hU).1 (true::W)
    exact ⟨a+1+b,V,a,b,U,W,hs,hb,rfl⟩

theorem bad_hits_hole {R} (h : Bad R) (L : List Bool) :
    ∃ n z, run0 table n (A L R) = some z ∧ z.q = 3 ∧ z.l.headD false = true := by
  induction h generalizing L with
  | stop R => exact ⟨4,_,danger0001 L R,rfl,rfl⟩
  | one h ih =>
    obtain ⟨n,z,hs,hq,hb⟩ := ih (true::L)
    exact ⟨1+n,z,join0 (scan1 L _) hs,hq,hb⟩
  | block h ih =>
    obtain ⟨n,z,hs,hq,hb⟩ := ih (false::true::true::L)
    exact ⟨5+n,z,join0 (scan010 L _) hs,hq,hb⟩

#print axioms scan_total
#print axioms sweep_total
#print axioms macro_sound
#print axioms macro_total_of_not_bad
#print axioms bad_hits_hole


inductive Reach : List Bool → Prop
  | seed : Reach [true,true,true,false]
  | step {R V n} : Reach R → Macro R V n → Reach V

theorem reach_sound {R} (h : Reach R) :
    ∃ n, run0 table n ⟨0,[],[]⟩ = some (root R) := by
  induction h with
  | seed => exact ⟨9,entry⟩
  | step _ hm ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨_,join0 ha (macro_sound hm).2⟩

theorem never_of_safe_reach
    (hSafe : ∀ R, Reach R → ¬ Bad R)
    (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have live : ∀ k, ∃ n R, k ≤ n ∧ Reach R ∧
      run0 table n ⟨0,[],[]⟩ = some (root R) := by
    intro k
    induction k with
    | zero => exact ⟨9,_,by omega,.seed,entry⟩
    | succ k ih =>
      obtain ⟨a,R,ha,hR,hRun⟩ := ih
      obtain ⟨b,V,hb⟩ := macro_total_of_not_bad R (hSafe R hR)
      have h := macro_sound hb
      exact ⟨a+b,V,by omega,.step hR hb,join0 hRun h.2⟩
  intro k
  obtain ⟨n,R,hn,_,hr⟩ := live k
  have hz : (BB6Coverage.Agent50Zipper.zrun table n start).map project = some (root R) :=
    (run_project table n start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun table n start with
  | none => simp [h] at hz
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm n start z h
    rw [start_embed] at H
    rw [show n=k+(n-k) by omega,run_append] at H
    cases he : run m k blank with
    | none => simp [he] at H
    | some c => rfl

theorem never_of_invariant (P : List Bool → Prop)
    (seed : P [true,true,true,false])
    (safe : ∀ R, P R → ¬ Bad R)
    (step : ∀ R V n, P R → Macro R V n → P V)
    (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_safe_reach _ m hm
  intro R hR
  apply safe R
  induction hR with
  | seed => exact seed
  | step _ h ih => exact step _ _ _ ih h

/-- Conversely, when the missing D1 transition is halting, every reachable
    Bad word is a genuine finite halting witness in the original machine. -/
theorem safe_reach_of_never
    (m : Machine) (hm : compatible table m) (hhalt : m (3,true) = none)
    (hNever : NeverHalts m) : ∀ R, Reach R → ¬ Bad R := by
  intro R hR hb
  obtain ⟨a,ha⟩ := reach_sound hR
  obtain ⟨b,z,hb,hq,hbit⟩ := bad_hits_hole hb [false]
  have hr : run0 table (a+b) ⟨0,[],[]⟩ = some z := join0 ha hb
  have hz : (BB6Coverage.Agent50Zipper.zrun table (a+b) start).map project = some z :=
    (run_project table (a+b) start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun table (a+b) start with
  | none => simp [h] at hz
  | some t =>
    have he : project t = z := by simpa [h] using hz
    have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm (a+b) start t h
    rw [start_embed] at H
    have hs : readSlot (BB6Coverage.Agent50Zipper.embed t) = (3,true) := by
      have hqs : t.q = 3 := by simpa [project] using congrArg Z0.q he |>.trans hq
      have hbs : t.l.headD false = true := by
        simpa [project] using (congrArg (fun x : Z0 => x.l.headD false) he).trans hbit
      -- the zipper's embedding reads its current cell
      simp [BB6Coverage.Agent50Zipper.embed,readSlot,BB6Coverage.Agent50Zipper.atCell,hqs]
      cases hlist : t.l with
      | nil => simp [hlist] at hbs
      | cons a as => simpa [hlist] using hbs
    have hNone : run m (a+b+1) blank = none := by
      simp [run,H,rawStep,hs,hhalt]
    have hh := hNever (a+b+1)
    simp [hNone] at hh

theorem exact_reduction (m : Machine) (hm : compatible table m) (hhalt : m (3,true) = none) :
    NeverHalts m ↔ ∀ R, Reach R → ¬ Bad R :=
  ⟨safe_reach_of_never m hm hhalt,fun h => never_of_safe_reach h m hm⟩

#print axioms never_of_invariant
#print axioms exact_reduction

end BB6.Agent46Raw131F224
