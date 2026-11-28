import SourceCounter
import Lean.Elab.Tactic.Omega

/-! Exact forward affine charts for the F321 High/Far paths between
small-second anchors. No reachability or termination hypothesis is implicit. -/
namespace BB6.Agent2F321AnchorChart
open BB6.Agent31F321Density

structure Chart where
  e : Int
  b : Int
  m : Nat
  deriving Repr, DecidableEq

/-- At a chart, `x=a+d+5=r+e` and `v=d+3=b-m*r`. -/
def Chart.x (q : Chart) (r : Int) : Int := r+q.e
def Chart.v (q : Chart) (r : Int) : Int := q.b-(q.m:Int)*r

def Chart.anchor (c : Nat) : Chart := ⟨(c:Int)+5,(c:Int)+3,0⟩
def Chart.high (q : Chart) : Chart := ⟨q.e+1,2*q.b,2*q.m⟩
def Chart.far (q : Chart) : Chart := ⟨q.e+6,4*q.b-3*q.e+6,4*q.m+3⟩

def Rep (q : Chart) (r : Int) (a d : Nat) : Prop :=
  q.x r=(a:Int)+(d:Int)+5 ∧ q.v r=(d:Int)+3

def Valid (q : Chart) (r : Int) : Prop := 3≤q.v r ∧ q.v r+2≤q.x r

def High (q : Chart) (r : Int) : Prop := 2*q.v r+1≤q.x r
def Far (q : Chart) (r : Int) : Prop := 3*q.x r≤4*q.v r+2
def Terminal (q : Chart) (r : Int) : Prop := q.x r=2*q.v r
def Equal (q : Chart) (r : Int) : Prop := q.x r+1=2*q.v r
def Middle (q : Chart) (r : Int) : Prop :=
  q.x r+2≤2*q.v r ∧ 4*q.v r+3≤3*q.x r

theorem anchor_rep (r c : Nat) : Rep (Chart.anchor c) r r c := by
  simp [Rep,Chart.anchor,Chart.x,Chart.v]; omega

theorem rep_valid {q r a d} (h : Rep q r a d) : Valid q r := by
  unfold Rep at h; unfold Valid; omega

theorem valid_rep {q r} (h : Valid q r) : ∃ a d, Rep q r a d := by
  unfold Valid at h
  let a := (q.x r-q.v r-2).toNat
  let d := (q.v r-3).toNat
  have ha : (a:Int)=q.x r-q.v r-2 := Int.toNat_of_nonneg (by omega)
  have hd : (d:Int)=q.v r-3 := Int.toNat_of_nonneg (by omega)
  refine ⟨a,d,?_⟩
  unfold Rep; omega

theorem rep_unique {q r a d A D} (h : Rep q r a d) (h' : Rep q r A D) :
    a=A ∧ d=D := by unfold Rep at *; omega

theorem high_iff {q r a d} (h : Rep q r a d) : High q r ↔ d+2≤a := by
  unfold High Rep at *; omega

theorem far_iff {q r a d} (h : Rep q r a d) : Far q r ↔ a<d ∧ 3*a+1≤d := by
  unfold Far Rep at *; omega

theorem terminal_iff {q r a d} (h : Rep q r a d) : Terminal q r ↔ a=d+1 := by
  unfold Terminal Rep at *; omega

theorem equal_iff {q r a d} (h : Rep q r a d) : Equal q r ↔ a=d := by
  unfold Equal Rep at *; omega

theorem middle_iff {q r a d} (h : Rep q r a d) : Middle q r ↔ a<d ∧ d<3*a+1 := by
  unfold Middle Rep at *; omega

private theorem high_x (q : Chart) (r : Int) : q.high.x r=q.x r+1 := by
  simp [Chart.high,Chart.x]; omega
private theorem high_v (q : Chart) (r : Int) : q.high.v r=2*q.v r := by
  simp [Chart.high,Chart.v,Int.mul_sub,Int.mul_assoc]
private theorem far_x (q : Chart) (r : Int) : q.far.x r=q.x r+6 := by
  simp [Chart.far,Chart.x]; omega
private theorem far_v (q : Chart) (r : Int) : q.far.v r=4*q.v r-3*q.x r+6 := by
  simp [Chart.far,Chart.x,Chart.v,Int.add_mul,Int.mul_sub,Int.mul_add,Int.mul_assoc]
  omega

theorem high_rep {q r a d} (h : Rep q r a d) (hg : d+2≤a) :
    Rep q.high r (a-d-2) (2*d+3) := by
  unfold Rep at *
  rw [high_x,high_v]
  omega

theorem far_rep {q r a d} (h : Rep q r a d) (hg : 3*a+1≤d) :
    Rep q.far r (4*a+6) (d-3*a) := by
  unfold Rep at *
  rw [far_x,far_v]
  omega

/-- The chart encodes exactly the chronological sequence of H/F letters. -/
inductive Letter where
  | high | far
  deriving Repr, DecidableEq

def Chart.next (q : Chart) : Letter → Chart
  | .high => q.high
  | .far => q.far

def Guard (q : Chart) (r : Int) : Letter → Prop
  | .high => High q r
  | .far => Far q r

def endChart (q : Chart) : List Letter → Chart
  | [] => q
  | z::w => endChart (q.next z) w

def Legal (q : Chart) (r : Int) : List Letter → Prop
  | [] => True
  | z::w => Guard q r z ∧ Legal (q.next z) r w

inductive Run : List Letter → Nat → Nat → Nat → Nat → Prop where
  | nil (a d : Nat) : Run [] a d a d
  | high {w : List Letter} {a d A D : Nat} (hg : d+2≤a)
      (tail : Run w (a-d-2) (2*d+3) A D) : Run (.high::w) a d A D
  | far {w : List Letter} {a d A D : Nat} (h1 : a<d) (h2 : 3*a+1≤d)
      (tail : Run w (4*a+6) (d-3*a) A D) : Run (.far::w) a d A D

theorem run_chart {q r w a d A D} (h : Rep q r a d) (hw : Run w a d A D) :
    Legal q r w ∧ Rep (endChart q w) r A D := by
  induction hw generalizing q with
  | nil => exact ⟨trivial,h⟩
  | high hg ht ih =>
      have hs := ih (high_rep h hg)
      exact ⟨⟨(high_iff h).mpr hg,hs.1⟩,hs.2⟩
  | far h1 h2 ht ih =>
      have hs := ih (far_rep h h2)
      exact ⟨⟨(far_iff h).mpr ⟨h1,h2⟩,hs.1⟩,hs.2⟩

theorem chart_run {q r w a d} (h : Rep q r a d) (hw : Legal q r w) :
    ∃ A D, Run w a d A D ∧ Rep (endChart q w) r A D := by
  induction w generalizing q a d with
  | nil => exact ⟨a,d,Run.nil a d,h⟩
  | cons z w ih =>
      cases z with
      | high =>
          have hg := (high_iff h).mp hw.1
          rcases ih (high_rep h hg) hw.2 with ⟨A,D,ht,hr⟩
          exact ⟨A,D,Run.high hg ht,hr⟩
      | far =>
          obtain ⟨h1,h2⟩ := (far_iff h).mp hw.1
          rcases ih (far_rep h h2) hw.2 with ⟨A,D,ht,hr⟩
          exact ⟨A,D,Run.far h1 h2 ht,hr⟩


/-- Every chart run is a literal finite sequence of source moves. -/
inductive SourceRun : Nat → Nat → Nat → Nat → Nat → Prop where
  | nil (a d : Nat) : SourceRun 0 a d a d
  | cons {n a d A D B C : Nat} : CounterMove a d A D →
      SourceRun n A D B C → SourceRun (n+1) a d B C

theorem run_source {w a d A D} (hw : Run w a d A D) : SourceRun w.length a d A D := by
  induction hw with
  | nil => exact SourceRun.nil _ _
  | high hg ht ih => exact SourceRun.cons (CounterMove.high _ _ hg) ih
  | far h1 h2 ht ih => exact SourceRun.cons (CounterMove.far _ _ h1 h2) ih

theorem anchor_run_iff {r c A D : Nat} {w : List Letter} :
    Run w r c A D ↔ Legal (Chart.anchor c) r w ∧ Rep (endChart (Chart.anchor c) w) r A D := by
  constructor
  · exact run_chart (anchor_rep r c)
  · rintro ⟨hl,hr⟩
    obtain ⟨B,C,hw,hrep⟩ := chart_run (anchor_rep r c) hl
    obtain ⟨rfl,rfl⟩ := rep_unique hr hrep
    exact hw

/-- Linear guard coefficients in the original anchor parameter. -/
def sh (q : Chart) : Int := 2*(q.m:Int)+1
def sf (q : Chart) : Int := 4*(q.m:Int)+3
def nh (q : Chart) : Int := 2*q.b-q.e
def nf (q : Chart) : Int := 4*q.b+2-3*q.e

theorem sh_pos (q : Chart) : 0<sh q := by unfold sh; omega
theorem sf_pos (q : Chart) : 0<sf q := by unfold sf; omega

theorem high_linear (q : Chart) (r : Int) : High q r ↔ nh q+1≤sh q*r := by
  unfold High nh sh Chart.x Chart.v
  rw [Int.add_mul,Int.mul_assoc,Int.one_mul]; omega

theorem far_linear (q : Chart) (r : Int) : Far q r ↔ sf q*r≤nf q := by
  unfold Far nf sf Chart.x Chart.v
  rw [Int.add_mul,Int.mul_assoc]; omega

theorem terminal_linear (q : Chart) (r : Int) : Terminal q r ↔ sh q*r=nh q := by
  unfold Terminal nh sh Chart.x Chart.v
  rw [Int.add_mul,Int.mul_assoc,Int.one_mul]; omega

theorem equal_linear (q : Chart) (r : Int) : Equal q r ↔ sh q*r=nh q-1 := by
  unfold Equal nh sh Chart.x Chart.v
  rw [Int.add_mul,Int.mul_assoc,Int.one_mul]; omega

theorem middle_linear (q : Chart) (r : Int) : Middle q r ↔ nf q+1≤sf q*r ∧ sh q*r≤nh q-2 := by
  unfold Middle nh nf sh sf Chart.x Chart.v
  rw [Int.add_mul,Int.mul_assoc,Int.add_mul,Int.mul_assoc,Int.one_mul]; omega

/-- Integer ceiling for a positive denominator. -/
def ceilDiv (n s : Int) : Int := -((-n)/s)

theorem ceilDiv_le_iff {n s r : Int} (hs : 0<s) : ceilDiv n s≤r ↔ n≤s*r := by
  unfold ceilDiv
  have he := Int.le_ediv_iff_mul_le (a:=-r) (b:=-n) hs
  rw [Int.neg_mul,Int.mul_comm r s] at he
  omega

theorem high_bound (q : Chart) (r : Int) : High q r ↔ ceilDiv (nh q+1) (sh q)≤r := by
  rw [high_linear,ceilDiv_le_iff (sh_pos q)]

theorem far_bound (q : Chart) (r : Int) : Far q r ↔ r≤nf q/sf q := by
  rw [far_linear,Int.le_ediv_iff_mul_le (sf_pos q),Int.mul_comm r]

theorem middle_bounds (q : Chart) (r : Int) : Middle q r ↔
    ceilDiv (nf q+1) (sf q)≤r ∧ r≤(nh q-2)/sh q := by
  rw [middle_linear,ceilDiv_le_iff (sf_pos q),Int.le_ediv_iff_mul_le (sh_pos q),Int.mul_comm r]

structure Bounds where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

def Bounds.mem (B : Bounds) (r : Int) : Prop := B.lo≤r ∧ r≤B.hi

def Bounds.clipHigh (B : Bounds) (q : Chart) : Bounds := ⟨max B.lo (ceilDiv (nh q+1) (sh q)),B.hi⟩
def Bounds.clipFar (B : Bounds) (q : Chart) : Bounds := ⟨B.lo,min B.hi (nf q/sf q)⟩
def Bounds.clipMiddle (B : Bounds) (q : Chart) : Bounds :=
  ⟨max B.lo (ceilDiv (nf q+1) (sf q)),min B.hi ((nh q-2)/sh q)⟩

theorem clipHigh_mem (B : Bounds) (q : Chart) (r : Int) :
    (B.clipHigh q).mem r ↔ B.mem r ∧ High q r := by
  simp only [Bounds.clipHigh,Bounds.mem,high_bound,Int.max_le]
  omega

theorem clipFar_mem (B : Bounds) (q : Chart) (r : Int) :
    (B.clipFar q).mem r ↔ B.mem r ∧ Far q r := by
  simp only [Bounds.clipFar,Bounds.mem,far_bound,Int.le_min]
  omega

theorem clipMiddle_mem (B : Bounds) (q : Chart) (r : Int) :
    (B.clipMiddle q).mem r ↔ B.mem r ∧ Middle q r := by
  simp only [Bounds.clipMiddle,Bounds.mem,middle_bounds,Int.max_le,Int.le_min]
  omega

def Bounds.clip (B : Bounds) (q : Chart) : Letter → Bounds
  | .high => B.clipHigh q
  | .far => B.clipFar q

def wordBounds (q : Chart) (B : Bounds) : List Letter → Bounds
  | [] => B
  | z::w => wordBounds (q.next z) (B.clip q z) w

/-- The exact legal input set of *any* finite H/F word inside an input interval
is the integer interval returned by this executable compiler. -/
theorem wordBounds_mem (q : Chart) (B : Bounds) (w : List Letter) (r : Int) :
    (wordBounds q B w).mem r ↔ B.mem r ∧ Legal q r w := by
  induction w generalizing q B with
  | nil => simp [wordBounds,Legal]
  | cons z w ih =>
      cases z with
      | high =>
          simp only [wordBounds,Legal,Chart.next,Bounds.clip,Guard,ih,clipHigh_mem]
          exact and_assoc
      | far =>
          simp only [wordBounds,Legal,Chart.next,Bounds.clip,Guard,ih,clipFar_mem]
          exact and_assoc

/-- End-to-end exact source semantics of the interval compiler. -/
theorem anchor_bounds_iff {B : Bounds} {w : List Letter} {r c : Nat} :
    (wordBounds (Chart.anchor c) B w).mem r ↔
      B.mem r ∧ ∃ A D, Run w r c A D := by
  rw [wordBounds_mem]
  constructor
  · rintro ⟨hb,hl⟩
    obtain ⟨A,D,hw,_⟩ := chart_run (anchor_rep r c) hl
    exact ⟨hb,A,D,hw⟩
  · rintro ⟨hb,A,D,hw⟩
    exact ⟨hb,(run_chart (anchor_rep r c) hw).1⟩

#print axioms run_source
#print axioms anchor_run_iff
#print axioms wordBounds_mem
#print axioms anchor_bounds_iff

/-- The only possible solution to a positive-slope affine equality. -/
def linearRoot (n s : Int) : Option Int := if n%s=0 then some (n/s) else none

theorem linearRoot_iff {n s r : Int} (hs : 0<s) :
    linearRoot n s=some r ↔ s*r=n := by
  unfold linearRoot
  constructor
  · intro h
    split at h
    · rename_i hm
      have hd := Int.dvd_iff_emod_eq_zero.mpr hm
      have he := Int.mul_ediv_cancel_of_dvd hd
      have hr := Option.some.inj h
      rw [hr] at he
      exact he
    · contradiction
  · intro h
    rw [←h]
    have hmod : (s*r)%s=0 := by simp
    rw [ite_eq_left hmod,Int.mul_ediv_cancel_left r (by omega)]

def terminalRoot (q : Chart) : Option Int := linearRoot (nh q) (sh q)
def equalRoot (q : Chart) : Option Int := linearRoot (nh q-1) (sh q)

theorem terminalRoot_iff (q : Chart) (r : Int) : terminalRoot q=some r ↔ Terminal q r := by
  rw [terminalRoot,linearRoot_iff (sh_pos q),terminal_linear]

theorem equalRoot_iff (q : Chart) (r : Int) : equalRoot q=some r ↔ Equal q r := by
  rw [equalRoot,linearRoot_iff (sh_pos q),equal_linear]

/-- The five branches partition the valid source chart, independently of
    the size of its coefficients or of the original anchor. -/
theorem branch_complete {q r} (_hv : Valid q r) :
    High q r ∨ Terminal q r ∨ Equal q r ∨ Far q r ∨ Middle q r := by
  unfold High Terminal Equal Far Middle Valid at *
  omega

/-- Positive affine slopes of the first counter after each reset. -/
def equalSlope (q : Chart) : Int := 2*((q.m:Int)+1)
def equalOffset (q : Chart) : Int := 2*q.e-2*q.b
def middleSlope (q : Chart) : Int := 4*((q.m:Int)+1)
def middleOffset (q : Chart) : Int := 4*q.e-4*q.b-2

def equalOutput (q : Chart) (r : Int) : Int := equalSlope q*r+equalOffset q
def middleOutput (q : Chart) (r : Int) : Int := middleSlope q*r+middleOffset q

def middleSecond (q : Chart) (r : Int) : Nat := if q.x r%2=1 then 2 else 1

theorem equalSlope_pos (q : Chart) : 0<equalSlope q := by unfold equalSlope; omega
theorem middleSlope_pos (q : Chart) : 0<middleSlope q := by unfold middleSlope; omega

theorem equalOutput_correct {q r a d} (hr : Rep q r a d) :
    equalOutput q r=(2*a+4:Nat) := by
  unfold equalOutput equalSlope equalOffset Rep Chart.x Chart.v at *
  rw [Int.mul_add,Int.mul_one,Int.add_mul,Int.mul_assoc]
  omega

theorem middleOutput_correct {q r a d} (hr : Rep q r a d) :
    middleOutput q r=(4*a+6:Nat) := by
  unfold middleOutput middleSlope middleOffset Rep Chart.x Chart.v at *
  rw [Int.mul_add,Int.mul_one,Int.add_mul,Int.mul_assoc]
  omega

theorem middleSecond_correct {q r a d} (hr : Rep q r a d) (hg : a<d) :
    middleSecond q r=(if (d-a)%2=0 then 2 else 1) := by
  unfold middleSecond Rep at *
  split <;> split <;> omega

/-- A reset is an exact source step. Its first counter is a strictly
    increasing affine function of the input anchor, and its second is
    determined by the source guard parity. -/
theorem equal_reset {q r a d} (hr : Rep q r a d) (hg : Equal q r) :
    ∃ R : Nat, CounterMove a d R 1 ∧ equalOutput q r=R := by
  have he := (equal_iff hr).mp hg
  subst d
  exact ⟨2*a+4,CounterMove.equal a,equalOutput_correct hr⟩

theorem middle_reset {q r a d} (hr : Rep q r a d) (hg : Middle q r) :
    ∃ R : Nat, CounterMove a d R (middleSecond q r) ∧ middleOutput q r=R := by
  obtain ⟨h1,h2⟩ := (middle_iff hr).mp hg
  refine ⟨4*a+6,?_,middleOutput_correct hr⟩
  rw [middleSecond_correct hr h1]
  split
  · exact CounterMove.middleEven _ _ h1 h2 ‹(d-a)%2=0›
  · exact CounterMove.middleOdd _ _ h1 h2 (by omega)

/-- Exact inverse of each affine reset branch at a specified target. -/
def equalPreimage (q : Chart) (target : Int) : Option Int :=
  linearRoot (target-equalOffset q) (equalSlope q)
def middlePreimage (q : Chart) (target : Int) : Option Int :=
  linearRoot (target-middleOffset q) (middleSlope q)

theorem equalPreimage_iff (q : Chart) (r target : Int) :
    equalPreimage q target=some r ↔ equalOutput q r=target := by
  rw [equalPreimage,linearRoot_iff (equalSlope_pos q)]
  unfold equalOutput
  omega

theorem middlePreimage_iff (q : Chart) (r target : Int) :
    middlePreimage q target=some r ↔ middleOutput q r=target := by
  rw [middlePreimage,linearRoot_iff (middleSlope_pos q)]
  unfold middleOutput
  omega

/-- A terminal chart identifies at most one initial anchor in any interval. -/
theorem terminal_unique {q r r'} (h : Terminal q r) (h' : Terminal q r') : r=r' := by
  have h1 := (terminalRoot_iff q r).mpr h
  have h2 := (terminalRoot_iff q r').mpr h'
  exact Option.some.inj (h1.symm.trans h2)

/-- Exact terminal membership and source realization for any anchor interval
    and any finite H/F word, requiring no individual state replay. -/
theorem anchor_terminal_iff {B : Bounds} {w : List Letter} {r c : Nat} :
    (B.mem r ∧ ∃ t, Run w r c (t+1) t) ↔
    (wordBounds (Chart.anchor c) B w).mem r ∧
      terminalRoot (endChart (Chart.anchor c) w)=some (r:Int) := by
  constructor
  · rintro ⟨hb,t,hw⟩
    have ⟨hl,hr⟩ := run_chart (anchor_rep r c) hw
    exact ⟨(wordBounds_mem _ _ _ _).mpr ⟨hb,hl⟩,
      (terminalRoot_iff _ _).mpr ((terminal_iff hr).mpr rfl)⟩
  · rintro ⟨hb,ht⟩
    obtain ⟨hb,hl⟩ := (wordBounds_mem _ _ _ _).mp hb
    obtain ⟨A,D,hw,hr⟩ := chart_run (anchor_rep r c) hl
    have ha := (terminal_iff hr).mp ((terminalRoot_iff _ _).mp ht)
    subst A
    exact ⟨hb,D,hw⟩

#print axioms terminalRoot_iff
#print axioms branch_complete
#print axioms equal_reset
#print axioms middle_reset
#print axioms equalPreimage_iff
#print axioms middlePreimage_iff
#print axioms anchor_terminal_iff
end BB6.Agent2F321AnchorChart
