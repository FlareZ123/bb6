import SourceCounter
import Lean.Elab.Tactic.Omega

/-! A finite, exact symbolic preimage calculus for every F321 source branch.
All guards and target predicates are represented over integer affine forms;
source configurations and their successors are still natural-number pairs. -/
namespace BB6.Agent2F321Presburger
open BB6.Agent31F321Density

structure Lin where
  u : Int
  v : Int
  k : Int
  deriving Repr, DecidableEq

def Lin.eval (l : Lin) (a d : Int) : Int := l.u*a+l.v*d+l.k

def Lin.subst (l p q : Lin) : Lin :=
  ⟨l.u*p.u+l.v*q.u,l.u*p.v+l.v*q.v,l.u*p.k+l.v*q.k+l.k⟩

theorem Lin.subst_eval (l p q : Lin) (a d : Int) :
    (l.subst p q).eval a d=l.eval (p.eval a d) (q.eval a d) := by
  simp only [Lin.subst,Lin.eval,Int.add_mul,Int.mul_add,Int.mul_assoc]
  omega

inductive Form where
  | le (l : Lin) -- 0 <= l
  | eq (l : Lin) -- l = 0
  | modEq (l : Lin) (m r : Int) -- l % m = r
  | and (p q : Form)
  | or (p q : Form)
  | not (p : Form)
  deriving Repr, DecidableEq

def Form.holds : Form → Int → Int → Prop
  | .le l, a,d => 0≤l.eval a d
  | .eq l, a,d => l.eval a d=0
  | .modEq l m r,a,d => l.eval a d % m=r
  | .and p q,a,d => p.holds a d ∧ q.holds a d
  | .or p q,a,d => p.holds a d ∨ q.holds a d
  | .not p,a,d => ¬p.holds a d

def Form.check : Form → Int → Int → Bool
  | .le l,a,d => decide (0≤l.eval a d)
  | .eq l,a,d => decide (l.eval a d=0)
  | .modEq l m r,a,d => decide (l.eval a d % m=r)
  | .and p q,a,d => p.check a d && q.check a d
  | .or p q,a,d => p.check a d || q.check a d
  | .not p,a,d => !(p.check a d)

theorem Form.check_iff (p : Form) (a d : Int) : p.check a d=true ↔ p.holds a d := by
  induction p <;> simp_all [Form.check,Form.holds]
  case not p ih => cases h : p.check a d <;> simp_all

def Form.subst (f : Form) (p q : Lin) : Form :=
  match f with
  | .le l => .le (l.subst p q)
  | .eq l => .eq (l.subst p q)
  | .modEq l m r => .modEq (l.subst p q) m r
  | .and f g => .and (f.subst p q) (g.subst p q)
  | .or f g => .or (f.subst p q) (g.subst p q)
  | .not f => .not (f.subst p q)

theorem Form.subst_iff (f : Form) (p q : Lin) (a d : Int) :
    (f.subst p q).holds a d ↔ f.holds (p.eval a d) (q.eval a d) := by
  induction f <;> simp_all [Form.subst,Form.holds,Lin.subst_eval]

inductive Branch where
  | high | equal | far | middleEven | middleOdd
  deriving Repr, DecidableEq

def Branch.guard : Branch → Form
  | .high => .le ⟨1,-1,-2⟩
  | .equal => .eq ⟨1,-1,0⟩
  | .far => .le ⟨-3,1,-1⟩
  | .middleEven => .and (.le ⟨-1,1,-1⟩) (.and (.le ⟨3,-1,0⟩) (.modEq ⟨-1,1,0⟩ 2 0))
  | .middleOdd => .and (.le ⟨-1,1,-1⟩) (.and (.le ⟨3,-1,0⟩) (.modEq ⟨-1,1,0⟩ 2 1))

def Branch.outA : Branch → Lin
  | .high => ⟨1,-1,-2⟩
  | .equal => ⟨2,0,4⟩
  | _ => ⟨4,0,6⟩

def Branch.outD : Branch → Lin
  | .high => ⟨0,2,3⟩
  | .far => ⟨-3,1,0⟩
  | .middleEven => ⟨0,0,2⟩
  | _ => ⟨0,0,1⟩

def Branch.realizes (b : Branch) (a d A D : Nat) : Prop :=
  b.guard.holds a d ∧ b.outA.eval a d=A ∧ b.outD.eval a d=D

theorem source_realizes {a d A D : Nat} (h : CounterMove a d A D) :
    ∃ b : Branch, b.realizes a d A D := by
  cases h with
  | high d hg => refine ⟨.high,?_⟩; simp [Branch.realizes,Branch.guard,Branch.outA,Branch.outD,Form.holds,Lin.eval]; omega
  | equal => refine ⟨.equal,?_⟩; simp [Branch.realizes,Branch.guard,Branch.outA,Branch.outD,Form.holds,Lin.eval]; omega
  | far d h1 h2 => refine ⟨.far,?_⟩; simp [Branch.realizes,Branch.guard,Branch.outA,Branch.outD,Form.holds,Lin.eval]; omega
  | middleEven d h1 h2 hp => refine ⟨.middleEven,?_⟩; simp [Branch.realizes,Branch.guard,Branch.outA,Branch.outD,Form.holds,Lin.eval]; omega
  | middleOdd d h1 h2 hp => refine ⟨.middleOdd,?_⟩; simp [Branch.realizes,Branch.guard,Branch.outA,Branch.outD,Form.holds,Lin.eval]; omega

theorem realizes_source {b a d A D} (h : Branch.realizes b a d A D) : CounterMove a d A D := by
  cases b <;> simp [Branch.realizes,Branch.guard,Branch.outA,Branch.outD,Form.holds,Lin.eval] at h
  · have hA : A=a-d-2 := by omega
    have hD : D=2*d+3 := by omega
    subst A; subst D
    exact CounterMove.high a d (by omega)
  · have hd : d=a := by omega
    have hA : A=2*a+4 := by omega
    have hD : D=1 := by omega
    subst d; subst A; subst D
    exact CounterMove.equal a
  · have hA : A=4*a+6 := by omega
    have hD : D=d-3*a := by omega
    subst A; subst D
    exact CounterMove.far a d (by omega) (by omega)
  · have hA : A=4*a+6 := by omega
    have hD : D=2 := by omega
    subst A; subst D
    exact CounterMove.middleEven a d (by omega) (by omega) (by omega)
  · have hA : A=4*a+6 := by omega
    have hD : D=1 := by omega
    subst A; subst D
    exact CounterMove.middleOdd a d (by omega) (by omega) (by omega)

/-- Every guarded affine source output is natural. -/
theorem guarded_natural (b : Branch) (a d : Nat) (h : b.guard.holds a d) :
    0≤b.outA.eval a d ∧ 0≤b.outD.eval a d := by
  cases b <;> simp [Branch.guard,Branch.outA,Branch.outD,Form.holds,Lin.eval] at h ⊢ <;> omega

def Branch.pull (b : Branch) (f : Form) : Form :=
  .and b.guard (f.subst b.outA b.outD)

theorem branch_pull_iff (b : Branch) (f : Form) (a d : Nat) :
    (b.pull f).holds a d ↔ ∃ A D : Nat, b.realizes a d A D ∧ f.holds A D := by
  simp only [Branch.pull,Form.holds,Form.subst_iff]
  constructor
  · rintro ⟨hg,hf⟩
    obtain ⟨ha,hd⟩ := guarded_natural b a d hg
    let A := (b.outA.eval a d).toNat
    let D := (b.outD.eval a d).toNat
    have hA : (A:Int)=b.outA.eval a d := Int.toNat_of_nonneg ha
    have hD : (D:Int)=b.outD.eval a d := Int.toNat_of_nonneg hd
    refine ⟨A,D,⟨hg,hA.symm,hD.symm⟩,?_⟩
    rw [hA,hD]; exact hf
  · rintro ⟨A,D,⟨hg,hA,hD⟩,hf⟩
    exact ⟨hg,by rwa [hA,hD]⟩

def pre (f : Form) : Form :=
  .or (Branch.high.pull f) (.or (Branch.equal.pull f) (.or (Branch.far.pull f)
    (.or (Branch.middleEven.pull f) (Branch.middleOdd.pull f))))

theorem pre_iff (f : Form) (a d : Nat) :
    (pre f).holds a d ↔ ∃ A D : Nat, CounterMove a d A D ∧ f.holds A D := by
  simp only [pre,Form.holds,branch_pull_iff]
  constructor
  · rintro (h | h | h | h | h) <;> obtain ⟨A,D,hr,hf⟩ := h <;> exact ⟨A,D,realizes_source hr,hf⟩
  · rintro ⟨A,D,hm,hf⟩
    obtain ⟨b,hb⟩ := source_realizes hm
    cases b
    · exact Or.inl ⟨A,D,hb,hf⟩
    · exact Or.inr (Or.inl ⟨A,D,hb,hf⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨A,D,hb,hf⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨A,D,hb,hf⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨A,D,hb,hf⟩)))

inductive Path : Nat → Nat → Nat → Nat → Nat → Prop where
  | nil (a d : Nat) : Path 0 a d a d
  | cons {n a d A D B C : Nat} : CounterMove a d A D → Path n A D B C → Path (n+1) a d B C

def preN : Nat → Form → Form
  | 0,f => f
  | n+1,f => pre (preN n f)

theorem preN_iff (n : Nat) (f : Form) (a d : Nat) :
    (preN n f).holds a d ↔ ∃ A D : Nat, Path n a d A D ∧ f.holds A D := by
  induction n generalizing a d with
  | zero =>
      constructor
      · intro h; exact ⟨a,d,Path.nil a d,h⟩
      · rintro ⟨A,D,hp,hf⟩; cases hp; exact hf
  | succ n ih =>
      simp only [preN,pre_iff]
      constructor
      · rintro ⟨A,D,hm,hf⟩
        obtain ⟨B,C,hp,hf⟩ := (ih A D).mp hf
        exact ⟨B,C,Path.cons hm hp,hf⟩
      · rintro ⟨B,C,hp,hf⟩
        cases hp with
        | cons hm ht => exact ⟨_,_,hm,(ih _ _).mpr ⟨B,C,ht,hf⟩⟩

/-- One source-level terminal gate; no cutoff is imposed on its parameter. -/
def terminal : Form := .eq ⟨1,-1,-1⟩
theorem terminal_iff (a d : Nat) : terminal.holds a d ↔ a=d+1 := by
  simp [terminal,Form.holds,Lin.eval]; omega

/-- Source safety via any inductive symbolic set.  The closure premise
can itself be discharged using exact preimage formulas. -/
theorem invariant_avoids_terminal (safe : Form)
    (hinit : safe.holds 1 1)
    (hclose : ∀ a d : Nat, safe.holds a d → ¬(pre (.not safe)).holds a d)
    (hdisj : ∀ a d : Nat, safe.holds a d → ¬terminal.holds a d)
    {n A D : Nat} (hp : Path n 1 1 A D) : A≠D+1 := by
  have hs : ∀ {m a d B C : Nat}, Path m a d B C → safe.holds a d → safe.holds B C := by
    intro m a d B C hpath
    induction hpath with
    | nil => exact fun h => h
    | cons hm ht ih =>
      intro h
      apply ih
      apply Classical.byContradiction
      intro hn
      exact hclose _ _ h ((pre_iff _ _ _).mpr ⟨_,_,hm,hn⟩)
  exact fun he => hdisj A D (hs hp hinit) ((terminal_iff A D).mpr he)

/-- Pull back an arbitrary target set whose second coordinate is prescribed.
Unlike the earlier large-second inverse, this keeps the entire reset fan-in. -/
def anchorTarget (first : Form) (c : Nat) : Form :=
  .and first (.eq ⟨0,1,-(c:Int)⟩)

theorem anchor_pre_iff (first : Form) (a d c : Nat) (hc : c=1 ∨ c=2) :
    (pre (anchorTarget first c)).holds a d ↔
      (c=1 ∧ a=d ∧ first.holds (2*a+4:Nat) 1) ∨
      (d=3*a+c ∧ first.holds (4*a+6:Nat) c) ∨
      (a<d ∧ d≤3*a ∧
       ((c=1 ∧ (d-a)%2=1) ∨ (c=2 ∧ (d-a)%2=0)) ∧
       first.holds (4*a+6:Nat) c) := by
  rw [pre_iff]
  constructor
  · rintro ⟨A,D,hm,hf⟩
    simp only [anchorTarget,Form.holds,Lin.eval,Int.zero_mul,Int.one_mul,Int.zero_add] at hf
    have hD : D=c := by omega
    subst D
    cases hm with
    | high d hg => omega
    | equal => exact Or.inl ⟨rfl,rfl,hf.1⟩
    | far d h1 h2 => exact Or.inr (Or.inl ⟨by omega,hf.1⟩)
    | middleEven d h1 h2 hp => exact Or.inr (Or.inr ⟨h1,by omega,Or.inr ⟨rfl,hp⟩,hf.1⟩)
    | middleOdd d h1 h2 hp => exact Or.inr (Or.inr ⟨h1,by omega,Or.inl ⟨rfl,hp⟩,hf.1⟩)
  · rintro (⟨rfl,rfl,hf⟩ | ⟨hd,hf⟩ | ⟨h1,h2,hpar,hf⟩)
    · exact ⟨2*a+4,1,CounterMove.equal a, hf, by simp [Form.holds,Lin.eval] <;> omega⟩
    · have hm := CounterMove.far a d (by omega) (by omega)
      have he : d-3*a=c := by omega
      rw [he] at hm
      exact ⟨4*a+6,c,hm,hf,by simp [Form.holds,Lin.eval] <;> omega⟩
    · rcases hpar with ⟨rfl,hp⟩ | ⟨rfl,hp⟩
      · exact ⟨4*a+6,1,CounterMove.middleOdd a d h1 (by omega) hp,hf,by simp [Form.holds,Lin.eval] <;> omega⟩
      · exact ⟨4*a+6,2,CounterMove.middleEven a d h1 (by omega) hp,hf,by simp [Form.holds,Lin.eval] <;> omega⟩

/-- Every path consumes at least one unit of counter sum per transition. -/
theorem path_rank {n a d A D} (h : Path n a d A D) : a+d+n≤A+D := by
  induction h with
  | nil => omega
  | cons hm ht ih => have hs := counter_sum_strict hm; omega

/-- Bounded symbolic union, exactly all paths of length at most fuel. -/
def preWithin : Nat → Form → Form
  | 0,f => f
  | n+1,f => .or f (pre (preWithin n f))

theorem preWithin_iff (n : Nat) (f : Form) (a d : Nat) :
    (preWithin n f).holds a d ↔ ∃ k≤n, ∃ A D : Nat, Path k a d A D ∧ f.holds A D := by
  induction n generalizing a d with
  | zero =>
      constructor
      · intro h; exact ⟨0,Nat.zero_le _,a,d,Path.nil a d,h⟩
      · rintro ⟨k,hk,A,D,hp,hf⟩
        have he : k=0 := by omega
        subst k; cases hp; exact hf
  | succ n ih =>
      simp only [preWithin,Form.holds,pre_iff]
      constructor
      · rintro (hf | ⟨A,D,hm,hf⟩)
        · exact ⟨0,Nat.zero_le _,a,d,Path.nil a d,hf⟩
        · obtain ⟨k,hk,B,C,hp,hf⟩ := (ih A D).mp hf
          exact ⟨k+1,by omega,B,C,Path.cons hm hp,hf⟩
      · rintro ⟨k,hk,A,D,hp,hf⟩
        cases hp with
        | nil => exact Or.inl hf
        | cons hm ht => exact Or.inr ⟨_,_,hm,(ih _ _).mpr ⟨_,by omega,A,D,ht,hf⟩⟩

/-- Rank-bounded target families have an exact all-time backward decision,
without any bound on the input or on possible executions outside the target. -/
theorem bounded_target_all_time (f : Form) (N a d : Nat)
    (hbound : ∀ A D : Nat, f.holds A D → A+D≤N) :
    (preWithin (N-(a+d)) f).holds a d ↔ ∃ k A D : Nat, Path k a d A D ∧ f.holds A D := by
  rw [preWithin_iff]
  constructor
  · rintro ⟨k,_,A,D,hp,hf⟩; exact ⟨k,A,D,hp,hf⟩
  · rintro ⟨k,A,D,hp,hf⟩
    have hr := path_rank hp
    have hb := hbound A D hf
    exact ⟨k,by omega,A,D,hp,hf⟩

/-- Backward-closed symbolic overapproximations certify all-time exclusion of
an entire target, with no finite-depth or finite-parameter hypothesis. -/
theorem backward_barrier (target bad : Form)
    (hinit : ¬bad.holds 1 1)
    (hcontain : ∀ a d : Nat, target.holds a d → bad.holds a d)
    (hclosed : ∀ a d : Nat, (pre bad).holds a d → bad.holds a d)
    {n A D : Nat} (hp : Path n 1 1 A D) : ¬target.holds A D := by
  have hb : ∀ {m a d B C : Nat}, Path m a d B C → bad.holds B C → bad.holds a d := by
    intro m a d B C hpath
    induction hpath with
    | nil => exact fun h => h
    | cons hm ht ih =>
      intro h
      exact hclosed _ _ ((pre_iff _ _ _).mpr ⟨_,_,hm,ih h⟩)
  exact fun h => hinit (hb hp (hcontain A D h))

#print axioms Form.subst_iff
#print axioms pre_iff
#print axioms preN_iff
#print axioms invariant_avoids_terminal
#print axioms anchor_pre_iff
#print axioms bounded_target_all_time
#print axioms backward_barrier
end BB6.Agent2F321Presburger
