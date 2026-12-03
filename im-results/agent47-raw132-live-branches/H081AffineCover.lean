import H081AffineTrace

namespace BB6Coverage.Agent47H081.Affine
open BB6Coverage Agent31Pump

/-- Subdivide the parameter x into its two parity classes. -/
def Cell.splitN (c : Cell) (odd : Bool) : Cell :=
  ⟨c.n0+(if odd then c.ns else 0),2*c.ns,c.m0,c.ms⟩

/-- Subdivide the parameter y into its two parity classes. -/
def Cell.splitM (c : Cell) (odd : Bool) : Cell :=
  ⟨c.n0,c.ns,c.m0+(if odd then c.ms else 0),2*c.ms⟩

/-- Peel the zero slice from a nonnegative parameter. The branch
contains only a finite interval of the other parameter on the cone. -/
def Cell.zeroN (c : Cell) : Cell := ⟨c.n0,0,c.m0,c.ms⟩
def Cell.zeroM (c : Cell) : Cell := ⟨c.n0,c.ns,c.m0,0⟩
def Cell.succN (c : Cell) : Cell := ⟨c.n0+c.ns,c.ns,c.m0,c.ms⟩
def Cell.succM (c : Cell) : Cell := ⟨c.n0,c.ns,c.m0+c.ms,c.ms⟩

/-- Empty cells may be certified when a fixed axis makes the cone's
upper bound impossible, or both axes are fixed outside the cone. -/
def Cell.emptyCheck (c : Cell) : Bool :=
  decide ((c.ns=0 ∧ 3*c.n0+9<c.m0) ∨
    (c.ms=0 ∧ 13*c.m0+9<3*c.n0) ∨
    (c.ns=0 ∧ c.ms=0 ∧ ¬(0<c.n0 ∧ 0<c.m0 ∧ c.m0%3=0 ∧ 100≤c.n0+c.m0 ∧ c.m0≤3*c.n0+9 ∧ 3*c.n0≤13*c.m0+9)))

theorem emptyCheck_sound (c : Cell) (h : c.emptyCheck=true)
    (x y : Nat) : ¬BalancedPair (c.n0+c.ns*x) (c.m0+c.ms*y) := by
  have he : (c.ns=0 ∧ 3*c.n0+9<c.m0) ∨
    (c.ms=0 ∧ 13*c.m0+9<3*c.n0) ∨
    (c.ns=0 ∧ c.ms=0 ∧ ¬(0<c.n0 ∧ 0<c.m0 ∧ c.m0%3=0 ∧ 100≤c.n0+c.m0 ∧ c.m0≤3*c.n0+9 ∧ 3*c.n0≤13*c.m0+9)) := of_decide_eq_true h
  intro hb
  rcases he with ⟨hn,hm⟩|⟨hm,hn⟩|⟨hn,hm,hb'⟩
  · rw [hn,Nat.zero_mul,Nat.add_zero] at hb
    unfold BalancedPair at hb
    omega
  · rw [hm,Nat.zero_mul,Nat.add_zero] at hb
    unfold BalancedPair at hb
    omega
  · rw [hn,hm,Nat.zero_mul,Nat.zero_mul,Nat.add_zero,Nat.add_zero] at hb
    exact hb' hb

inductive CoverTree where
  | openLeaf
  | dead
  | leaf (cert : Certificate)
  | splitN (lo hi : CoverTree)
  | splitM (lo hi : CoverTree)
  | peelN (zero rest : CoverTree)
  | peelM (zero rest : CoverTree)
  deriving Repr

/-- Open leaves explicitly assert nothing. Each checked leaf must be a
certificate for the exact arithmetic cell reached by the partition. -/
def CoverTree.check (c : Cell) : CoverTree → Bool
  | .openLeaf => true
  | .dead => c.emptyCheck
  | .leaf cert => decide (cert.cell=c) && cert.check
  | .splitN lo hi => lo.check (c.splitN false) && hi.check (c.splitN true)
  | .splitM lo hi => lo.check (c.splitM false) && hi.check (c.splitM true)
  | .peelN z s => z.check c.zeroN && s.check c.succN
  | .peelM z s => z.check c.zeroM && s.check c.succM

def CoverTree.covered (x y : Nat) : CoverTree → Bool
  | .openLeaf => false
  | .dead => true
  | .leaf _ => true
  | .splitN lo hi => if x%2=0 then lo.covered (x/2) y else hi.covered (x/2) y
  | .splitM lo hi => if y%2=0 then lo.covered x (y/2) else hi.covered x (y/2)
  | .peelN z s => if x=0 then z.covered 0 y else s.covered (x-1) y
  | .peelM z s => if y=0 then z.covered x 0 else s.covered x (y-1)

def PairReturn (n m : Nat) : Prop :=
  ∃ k a b, 0<k ∧ BalancedPair a b ∧
    LiveAt k (sect [] 1 [n,m]) (sect [] 1 [a,b])

theorem splitN_same (c : Cell) (x : Nat) :
    (c.splitN (x%2≠0)).n0 + (c.splitN (x%2≠0)).ns*(x/2)=c.n0+c.ns*x := by
  have hx : x=2*(x/2)+x%2 := by omega
  by_cases he : x%2=0
  · have hh : x=2*(x/2) := by omega
    simp only [Cell.splitN,he,ne_eq,not_true_eq_false,decide_false, Bool.false_eq_true,ite_false,Nat.add_zero,Nat.mul_assoc]
    rw [Nat.mul_left_comm 2 c.ns (x/2),← hh]
  · have hh : x=2*(x/2)+1 := by omega
    simp only [Cell.splitN,he,ne_eq,not_false_eq_true,decide_true,ite_true]
    calc
      c.n0+c.ns+2*c.ns*(x/2) = c.n0+c.ns*(2*(x/2)+1) := by
        rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm c.ns 2]
        omega
      _ = c.n0+c.ns*x := by rw [← hh]

theorem splitM_same (c : Cell) (y : Nat) :
    (c.splitM (y%2≠0)).m0 + (c.splitM (y%2≠0)).ms*(y/2)=c.m0+c.ms*y := by
  have h := splitN_same ⟨c.m0,c.ms,0,0⟩ y
  simpa only [Cell.splitN,Cell.splitM] using h

theorem cover_sound (t : CoverTree) (c : Cell) (x y : Nat)
    (ht : t.check c=true) (hc : t.covered x y=true)
    (hb : BalancedPair (c.n0+c.ns*x) (c.m0+c.ms*y)) :
    PairReturn (c.n0+c.ns*x) (c.m0+c.ms*y) := by
  induction t generalizing c x y with
  | openLeaf => simp [CoverTree.covered] at hc
  | dead => exact False.elim (emptyCheck_sound c ht x y hb)
  | leaf cert =>
    simp only [CoverTree.check,Bool.and_eq_true] at ht
    have he : cert.cell=c := of_decide_eq_true ht.1
    unfold PairReturn
    have h := checked_cell_return cert ht.2 x y (by simpa only [he] using hb)
    simpa only [he] using h
  | splitN lo hi il ih =>
    simp only [CoverTree.check,Bool.and_eq_true] at ht
    have hn := splitN_same c x
    by_cases he : x%2=0
    · simp [he] at hn
      simp only [CoverTree.covered,he,ite_true] at hc
      have hh := il (c.splitN false) (x/2) y ht.1 hc
      rw [hn] at hh
      exact hh hb
    · simp [he] at hn
      simp only [CoverTree.covered,he,ite_false] at hc
      have hh := ih (c.splitN true) (x/2) y ht.2 hc
      rw [hn] at hh
      exact hh hb
  | splitM lo hi il ih =>
    simp only [CoverTree.check,Bool.and_eq_true] at ht
    have hm := splitM_same c y
    by_cases he : y%2=0
    · simp [he] at hm
      simp only [CoverTree.covered,he,ite_true] at hc
      have hh := il (c.splitM false) x (y/2) ht.1 hc
      rw [hm] at hh
      exact hh hb
    · simp [he] at hm
      simp only [CoverTree.covered,he,ite_false] at hc
      have hh := ih (c.splitM true) x (y/2) ht.2 hc
      rw [hm] at hh
      exact hh hb
  | peelN z s iz is =>
    simp only [CoverTree.check,Bool.and_eq_true] at ht
    by_cases he : x=0
    · subst x
      simp only [CoverTree.covered,ite_true] at hc
      simpa only [Cell.zeroN,Nat.mul_zero,Nat.add_zero] using iz c.zeroN 0 y ht.1 hc (by simpa only [Cell.zeroN,Nat.mul_zero,Nat.add_zero] using hb)
    · simp only [CoverTree.covered,he,ite_false] at hc
      have hnx : c.succN.n0+c.succN.ns*(x-1)=c.n0+c.ns*x := by
        have hx : x=(x-1)+1 := by omega
        simp only [Cell.succN]
        conv => rhs; rw [hx,Nat.mul_add,Nat.mul_one]
        omega
      have hh := is c.succN (x-1) y ht.2 hc
      rw [hnx] at hh
      exact hh hb
  | peelM z s iz is =>
    simp only [CoverTree.check,Bool.and_eq_true] at ht
    by_cases he : y=0
    · subst y
      simp only [CoverTree.covered,ite_true] at hc
      simpa only [Cell.zeroM,Nat.mul_zero,Nat.add_zero] using iz c.zeroM x 0 ht.1 hc (by simpa only [Cell.zeroM,Nat.mul_zero,Nat.add_zero] using hb)
    · simp only [CoverTree.covered,he,ite_false] at hc
      have hmy : c.succM.m0+c.succM.ms*(y-1)=c.m0+c.ms*y := by
        have hy : y=(y-1)+1 := by omega
        simp only [Cell.succM]
        conv => rhs; rw [hy,Nat.mul_add,Nat.mul_one]
        omega
      have hh := is c.succM x (y-1) ht.2 hc
      rw [hmy] at hh
      exact hh hb

/-- The arithmetic cone implies the original full lattice is covered by
n=23+x, m=21+3y, x,y>=0. -/
def rootCell : Cell := ⟨23,1,21,3⟩

theorem root_cell_repr (n m : Nat) (hb : BalancedPair n m) :
    n=rootCell.n0+rootCell.ns*(n-23) ∧ m=rootCell.m0+rootCell.ms*((m-21)/3) := by
  unfold BalancedPair at hb
  change n=23+1*(n-23) ∧ m=21+3*((m-21)/3)
  constructor <;> omega

theorem root_covered_return (t : CoverTree) (ht : t.check rootCell=true)
    (n m : Nat) (hb : BalancedPair n m)
    (hc : t.covered (n-23) ((m-21)/3)=true) : PairReturn n m := by
  obtain ⟨hn,hm⟩ := root_cell_repr n m hb
  have hb' : BalancedPair (rootCell.n0+rootCell.ns*(n-23))
    (rootCell.m0+rootCell.ms*((m-21)/3)) := by rwa [← hn,← hm]
  have h := cover_sound t rootCell (n-23) ((m-21)/3) ht hc hb'
  rwa [← hn,← hm] at h

def CoverTree.closed : CoverTree → Bool
  | .openLeaf => false
  | .dead => true
  | .leaf _ => true
  | .splitN lo hi | .splitM lo hi | .peelN lo hi | .peelM lo hi => lo.closed && hi.closed

theorem closed_covered (t : CoverTree) (h : t.closed=true) (x y : Nat) :
    t.covered x y=true := by
  induction t generalizing x y with
  | openLeaf => contradiction
  | dead => rfl
  | leaf _ => rfl
  | splitN lo hi il ih =>
    simp only [CoverTree.closed,Bool.and_eq_true] at h
    simp only [CoverTree.covered]
    split
    · exact il h.1 _ _
    · exact ih h.2 _ _
  | splitM lo hi il ih =>
    simp only [CoverTree.closed,Bool.and_eq_true] at h
    simp only [CoverTree.covered]
    split
    · exact il h.1 _ _
    · exact ih h.2 _ _
  | peelN lo hi il ih =>
    simp only [CoverTree.closed,Bool.and_eq_true] at h
    simp only [CoverTree.covered]
    split
    · exact il h.1 _ _
    · exact ih h.2 _ _
  | peelM lo hi il ih =>
    simp only [CoverTree.closed,Bool.and_eq_true] at h
    simp only [CoverTree.covered]
    split
    · exact il h.1 _ _
    · exact ih h.2 _ _

/-- A partial checked tree discharges all its leaves. Only the exact
uncovered cylinders remain as an explicit arithmetic obligation. -/
theorem never_of_affine_uncovered (t : CoverTree) (ht : t.check rootCell=true)
    (hopen : ∀ n m, BalancedPair n m →
      t.covered (n-23) ((m-21)/3)=false → PairReturn n m)
    (machine : Machine) (hm : compatible p machine) : NeverHalts machine := by
  apply never_of_hard_balanced_closure _ machine hm
  intro n m hb hn hm'
  cases he : t.covered (n-23) ((m-21)/3)
  · exact hopen n m hb he
  · exact root_covered_return t ht n m hb he

theorem never_of_closed_affine_tree (t : CoverTree) (ht : t.check rootCell=true)
    (hc : t.closed=true) (machine : Machine) (hm : compatible p machine) :
    NeverHalts machine := by
  apply never_of_affine_uncovered t ht _ machine hm
  intro n m hb he
  rw [closed_covered t hc] at he
  contradiction

#print axioms cover_sound
#print axioms never_of_closed_affine_tree
#print axioms root_covered_return
end BB6Coverage.Agent47H081.Affine
