import SourceCounter
import Lean.Elab.Tactic.Omega

/-! Exact inverse arithmetic-progression representation of F321 source moves.
The parameter is integral; a bounded interval can be retained without
enumerating its points. Source guards are explicit in every equivalence. -/
namespace BB6.Agent2F321InverseLines
open BB6.Agent31F321Density

structure Line where
  a : Int
  d : Int
  u : Int
  v : Int
  deriving Repr, DecidableEq

def Line.A (p : Line) (t : Int) : Int := p.a+p.u*t
def Line.D (p : Line) (t : Int) : Int := p.d+p.v*t
def Point (p : Line) (t : Int) (a d : Nat) : Prop :=
  p.A t=a ∧ p.D t=d

/-- Restrict the old parameter to a residue class t=m*s+j. -/
def Line.refine (p : Line) (m j : Int) : Line :=
  ⟨p.A j,p.D j,p.u*m,p.v*m⟩

theorem refine_A (p : Line) (m j s : Int) :
    (p.refine m j).A s=p.A (m*s+j) := by
  simp only [Line.refine,Line.A,Int.mul_add,Int.mul_assoc]
  omega

theorem refine_D (p : Line) (m j s : Int) :
    (p.refine m j).D s=p.D (m*s+j) := by
  simp only [Line.refine,Line.D,Int.mul_add,Int.mul_assoc]
  omega

/-- Inverse High on the residue class of the old parameter modulo two. -/
def Line.high (p : Line) (j : Int) : Line :=
  ⟨p.A j+(p.D j+1)/2,(p.D j-3)/2,2*p.u+p.v,p.v⟩

/-- Inverse Far on the residue class of the old parameter modulo four. -/
def Line.far (p : Line) (j : Int) : Line :=
  ⟨(p.A j-6)/4,p.D j+3*((p.A j-6)/4),p.u,4*p.v+3*p.u⟩

private theorem high_coords (p : Line) (j s : Int) (hj : p.D j%2=1) :
    2*(p.high j).A s=2*p.A (2*s+j)+p.D (2*s+j)+1 ∧
    2*(p.high j).D s=p.D (2*s+j)-3 := by
  rw [←refine_A,←refine_D]
  simp only [Line.high,Line.refine,Line.A,Line.D,Int.mul_add,Int.add_mul,Int.mul_assoc]
  rw [show p.u*(2*s)=2*(p.u*s) by ac_rfl,show p.v*(2*s)=2*(p.v*s) by ac_rfl]
  unfold Line.D at hj
  omega

private theorem far_coords (p : Line) (j s : Int) (hj : p.A j%4=2) :
    4*(p.far j).A s=p.A (4*s+j)-6 ∧
    (p.far j).D s=p.D (4*s+j)+3*(p.far j).A s := by
  rw [←refine_A,←refine_D]
  simp only [Line.far,Line.refine,Line.A,Line.D,Int.mul_add,Int.add_mul,Int.mul_assoc]
  rw [show p.u*(4*s)=4*(p.u*s) by ac_rfl,show p.v*(4*s)=4*(p.v*s) by ac_rfl]
  unfold Line.A at hj
  omega

/-- Exact inverse High slice: only odd endpoint second coordinates can occur.
The natural source-point guard prevents negative output first coordinates. -/
theorem high_slice_iff (p : Line) (j s : Int) (hj : p.D j%2=1) (a d : Nat) :
    Point (p.high j) s a d ∧ d+2≤a ↔
    Point p (2*s+j) (a-d-2) (2*d+3) ∧ d+2≤a := by
  have h := high_coords p j s hj
  unfold Point
  omega

/-- Exact inverse Far slice: only endpoint first coordinates 2 mod 4 occur.
The source guard prevents a nonpositive output second coordinate. -/
theorem far_slice_iff (p : Line) (j s : Int) (hj : p.A j%4=2) (a d : Nat) :
    Point (p.far j) s a d ∧ 3*a+1≤d ↔
    Point p (4*s+j) (4*a+6) (d-3*a) ∧ 3*a+1≤d := by
  have h := far_coords p j s hj
  unfold Point
  omega

private theorem D_parity (p : Line) (j s : Int) :
    p.D (2*s+j)%2=p.D j%2 := by
  rw [←refine_D]
  simp only [Line.refine,Line.D,Int.mul_assoc]
  rw [show p.v*(2*s)=2*(p.v*s) by ac_rfl]
  omega

private theorem A_mod4 (p : Line) (j s : Int) :
    p.A (4*s+j)%4=p.A j%4 := by
  rw [←refine_A]
  simp only [Line.refine,Line.A,Int.mul_assoc]
  rw [show p.u*(4*s)=4*(p.u*s) by ac_rfl]
  omega

/-- A bounded family of large-second targets, represented by a single line
and an inclusive integral parameter interval. -/
def Target (p : Line) (lo hi : Int) (A D : Nat) : Prop :=
  ∃ t : Int, lo≤t ∧ t≤hi ∧ Point p t A D ∧ 3≤D

/-- Pullback is a union of at most two High and four Far slices. Each slice
has affine coordinates, a linear parameter interval, and linear guards. -/
theorem large_pullback_iff (p : Line) (lo hi : Int) (a d : Nat) :
    (∃ A D, Target p lo hi A D ∧ CounterMove a d A D) ↔
    (∃ j s : Int, 0≤j ∧ j<2 ∧ p.D j%2=1 ∧ lo≤2*s+j ∧ 2*s+j≤hi ∧
      Point (p.high j) s a d ∧ d+2≤a) ∨
    (∃ j s : Int, 0≤j ∧ j<4 ∧ p.A j%4=2 ∧ lo≤4*s+j ∧ 4*s+j≤hi ∧
      Point (p.far j) s a d ∧ 3*a+3≤d) := by
  constructor
  · rintro ⟨A,D,⟨t,hlo,hhi,hp,hD⟩,hm⟩
    rcases large_second_only_high_far hm hD with hh | hf
    · left
      let j := t%2
      let s := t/2
      have ht : t=2*s+j := by dsimp [j,s]; omega
      have hj : p.D j%2=1 := by
        rw [←D_parity p j s,←ht,hp.2]
        omega
      refine ⟨j,s,by dsimp [j]; omega,by dsimp [j]; omega,hj,by omega,by omega,?_⟩
      apply (high_slice_iff p j s hj a d).mpr
      have hA : a-d-2=A := by omega
      have hD' : 2*d+3=D := by omega
      rw [hA,hD',←ht]
      exact ⟨hp,by omega⟩
    · right
      let j := t%4
      let s := t/4
      have ht : t=4*s+j := by dsimp [j,s]; omega
      have hj : p.A j%4=2 := by
        rw [←A_mod4 p j s,←ht,hp.1]
        omega
      refine ⟨j,s,by dsimp [j]; omega,by dsimp [j]; omega,hj,by omega,by omega,?_,by omega⟩
      apply ((far_slice_iff p j s hj a d).mpr ?_).1
      have hA : 4*a+6=A := by omega
      have hD' : d-3*a=D := by omega
      rw [hA,hD',←ht]
      exact ⟨hp,by omega⟩
  · rintro (⟨j,s,_,_,hj,hlo,hhi,hp,hg⟩ | ⟨j,s,_,_,hj,hlo,hhi,hp,hg⟩)
    · refine ⟨a-d-2,2*d+3,⟨2*s+j,hlo,hhi,?_,by omega⟩,CounterMove.high a d hg⟩
      exact ((high_slice_iff p j s hj a d).mp ⟨hp,hg⟩).1
    · refine ⟨4*a+6,d-3*a,⟨4*s+j,hlo,hhi,?_,by omega⟩,CounterMove.far a d (by omega) (by omega)⟩
      exact ((far_slice_iff p j s hj a d).mp ⟨hp,by omega⟩).1

/-- Nonnegative slopes remain nonnegative under inverse High/Far. The rank
slope is multiplied only by the parameter refinement modulus, so no additional
nonlinear parameter constraint is introduced. -/
theorem high_slopes (p : Line) (j : Int) (hu : 0≤p.u) (hv : 0≤p.v) :
    0≤(p.high j).u ∧ 0≤(p.high j).v ∧
    (p.high j).u+(p.high j).v=2*(p.u+p.v) := by
  simp [Line.high]; omega

theorem far_slopes (p : Line) (j : Int) (hu : 0≤p.u) (hv : 0≤p.v) :
    0≤(p.far j).u ∧ 0≤(p.far j).v ∧
    (p.far j).u+(p.far j).v=4*(p.u+p.v) := by
  simp [Line.far]; omega

#print axioms high_slice_iff
#print axioms far_slice_iff
#print axioms large_pullback_iff
#print axioms high_slopes
#print axioms far_slopes
end BB6.Agent2F321InverseLines
