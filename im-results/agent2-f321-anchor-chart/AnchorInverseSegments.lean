import AnchorInverseLines
import Lean.Elab.Tactic.Omega

namespace BB6.Agent2F321InverseLines
open BB6.Agent31F321Density

structure Segment where
  line : Line
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

def Segment.idx (q : Segment) (t : Int) : Prop := q.lo≤t ∧ t≤q.hi

def Segment.mem (q : Segment) (a d : Nat) : Prop :=
  ∃ t : Int, q.idx t ∧ Point q.line t a d

def ceilDiv (n s : Int) : Int := -((-n)/s)

theorem ceilDiv_le_iff {n s t : Int} (hs : 0<s) : ceilDiv n s≤t ↔ n≤s*t := by
  unfold ceilDiv
  have h := Int.le_ediv_iff_mul_le (a:=-t) (b:=-n) hs
  rw [Int.neg_mul,Int.mul_comm t s] at h
  omega

/-- Exact clipping by a linear inequality a+b*t >= 0, including negative
and zero slopes. An inverted interval denotes the empty set. -/
def Segment.clip (q : Segment) (a b : Int) : Segment :=
  if 0<b then ⟨q.line,max q.lo (ceilDiv (-a) b),q.hi⟩
  else if b<0 then ⟨q.line,q.lo,min q.hi (a/(-b))⟩
  else if 0≤a then q else ⟨q.line,1,0⟩

theorem clip_line (q : Segment) (a b : Int) : (q.clip a b).line=q.line := by
  unfold Segment.clip; split <;> simp_all; split <;> simp_all; split <;> simp_all

theorem clip_idx (q : Segment) (a b t : Int) :
    (q.clip a b).idx t ↔ q.idx t ∧ 0≤a+b*t := by
  unfold Segment.clip Segment.idx
  split
  · rename_i hb
    simp only [Int.max_le,ceilDiv_le_iff hb]
    omega
  · rename_i hb
    split
    · rename_i hneg
      have hp : 0< -b := by omega
      simp only [Int.le_min,Int.le_ediv_iff_mul_le hp,Int.mul_neg,Int.mul_comm t b]
      omega
    · rename_i hn
      have hzero : b=0 := by omega
      subst b
      split <;> simp_all <;> omega

/-- Drop any indices whose affine coordinates are not natural numbers. -/
def Segment.natural (q : Segment) : Segment :=
  (q.clip q.line.a q.line.u).clip q.line.d q.line.v

theorem natural_mem (q : Segment) (a d : Nat) : q.natural.mem a d ↔ q.mem a d := by
  unfold Segment.natural Segment.mem
  constructor
  · rintro ⟨t,ht,hp⟩
    rw [clip_line,clip_line] at hp
    exact ⟨t,((clip_idx _ _ _ _).mp ((clip_idx _ _ _ _).mp ht).1).1,hp⟩
  · rintro ⟨t,ht,hp⟩
    refine ⟨t,(clip_idx _ _ _ _).mpr ⟨(clip_idx _ _ _ _).mpr ⟨ht,?_⟩,?_⟩,?_⟩
    · unfold Point Line.A at hp; omega
    · unfold Point Line.D at hp; omega
    · rw [clip_line,clip_line]; exact hp

/-- Transform the interval t=m*s+j and clip the source guard. -/
def Segment.highSlice (q : Segment) (j : Int) : Segment :=
  let p := q.line.high j
  let r : Segment := ⟨p,ceilDiv (q.lo-j) 2,(q.hi-j)/2⟩
  (r.clip (p.a-p.d-2) (p.u-p.v)).natural

def Segment.farSlice (q : Segment) (j : Int) : Segment :=
  let p := q.line.far j
  let r : Segment := ⟨p,ceilDiv (q.lo-j) 4,(q.hi-j)/4⟩
  (r.clip (p.d-3*p.a-3) (p.v-3*p.u)).natural

private theorem highSlice_mem (q : Segment) (j : Int) (a d : Nat) :
    (q.highSlice j).mem a d ↔
      ∃ s : Int, q.lo≤2*s+j ∧ 2*s+j≤q.hi ∧ Point (q.line.high j) s a d ∧ d+2≤a := by
  unfold Segment.highSlice
  rw [natural_mem]
  unfold Segment.mem
  simp only [clip_idx,clip_line]
  simp only [Segment.idx,ceilDiv_le_iff (by decide : 0<(2:Int)),Int.le_ediv_iff_mul_le (by decide : 0<(2:Int))]
  constructor
  · rintro ⟨s,⟨⟨hl,hh⟩,hg⟩,hp⟩
    refine ⟨s,by omega,by omega,hp,?_⟩
    unfold Point Line.A Line.D at hp
    rw [Int.sub_mul] at hg
    omega
  · rintro ⟨s,hl,hh,hp,hg⟩
    refine ⟨s,⟨⟨by omega,by omega⟩,?_⟩,hp⟩
    unfold Point Line.A Line.D at hp
    rw [Int.sub_mul]
    omega

private theorem farSlice_mem (q : Segment) (j : Int) (a d : Nat) :
    (q.farSlice j).mem a d ↔
      ∃ s : Int, q.lo≤4*s+j ∧ 4*s+j≤q.hi ∧ Point (q.line.far j) s a d ∧ 3*a+3≤d := by
  unfold Segment.farSlice
  rw [natural_mem]
  unfold Segment.mem
  simp only [clip_idx,clip_line]
  simp only [Segment.idx,ceilDiv_le_iff (by decide : 0<(4:Int)),Int.le_ediv_iff_mul_le (by decide : 0<(4:Int))]
  constructor
  · rintro ⟨s,⟨⟨hl,hh⟩,hg⟩,hp⟩
    refine ⟨s,by omega,by omega,hp,?_⟩
    unfold Point Line.A Line.D at hp
    rw [Int.sub_mul,Int.mul_assoc] at hg
    omega
  · rintro ⟨s,hl,hh,hp,hg⟩
    refine ⟨s,⟨⟨by omega,by omega⟩,?_⟩,hp⟩
    unfold Point Line.A Line.D at hp
    rw [Int.sub_mul,Int.mul_assoc]
    omega

/-- Executable exact pullback of a whole segment restricted to large second
coordinates. Empty intervals are omitted. -/
def Segment.preimages (q : Segment) : List Segment :=
  ((([0,1] : List Int).filter (fun j => q.line.D j%2=1)).map q.highSlice ++
   (([0,1,2,3] : List Int).filter (fun j => q.line.A j%4=2)).map q.farSlice).filter
      (fun r => r.lo≤r.hi)

theorem preimages_mem_iff (q : Segment) (a d : Nat) :
    (∃ r∈q.preimages, r.mem a d) ↔
    ∃ A D, q.mem A D ∧ 3≤D ∧ CounterMove a d A D := by
  have ht : (∃ A D, q.mem A D ∧ 3≤D ∧ CounterMove a d A D) ↔
      ∃ A D, Target q.line q.lo q.hi A D ∧ CounterMove a d A D := by
    unfold Target Segment.mem Segment.idx
    constructor
    · rintro ⟨A,D,⟨t,⟨hl,hh⟩,hp⟩,hd,hm⟩
      exact ⟨A,D,⟨t,hl,hh,hp,hd⟩,hm⟩
    · rintro ⟨A,D,⟨t,hl,hh,hp,hd⟩,hm⟩
      exact ⟨A,D,⟨t,⟨hl,hh⟩,hp⟩,hd,hm⟩
  rw [ht,large_pullback_iff]
  constructor
  · rintro ⟨r,hr,t,ht,hp⟩
    unfold Segment.preimages at hr
    simp only [List.mem_filter,List.mem_append,List.mem_map,decide_eq_true_eq] at hr
    rcases hr.1 with ⟨j,⟨hj,hmod⟩,rfl⟩ | ⟨j,⟨hj,hmod⟩,rfl⟩
    · have hs := (highSlice_mem q j a d).mp ⟨t,ht,hp⟩
      have hj' : 0≤j ∧ j<2 := by simp at hj; omega
      obtain ⟨s,hl,hh,hpt,hg⟩ := hs
      exact Or.inl ⟨j,s,hj'.1,hj'.2,hmod,hl,hh,hpt,hg⟩
    · have hs := (farSlice_mem q j a d).mp ⟨t,ht,hp⟩
      have hj' : 0≤j ∧ j<4 := by simp at hj; omega
      obtain ⟨s,hl,hh,hpt,hg⟩ := hs
      exact Or.inr ⟨j,s,hj'.1,hj'.2,hmod,hl,hh,hpt,hg⟩
  · rintro (⟨j,s,hj0,hj1,hmod,hl,hh,hpt,hg⟩ | ⟨j,s,hj0,hj1,hmod,hl,hh,hpt,hg⟩)
    · have hm := (highSlice_mem q j a d).mpr ⟨s,hl,hh,hpt,hg⟩
      refine ⟨q.highSlice j,?_,hm⟩
      obtain ⟨t,ht,_⟩ := hm
      unfold Segment.preimages
      simp only [List.mem_filter,List.mem_append,List.mem_map,decide_eq_true_eq]
      have hj : j∈([0,1] : List Int) := by simp; omega
      exact ⟨Or.inl ⟨j,⟨hj,hmod⟩,rfl⟩,Int.le_trans ht.1 ht.2⟩
    · have hm := (farSlice_mem q j a d).mpr ⟨s,hl,hh,hpt,hg⟩
      refine ⟨q.farSlice j,?_,hm⟩
      obtain ⟨t,ht,_⟩ := hm
      unfold Segment.preimages
      simp only [List.mem_filter,List.mem_append,List.mem_map,decide_eq_true_eq]
      have hj : j∈([0,1,2,3] : List Int) := by simp; omega
      exact ⟨Or.inr ⟨j,⟨hj,hmod⟩,rfl⟩,Int.le_trans ht.1 ht.2⟩

#print axioms clip_idx
#print axioms preimages_mem_iff
end BB6.Agent2F321InverseLines
