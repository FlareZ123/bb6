import MonotoneFeeder
import DangerEntry
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0
namespace BB6.Agent2F321Monotone
open BB6.Agent31F321Density
open BB6.Agent2F321DirectMiddleEntry

/-- Root parity excludes odd first/even second counters and also forces
    the second counter to be 1 mod4 whenever the first is odd. -/
theorem root_odd_shape {a d : Nat} (hr : Root a d) :
    a%2=1 → d%4=1 := by
  induction hr with
  | seed => decide
  | @step a d A D hr hm ih =>
    cases hm with
    | high hg => intro hp; by_cases ha : a%2=1
                 · have h := ih ha; omega
                 · omega
    | equal => omega
    | far h1 h2 => omega
    | middleEven h1 h2 hp => omega
    | middleOdd h1 h2 hp => omega

theorem root_second_pos {a d : Nat} (hr : Root a d) : 1≤d := by
  cases hr with
  | seed => decide
  | step hr hm => cases hm <;> omega

/-- Every positive-time small anchor is even in its shifted first
    coordinate, and phase two is always divisible by four. -/
theorem root_small_parity {a c : Nat} (hr : Root a c) (hc : c=1∨c=2) :
    (a=1 ∧ c=1) ∨ ((a+2)%2=0 ∧ (c=2 → (a+2)%4=0)) := by
  cases hr with
  | seed => left; omega
  | step hr hm => right; cases hm <;> omega

/-- In a phase-one small anchor, nonzero residue modulo eight can only
    be 2 modulo four. This rules out the residue four modulo eight. -/
theorem root_one_shape {a c : Nat} (hr : Root a c) (hc : c=1) (ha : a≠1) :
    (a+2)%8=0 ∨ (a+2)%4=2 := by
  cases hr with
  | seed => contradiction
  | @step b d A D hp hm =>
    have hodd := root_odd_shape hp
    cases hm with
    | high => omega
    | equal =>
      by_cases hb : b%2=0
      · right; omega
      · left; have hh := hodd (by omega); omega
    | far =>
      left
      by_cases hb : b%2=0
      · omega
      · have hh := hodd (by omega); omega
    | middleEven => omega
    | middleOdd =>
      left
      by_cases hb : b%2=0
      · omega
      · have hh := hodd (by omega); omega

/-- Strengthening the even-v2 invariant: a below-diagonal even-gap
    authentic state has an exact terminal Far run, preceded by a High,
    starting at an odd shifted first coordinate. Its length is therefore
    encoded by the valuation, not merely bounded by it. -/
theorem below_even_far_tail {a d : Nat} (hr : Root a d)
    (hl : a<d) (he : (d-a)%2=0) :
    ∃ r b f x y, Root x y ∧ b=x-y-2 ∧ f=2*y+3 ∧ y+2≤x ∧
      Root b f ∧ (b+2)%2=1 ∧ Fars r b f a d ∧ a+2=4^r*(b+2) := by
  induction hr with
  | seed => omega
  | @step x y A D hr hm ih =>
    cases hm with
    | high =>
      rename_i hg
      have ho : (x-y-2+2)%2=1 := by omega
      exact ⟨0,x-y-2,2*y+3,x,y,hr,rfl,rfl,hg,
        Root.step hr (CounterMove.high x y hg),ho,Fars.nil _ _,by simp⟩
    | equal => omega
    | far =>
      rename_i h1 h2
      have hp : (y-x)%2=0 := by omega
      obtain ⟨r,b,f,p,q,hpq,hb,hf,hg,hroot,ho,hfar,hU⟩ := ih h1 hp
      have hy : (y-3*x)+3*x=y := by omega
      have hfar' : Fars (r+1) b f (4*x+6) (y-3*x) := by
        apply Fars.snoc
        · rw [hy]; exact hfar
        · omega
      refine ⟨r+1,b,f,p,q,hpq,hb,hf,hg,hroot,ho,hfar',?_⟩
      rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 4 (b+2),←Nat.mul_assoc,←hU]
      omega
    | middleEven h1 h2 hp => omega
    | middleOdd h1 h2 hp => omega

/-- Phase-two anchor: exact forced Far tail before the last boundary.
    The initial shifted coordinate of the tail is odd. -/
theorem root_two_far_tail {a c : Nat} (hr : Root a c) (hc : c=2) :
    ∃ r b f x y u v, Root x y ∧ b=x-y-2 ∧ f=2*y+3 ∧ y+2≤x ∧
      Root b f ∧ (b+2)%2=1 ∧ Fars r b f u v ∧
      CounterMove u v a c ∧ a+2=4^(r+1)*(b+2) := by
  cases hr with
  | seed => omega
  | @step u v A D hu hm =>
    have hl : u<v := by cases hm <;> omega
    have he : (v-u)%2=0 := by cases hm <;> omega
    have hA : a+2=4*(u+2) := by cases hm <;> omega
    obtain ⟨r,b,f,x,y,hxy,hb,hf,hg,hroot,ho,hfar,hU⟩ :=
      below_even_far_tail hu hl he
    refine ⟨r,b,f,x,y,u,v,hxy,hb,hf,hg,hroot,ho,hfar,hm,?_⟩
    rw [hA,hU,Nat.pow_succ]
    ac_rfl

private theorem two_pow_ge_succ (n : Nat) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-- For initial dangerous k divisible by four, even the zero-Far
    monotone candidate is incompatible with its authentic input phase.
    This excludes all monotone High-Far-Middle epochs, all h and r. -/
theorem root_no_monotone_multiple4 {k T A c h r : Nat}
    (ht : Target k T) (hk : k%4=0) (hm : HFM A c T 1 h r)
    (hr : ShiftRoot A c) : False := by
  have hc := hm.1
  have hz : r=0 := initial_hfm_no_far_three_quarters ht hm (Or.inr hk)
  have hroot := root_small_parity hr.2 hc
  rcases hroot with hseed | hp
  · have hA : A=3 := by have h := hr.1; omega
    have hc1 : c=1 := hseed.2
    rcases hm with ⟨_,hh,_,u,hu,_,hbal,_,_,_⟩
    rw [hc1] at hbal
    have hp := two_pow_ge_succ h
    omega
  · have hshape := initial_hfm_shape ht hm (by have h := hr.1; omega)
    rcases hshape with ⟨hc2,hh⟩ | ⟨hpos,_,_⟩
    · have h4 : A%4=0 := by have h := hr.1; have hh := hp.2 hc2; omega
      rcases hm with ⟨_,_,_,u,hu,hT,hbal,hlo,hhi,hph⟩
      subst r
      subst c
      subst h
      simp at hT
      have h32 : (64*2^M k)%32=0 := by omega
      unfold Target L at ht
      have hT32 : T%32=16 := by omega
      have hu4 : u%4=0 := by omega
      have hm4 : M k%4=1 := by unfold M; omega
      have hpow4 : 2^M k%4=0 := by
        obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 2≤M k by unfold M; omega)
        rw [hj,Nat.pow_add,show (2:Nat)^2=4 by decide]
        omega
      omega
    · omega

#print axioms root_odd_shape
#print axioms root_one_shape
#print axioms below_even_far_tail
#print axioms root_two_far_tail
#print axioms root_no_monotone_multiple4
end BB6.Agent2F321Monotone

namespace BB6.Agent2F321Monotone
open BB6.Agent31F321Density
open BB6.Agent2F321DirectMiddleEntry

/-- Literal interior history containing a High after a nonempty Far block.
    All output second counters after leaving the starting anchor are >=3. -/
inductive Alternation (A c : Nat) : Nat → Nat → Prop where
  | first {h r b f x y : Nat} :
      0<h → 0<r → Highs h (A-2) c b f →
      Fars r b f (x+y+2) y → 3≤y →
      Alternation A c x (2*y+3)
  | high {x y : Nat} :
      Alternation A c (x+y+2) y → Alternation A c x (2*y+3)
  | far {x y : Nat} :
      Alternation A c x (y+3*x) → 3≤y → Alternation A c (4*x+6) y

def MonotoneTo (A c a d : Nat) : Prop :=
  ∃ h r b f, 0<h ∧ Highs h (A-2) c b f ∧ Fars r b f a d

/-- Every large-second point on the authentic orbit is reached from a
    genuine small-second anchor either by one High block and one Far
    block, or by an interior history with a Far-to-High alternation. -/
theorem root_large_epoch {a d : Nat} (hr : Root a d) (hd : 3≤d) :
    ∃ A c, ShiftRoot A c ∧ (c=1∨c=2) ∧
      (MonotoneTo A c a d ∨ Alternation A c a d) := by
  induction hr with
  | seed => omega
  | @step a d X Y hr hm ih =>
    cases hm with
    | high =>
      rename_i hg
      by_cases hsmall : d≤2
      · have hd1 := root_second_pos hr
        have hdc : d=1∨d=2 := by omega
        refine ⟨a+2,d,⟨by omega,?_⟩,hdc,Or.inl ⟨1,0,a-d-2,2*d+3,by omega,?_,Fars.nil _ _⟩⟩
        · simpa using hr
        · have hb : (a+2)-2=a := by omega
          rw [hb]
          have he : a-d-2+d+2=a := by omega
          exact Highs.snoc (by rw [he]; exact Highs.nil _ _)
      · obtain ⟨A,c,hA,hc,hpath⟩ := ih (by omega)
        refine ⟨A,c,hA,hc,?_⟩
        rcases hpath with ⟨h,r,b,f,hh,hhigh,hfar⟩ | halt
        · by_cases hr0 : r=0
          · subst r
            cases hfar
            left
            refine ⟨h+1,0,a-d-2,2*d+3,by omega,?_,Fars.nil _ _⟩
            have he : a-d-2+d+2=a := by omega
            exact Highs.snoc (by rw [he]; exact hhigh)
          · right
            have he : a-d-2+d+2=a := by omega
            apply Alternation.first hh (show 0<r by omega) hhigh
            · rw [he]
              exact hfar
            · omega
        · right
          have he : a-d-2+d+2=a := by omega
          exact Alternation.high (by rw [he]; exact halt)
    | far =>
      rename_i h1 h2
      have hlarge : 3≤d := by omega
      obtain ⟨A,c,hA,hc,hpath⟩ := ih hlarge
      refine ⟨A,c,hA,hc,?_⟩
      have he : d-3*a+3*a=d := by omega
      rcases hpath with ⟨h,r,b,f,hh,hhigh,hfar⟩ | halt
      · left
        refine ⟨h,r+1,b,f,hh,hhigh,?_⟩
        exact Fars.snoc (by rw [he]; exact hfar) (by omega)
      · right
        exact Alternation.far (by rw [he]; exact halt) hd
    | equal => omega
    | middleEven => omega
    | middleOdd => omega

/-- All dangerous targets with k divisible by four, if actually produced
    by a MiddleOdd, must come from an authentic alternating interior
    epoch. This is stronger than excluding only the direct HM case. -/
theorem root_middle_requires_alternation {k T a d : Nat}
    (ht : Target k T) (hk : k%4=0) (hr : Root a d)
    (hT : T=4*(a+2)) (hl : a<d) (hu : d<3*a+1) (hp : (d-a)%2=1)
    (hd : 3≤d) :
    ∃ A c, ShiftRoot A c ∧ (c=1∨c=2) ∧ Alternation A c a d := by
  obtain ⟨A,c,hA,hc,hm|ha⟩ := root_large_epoch hr hd
  · obtain ⟨h,r,b,f,hh,hhigh,hfar⟩ := hm
    have hs : SourceHFM A c T 1 h r :=
      ⟨hc,hh,hA.1,b,f,a,d,hhigh,hfar,hl,hu,hT,Or.inl ⟨rfl,hp⟩⟩
    exact False.elim (root_no_monotone_multiple4 ht hk (hfm_iff_source.mpr hs) hA)
  · exact ⟨A,c,hA,hc,ha⟩

#print axioms root_large_epoch
#print axioms root_middle_requires_alternation
end BB6.Agent2F321Monotone

namespace BB6.Agent2F321Monotone
open BB6.Agent31F321Density
open BB6.Agent2F321DirectMiddleEntry

/-- A phase-one anchor with shifted first counter 2 mod4 must have
    been produced by Equal (not by a Middle or Far transition). -/
theorem root_one_two_mod4_equal {a c : Nat} (hr : Root a c)
    (hc : c=1) (ha : (a+2)%4=2) :
    ∃ b, Root b b ∧ a=2*b+4 := by
  cases hr with
  | seed => omega
  | @step b d A D hp hm =>
    cases hm with
    | high => omega
    | equal => exact ⟨b,hp,rfl⟩
    | far => omega
    | middleEven => omega
    | middleOdd => omega

/-- If a below-diagonal odd-gap root state does not have its shifted
    first counter divisible by eight, its immediate producer is High.
    This is independent of the total length or alternation count of
    its earlier epoch. -/
theorem root_odd_below_last_high {a d : Nat} (hr : Root a d)
    (hl : a<d) (hp : (d-a)%2=1) (h8 : (a+2)%8≠0) :
    ∃ x y, Root x y ∧ y+2≤x ∧ a=x-y-2 ∧ d=2*y+3 := by
  cases hr with
  | seed => omega
  | @step x y A D hroot hm =>
    cases hm with
    | high => rename_i hg; exact ⟨x,y,hroot,hg,rfl,rfl⟩
    | equal => omega
    | far =>
      have ho := root_odd_shape hroot
      by_cases hx : x%2=0
      · omega
      · have hy := ho (by omega)
        omega
    | middleEven => omega
    | middleOdd => omega

theorem initial_middle_last_high_three_quarters {k T a d : Nat}
    (ht : Target k T) (hk : k%2=1∨k%4=0)
    (hr : Root a d) (hT : T=4*(a+2))
    (hl : a<d) (hp : (d-a)%2=1) :
    ∃ x y, Root x y ∧ y+2≤x ∧ a=x-y-2 ∧ d=2*y+3 := by
  have h8 : (a+2)%8≠0 := by
    intro he
    unfold Target L at ht
    rcases hk with hk|hk <;> omega
  exact root_odd_below_last_high hr hl hp h8

/-- A monotone feeder from an authentic small anchor not produced by
    Equal uses the maximal possible Far length and has exactly one
    remaining factor of two in its first-counter quotient. -/
theorem initial_hfm_nonEqual_quotient {k T A c h r : Nat}
    (ht : Target k T) (hm : HFM A c T 1 h r)
    (hr : ShiftRoot A c)
    (hno : ∀ b, Root b b → ¬(c=1 ∧ A=2*b+6)) :
    ∃ u, T=4^(r+1)*u ∧ u%4=2 := by
  have hc := hm.1
  have hp := root_small_parity hr.2 hc
  have hA : A%2=0 := by
    rcases hp with hseed | hp
    · have hA : A=3 := by have hh := hr.1; omega
      have hc1 : c=1 := hseed.2
      rcases hm with ⟨_,hh,_,u,hu,_,hbal,_,_,_⟩
      rw [hc1] at hbal
      have hp := two_pow_ge_succ h
      omega
    · have hh := hr.1
      omega
  have hshape := initial_hfm_shape ht hm hA
  rcases hm with ⟨_,hh,hAA,u,hu,hT,hbal,hlo,hhi,hph⟩
  have he : u%2=0 := by rcases hph with hp|hp <;> omega
  have h4 : 2^M k%4=0 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 2≤M k by unfold M; omega)
    rw [hj,Nat.pow_add,show (2:Nat)^2=4 by decide]
    omega
  have hm4 : M k%4=1 := by unfold M; omega
  have hb : (c+3+h)%4=2 ∧ (2^h*(c+3))%4=0 := by
    rcases hshape with ⟨rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    · omega
    · rw [Nat.pow_succ]
      omega
  by_cases hu4 : u%4=2
  · exact ⟨u,hT,hu4⟩
  · have hu0 : u%4=0 := by omega
    have hA4 : A%4=2 := by omega
    have h1 : c=1 := by
      rcases hp with hseed | hp
      · exact hseed.2
      · rcases hc with h1|h2
        · exact h1
        · have hh := hr.1
          have hp4 := hp.2 h2
          omega
    have hm : (A-2+2)%4=2 := by omega
    obtain ⟨b,hb,he⟩ := root_one_two_mod4_equal hr.2 h1 hm
    exact False.elim (hno b hb ⟨h1,by omega⟩)

private theorem quotient_unique_lt {T r s u v : Nat}
    (hr : T=4^(r+1)*u) (hs : T=4^(s+1)*v)
    (hu : u%4=2) (hlt : r<s) : False := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show r+1≤s by omega)
  have he : s+1=(r+1)+(j+1) := by omega
  have hs' : T=4^(r+1)*(4^j*4*v) := by
    rw [hs,he,Nat.pow_add,Nat.mul_assoc,show 4^(j+1)=4^j*4 by rw [Nat.pow_succ]]
  have hpos : 0<4^(r+1) := Nat.pow_pos (by decide)
  have hEq : u=4^j*4*v := Nat.eq_of_mul_eq_mul_left hpos (hr.symm.trans hs')
  have heq : 4^j*4*v=4*(4^j*v) := by ac_rfl
  rw [heq] at hEq
  omega

theorem nonEqual_far_length_unique {T r s u v : Nat}
    (hr : T=4^(r+1)*u) (hs : T=4^(s+1)*v)
    (hu : u%4=2) (hv : v%4=2) : r=s := by
  by_cases hlt : r<s
  · exact False.elim (quotient_unique_lt hr hs hu hlt)
  · by_cases hlt' : s<r
    · exact False.elim (quotient_unique_lt hs hr hv hlt')
    · omega

#print axioms root_one_two_mod4_equal
#print axioms root_odd_below_last_high
#print axioms initial_middle_last_high_three_quarters
#print axioms initial_hfm_nonEqual_quotient
#print axioms nonEqual_far_length_unique
end BB6.Agent2F321Monotone
