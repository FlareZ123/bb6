import OddRepeat

/-!
A compact positive certificate for an arbitrary compressed G16 silent word.
Unlike oddSummary, the progression stride may be reset to one at a singleton.
No explicit 2^(number of carries) is needed in the certificate.
The word model is Agent27's arithmetic translation; raw TM transport is external.
-/
namespace Agent20.G16
open Agent27.G16

structure Prog where
  x0 : Nat
  y0 : Nat
  stride : Nat
  last : Nat

def Sound (w : List Signal) (p : Prog) : Prop :=
  ∀ i, i ≤ p.last →
    2 ≤ p.x0+p.stride*i ∧
    CarryFree (runOrd (p.x0+p.stride*i) w).2 ∧
    (runOrd (p.x0+p.stride*i) w).1 = p.y0+i

theorem empty_sound (x n : Nat) (hx : 2 ≤ x) :
    Sound [] ⟨x,x,1,n⟩ := by
  intro i hi
  simp [runOrd, CarryFree]
  omega

theorem quiet_sound (x n : Nat) (hx : 2 ≤ x) :
    Sound [.quiet] ⟨x,x,1,n⟩ := by
  intro i hi
  simp [runOrd,ordinary,CarryFree,isCarry]
  omega

theorem add_sound (x a n : Nat) (hx : 2 ≤ x) :
    Sound [.add a] ⟨x,x+a,1,n⟩ := by
  intro i hi
  simp [runOrd,ordinary,CarryFree,isCarry]
  omega

theorem carry_sound (x y c n : Nat) (hx : 2 ≤ x)
    (he : 2*y=x+c+7) : Sound [.carry c] ⟨x,y,2,n⟩ := by
  intro i hi
  change 2 ≤ x+2*i ∧ CarryFree (runOrd (x+2*i) [.carry c]).2 ∧
    (runOrd (x+2*i) [.carry c]).1=y+i
  have ho : (x+2*i+c-2)%2≠0 := by omega
  simp [runOrd,ordinary,ho,CarryFree,isCarry]
  omega

theorem compose_sound {u v : List Signal} {p q : Prog}
    (hp : Sound u p) (hq : Sound v q) (i j k : Nat)
    (he : p.y0+i=q.x0+q.stride*j)
    (hi : i+q.stride*k≤p.last) (hj : j+k≤q.last) :
    Sound (u++v) ⟨p.x0+p.stride*i,q.y0+j,p.stride*q.stride,k⟩ := by
  intro t ht
  change t ≤ k at ht
  have hit : i+q.stride*t≤p.last :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left q.stride ht) i) hi
  have hjt : j+t≤q.last := by omega
  obtain ⟨hx,hf,hy⟩ := hp (i+q.stride*t) hit
  obtain ⟨_,hg,hz⟩ := hq (j+t) hjt
  have hstart : p.x0+p.stride*(i+q.stride*t) =
      (p.x0+p.stride*i)+(p.stride*q.stride)*t := by
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc]
  have hmid : p.y0+(i+q.stride*t)=q.x0+q.stride*(j+t) := by
    rw [Nat.mul_add,← Nat.add_assoc,he,Nat.add_assoc]
  change 2 ≤ (p.x0+p.stride*i)+(p.stride*q.stride)*t ∧
    CarryFree (runOrd ((p.x0+p.stride*i)+(p.stride*q.stride)*t) (u++v)).2 ∧
    (runOrd ((p.x0+p.stride*i)+(p.stride*q.stride)*t) (u++v)).1=(q.y0+j)+t
  rw [← hstart]
  refine ⟨hx,?_,?_⟩
  · rw [runOrd_append,hy,hmid]
    exact (Agent22.G16.free_append _ _).mpr ⟨hf,hg⟩
  · rw [runOrd_append,hy,hmid,hz,Nat.add_assoc]

/-- At a singleton the stride carries no information: reset it to 1.
This prevents doubly-exponential integer growth for repeated silent words. -/
theorem singleton_sound {w : List Signal} {p : Prog}
    (hp : Sound w p) (i : Nat) (hi : i≤p.last) :
    Sound w ⟨p.x0+p.stride*i,p.y0+i,1,0⟩ := by
  intro j hj
  change j ≤ 0 at hj
  have hz : j=0 := by omega
  subst j
  simpa using hp i hi

theorem fixed_trap {w : List Signal} {p : Prog} (hp : Sound w p)
    (i : Nat) (hi : i≤p.last)
    (he : p.x0+p.stride*i=p.y0+i) (s : List Nat) (n : Nat) :
    traceTop s (runOrd (p.x0+p.stride*i) (repeatWord w n)).2 =
      List.replicate (repeatWord (runOrd (p.x0+p.stride*i) w).2 n).length none := by
  obtain ⟨_,hf,hy⟩ := hp i hi
  have hr : runOrd (p.x0+p.stride*i) w =
      (p.x0+p.stride*i,(runOrd (p.x0+p.stride*i) w).2) := by
    exact Prod.ext (hy.trans he.symm) rfl
  exact periodic_trap _ _ _ _ hr hf n

end Agent20.G16

#print axioms Agent20.G16.empty_sound
#print axioms Agent20.G16.quiet_sound
#print axioms Agent20.G16.add_sound
#print axioms Agent20.G16.carry_sound
#print axioms Agent20.G16.compose_sound
#print axioms Agent20.G16.singleton_sound
#print axioms Agent20.G16.fixed_trap
