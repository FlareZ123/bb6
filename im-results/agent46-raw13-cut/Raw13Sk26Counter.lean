import Raw13Sk26Digits

namespace BB6.Agent46Raw13Sk26
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def frame (l : Side) (a : Bool) (m : Nat) : IZ := left 3 l (marker a (R m))
def D (n : Nat) (a : Bool) (m : Nat) : IZ := frame (L n) a m
def E0 (n : Nat) (a : Bool) (m : Nat) : IZ := frame (K n) a m
def E1 (n : Nat) (a : Bool) (m : Nat) : IZ := frame (J n) a m

theorem frame_inc {l l' : Side} (a : Bool) (m : Nat) (hp : 0<m) (hg : 0<gap m)
    (h : Progress (left 3 l (marker a (R m))) (right 1 l' (marker a (R m)))) :
    Progress (frame l a m) (frame l' a (m+1)) := by
  have h0 := enter_right a l' (pop (R m))
  rw [R_push m hp] at h0
  have h1 := right_increment m (saved a l') hp hg
  have h2 := exit_right a l' (pop (R (m+1)))
  rw [R_push (m+1) (by omega)] at h2
  exact ((h.thenReach h0).thenReach h1).thenReach h2

theorem D_inc (n : Nat) (a : Bool) (m : Nat) (hp : 0<m) (hg : 0<gap m) :
    Progress (D n a m) (D (n+1) a (m+1)) := frame_inc a m hp hg (left_increment n _)

theorem width_add (m u : Nat) (hp : 0<m) (hu : u≤gap m) : (m+u).log2=m.log2 := by
  have hl := Nat.log2_self_le (n:=m) (by omega)
  have hh := Nat.lt_log2_self (n:=m)
  apply (Nat.log2_eq_iff (by omega)).2
  unfold gap at hu
  omega

theorem gap_add (m u : Nat) (hp : 0<m) (hu : u≤gap m) : gap (m+u)=gap m-u := by
  unfold gap
  rw [width_add m u hp hu]
  omega

theorem gap_finish (m : Nat) (hp : 0<m) : gap (m+gap m)=0 := by rw [gap_add m (gap m) hp (by omega)]; omega

theorem gap_finish_pow (m : Nat) (hp : 0<m) : m+gap m+1=2^(m.log2+1) := by
  have hh := Nat.lt_log2_self (n:=m)
  unfold gap
  omega

theorem gap_pow (k : Nat) : gap (2^k)=2^k-1 := by
  unfold gap
  rw [Nat.log2_two_pow,Nat.pow_succ]
  have hp := Nat.two_pow_pos k
  omega

theorem gap_lt_width (m : Nat) (hp : 0<m) : gap m+1≤2^m.log2 := by
  have h := Nat.log2_self_le (n:=m) (by omega)
  have h' := Nat.lt_log2_self (n:=m)
  unfold gap
  rw [Nat.pow_succ]
  omega

theorem D_run (u n : Nat) (a : Bool) (m : Nat) (hp : 0<m) (hu : u≤gap m) :
    Reach (D n a m) (D (n+u) a (m+u)) := by
  induction u generalizing n m with
  | zero => simpa using Reach.refl (D n a m)
  | succ u ih =>
    have h0 := D_inc n a m hp (by omega)
    have h1 := ih (n+1) (m+1) (by omega) (by rw [gap_add m 1 hp (by omega)]; omega)
    simpa only [show n+1+u=n+(u+1) by omega,show m+1+u=m+(u+1) by omega] using h0.reach.trans h1

theorem D_finish (n : Nat) (a : Bool) (m : Nat) (hp : 0<m) :
    Reach (D n a m) (D (n+gap m) a (m+gap m)) := D_run _ _ _ _ hp (by omega)

theorem start_reset0 (n m : Nat) (hp : 0<m) (hg : gap m=0) :
    Progress (D n false m) (E0 (n+1) true (m+1)) := by
  have h0 := left_increment n (marker false (R m))
  have h1 := enter_right false (L (n+1)) (pop (R m))
  rw [R_push m hp] at h1
  have h2 := right_inc_all m (word [true,true,true] (L (n+1))) hp hg
  have h3 := exit_right true (K (n+1)) (pop (R (m+1)))
  rw [R_push (m+1) (by omega)] at h3
  exact ((h0.thenReach h1).thenReach h2).thenReach h3

theorem start_reset1 (n m : Nat) (hp : 0<m) (hg : gap m=0) :
    Progress (D n true m) (E1 (2*(n+1)) false ((m+1)/2)) := by
  have h0 := left_increment n (marker true (R m))
  have h1 := enter_right true (L (n+1)) (pop (R m))
  rw [R_push m hp] at h1
  have h2 := right_inc_all m (word [true,true,false] (L (n+1))) hp hg
  have hm : m+1=2^ (m.log2+1) := by simpa [hg] using gap_finish_pow m hp
  have hdiv : m+1=2*((m+1)/2) := by rw [hm,Nat.pow_succ]; omega
  have hpos : 0<(m+1)/2 := by omega
  have hR : R (m+1)=word [true,false] (R ((m+1)/2)) := by rw [hdiv,R_even _ hpos]; congr 2 <;> omega
  have h3 : Reach (left 3 (word [true,true,false] (L (n+1))) (R (m+1)))
      (E1 (2*(n+1)) false ((m+1)/2)) := by
    rw [hR,E1,frame,J_even]
    exact ⟨2,rfl⟩
  exact ((h0.thenReach h1).thenReach h2).thenReach h3

-- Fixed-width low counter with arbitrary untouched left tail.
def bits : Nat → Nat → Side → Side
  | 0, _, l => l
  | k+1,n,l => word [false,false,false,n%2==1] (bits k (n/2) l)

@[simp] theorem bits_even (k n : Nat) (l : Side) : bits (k+1) (2*n) l = word [false,false,false,false] (bits k n l) := by
  simp [bits,show (2*n)/2=n by omega,show (2*n)%2=0 by omega]
@[simp] theorem bits_odd (k n : Nat) (l : Side) : bits (k+1) (2*n+1) l = word [false,false,false,true] (bits k n l) := by
  simp [bits,show (2*n+1)/2=n by omega,show (2*n+1)%2=1 by omega]

theorem fixed_inc (k n : Nat) (l r : Side) (h : n+1<2^k) :
    Progress (left 3 (bits k n l) r) (right 1 (bits k (n+1) l) r) := by
  induction k generalizing n r with
  | zero => simp at h
  | succ k ih =>
    rw [Nat.pow_succ] at h
    by_cases he : n%2=0
    · have hn : n=2*(n/2) := by omega
      rw [hn,bits_even,bits_odd]
      exact ⟨7,by decide,left_even _ _⟩
    · have hn : n=2*(n/2)+1 := by omega
      rw [show n+1=2*(n/2+1) by omega,bits_even,hn,bits_odd]
      simp only [show (2*(n/2)+1)/2=n/2 by omega]
      have h0 : Progress (left 3 (word [false,false,false,true] (bits k (n/2) l)) r)
          (left 3 (bits k (n/2) l) (word [true,true,true,true] r)) := ⟨4,by decide,left_carry _ _⟩
      exact (h0.thenReach (ih (n/2) _ (by omega)).reach).thenReach ⟨4,left_return _ _⟩

theorem fixed_run (u k n : Nat) (l : Side) (a : Bool) (m : Nat) (hp : 0<m)
    (hu : u≤gap m) (hk : n+u<2^k) :
    Reach (frame (bits k n l) a m) (frame (bits k (n+u) l) a (m+u)) := by
  induction u generalizing n m with
  | zero => simpa using Reach.refl (frame (bits k n l) a m)
  | succ u ih =>
    have h0 := frame_inc a m hp (by omega) (fixed_inc k n l (marker a (R m)) (by omega))
    have h1 := ih (n+1) (m+1) (by omega) (by rw [gap_add m 1 hp (by omega)]; omega) (by omega)
    simpa only [show n+1+u=n+(u+1) by omega,show m+1+u=m+(u+1) by omega] using h0.reach.trans h1

theorem fixed_max (k : Nat) (l : Side) (a : Bool) (m : Nat) (hp : 0<m) (hu : 2^k-1≤gap m) :
    Reach (frame (bits k 0 l) a m) (frame (bits k (2^k-1) l) a (m+(2^k-1))) := by
  have hh := Nat.two_pow_pos k
  simpa using fixed_run (2^k-1) k 0 l a m hp hu (by omega)

#print axioms D_run
#print axioms start_reset0
#print axioms start_reset1
#print axioms fixed_max
end BB6.Agent46Raw13Sk26
