import Raw13Sk26Counter

namespace BB6.Agent46Raw13Sk26
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def ab (a : Bool) : Nat := a.toNat

theorem R_marker (a : Bool) (m : Nat) (hp : 0<m) :
    marker a (R m) = R (4*m+2*ab a) := by
  cases a
  · change marker false (R m) = R (4*m)
    rw [show 4*m=2*(2*m) by omega,R_even _ (by omega),R_even _ hp]
    rfl
  · change marker true (R m) = R (4*m+2)
    rw [show 4*m+2=2*(2*m+1) by omega,R_even _ (by omega),R_odd _ hp]
    rfl

theorem gap_marker (a : Bool) (m : Nat) (hp : 0<m) :
    gap (4*m+2*ab a)>0 := by
  cases a
  · change gap (4*m)>0
    rw [show 4*m=2*(2*m) by omega,gap_even _ (by omega)]
    omega
  · change gap (4*m+2)>0
    rw [show 4*m+2=2*(2*m+1) by omega,gap_even _ (by omega)]
    omega

theorem gap_marker_succ (a : Bool) (m : Nat) (hp : 0<m) :
    gap (4*m+2*ab a+1)+1=4*gap m+3-2*ab a := by
  cases a
  · change gap (4*m+1)+1=4*gap m+3
    rw [show 4*m+1=2*(2*m)+1 by omega,gap_odd _ (by omega),gap_even _ hp]
    omega
  · change gap (4*m+3)+1=4*gap m+1
    rw [show 4*m+3=2*(2*m+1)+1 by omega,gap_odd _ (by omega),gap_odd _ hp]
    omega

theorem eat_L (l : Side) (t : Nat) (ht : 0<t) :
    Reach (left 3 (word [false,false,false,true] l) (R t)) (left 3 l (R (4*t+3))) := by
  rw [show 4*t+3=2*(2*t+1)+1 by omega,R_odd _ (by omega),R_odd _ ht]
  exact ⟨4,rfl⟩

theorem eat_K (l : Side) (t : Nat) (ht : 0<t) (hg : 0<gap t) :
    Reach (left 3 (word [false,false,true,false] l) (R t)) (frame l true (t+1)) := by
  have h0 (r : Side) : Reach (left 3 (word [false,false,true,false] l) (push true r))
      (right 2 (saved true l) (push true r)) := ⟨5,rfl⟩
  have h1 := h0 (pop (R t)); rw [R_push t ht] at h1
  have h2 := right_increment t (saved true l) ht hg
  have h3 := exit_right true l (pop (R (t+1))); rw [R_push _ (by omega)] at h3
  exact (h1.trans h2).trans h3

theorem eat_J (l : Side) (t : Nat) (ht : 0<t) (hg : 0<gap t) :
    Reach (left 3 (word [true,false] l) (R t)) (left 3 l (R (2*(t+1)))) := by
  have h0 (r : Side) : Reach (left 3 (word [true,false] l) (push true r))
      (right 2 (word [true,true] l) (push true r)) := ⟨3,rfl⟩
  have h1 := h0 (pop (R t)); rw [R_push t ht] at h1
  have h2 := right_increment t (word [true,true] l) ht hg
  rw [R_even _ (by omega)]
  exact (h1.trans h2).trans ⟨2,right_return _ _⟩

theorem pow4_pos (k : Nat) : 0<4^k := Nat.pow_pos (by decide)

theorem gap_allones_append (k t : Nat) (hp : 0<t) :
    gap (4^k*(t+1)-1)=4^k*gap t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := pow4_pos k
    have he : 4^k*(t+1)≥2 := by
      have h := Nat.mul_le_mul_left (4^k) (show 2≤t+1 by omega)
      omega
    rw [Nat.pow_succ,show 4^k*4*(t+1)-1=2*(2*(4^k*(t+1)-1)+1)+1 by
          rw [Nat.mul_comm (4^k) 4,Nat.mul_assoc]; omega,
        gap_odd _ (by omega),gap_odd _ (by omega),ih]
    rw [Nat.mul_comm (4^k) 4,Nat.mul_assoc]
    omega

theorem eat_max (k : Nat) (l : Side) (t : Nat) (hp : 0<t) :
    Reach (left 3 (bits k (2^k-1) l) (R t)) (left 3 l (R (4^k*(t+1)-1))) := by
  induction k generalizing t with
  | zero => simpa [bits] using Reach.refl (left 3 l (R t))
  | succ k ih =>
    have hk := Nat.two_pow_pos k
    rw [Nat.pow_succ,show 2^k*2-1=2*(2^k-1)+1 by omega,bits_odd]
    have h0 := eat_L (bits k (2^k-1) l) t hp
    have h1 := ih (4*t+3) (by omega)
    have he : 4^k*(4*t+3+1)-1=4^(k+1)*(t+1)-1 := by
      rw [Nat.pow_succ, Nat.mul_assoc]
      congr 1
    rw [he] at h1
    exact h0.trans h1

-- Convert the low k zero blocks into ones, then remove the least nonzero digit.
theorem drop_K (k : Nat) (l : Side) (a : Bool) (m : Nat) (hp : 0<m)
    (hu : 2^k-1≤gap m) :
    Reach (frame (bits k 0 (word [false,false,true,false] l)) a m)
      (frame l true (4^k*(4*(m+(2^k-1))+2*ab a+1))) := by
  let s := m+(2^k-1)
  let t := 4*s+2*ab a
  let u := 4^k*(t+1)-1
  have hs : 0<s := by dsimp [s]; omega
  have ht : 0<t := by dsimp [t]; omega
  have h0 := fixed_max k (word [false,false,true,false] l) a m hp hu
  have h1 := eat_max k (word [false,false,true,false] l) t ht
  have he : marker a (R s) = R t := R_marker a s hs
  change Reach (frame (bits k 0 (word [false,false,true,false] l)) a m)
      (left 3 (bits k (2^k-1) (word [false,false,true,false] l)) (marker a (R s))) at h0
  rw [he] at h0
  have hg : 0<gap u := by
    dsimp [u]; rw [gap_allones_append k t ht]
    exact Nat.mul_pos (pow4_pos k) (gap_marker a s hs)
  have hup : 0<u := by
    have h := Nat.mul_le_mul_left (4^k) (show 2≤t+1 by omega)
    have := pow4_pos k
    dsimp [u]; omega
  have h2 := eat_K l u hup hg
  have hu' : u+1=4^k*(t+1) := by
    have h := Nat.mul_pos (pow4_pos k) (show 0<t+1 by omega)
    dsimp [u]; omega
  rw [hu'] at h2
  exact (h0.trans h1).trans h2

theorem drop_J (k : Nat) (l : Side) (a : Bool) (m : Nat) (hp : 0<m)
    (hu : 2^(k+1)-1≤gap m) :
    Reach (frame (bits (k+1) 0 (word [true,false] l)) a m)
      (frame l false (2*4^k*(4*(m+(2^(k+1)-1))+2*ab a+1))) := by
  let s := m+(2^(k+1)-1)
  let t := 4*s+2*ab a
  let u := 4^(k+1)*(t+1)-1
  have hs : 0<s := by dsimp [s]; omega
  have ht : 0<t := by dsimp [t]; omega
  have h0 := fixed_max (k+1) (word [true,false] l) a m hp hu
  have h1 := eat_max (k+1) (word [true,false] l) t ht
  have he : marker a (R s) = R t := R_marker a s hs
  change Reach (frame (bits (k+1) 0 (word [true,false] l)) a m)
      (left 3 (bits (k+1) (2^(k+1)-1) (word [true,false] l)) (marker a (R s))) at h0
  rw [he] at h0
  have hg : 0<gap u := by
    dsimp [u]; rw [gap_allones_append (k+1) t ht]
    exact Nat.mul_pos (pow4_pos (k+1)) (gap_marker a s hs)
  have hup : 0<u := by
    have h := Nat.mul_le_mul_left (4^(k+1)) (show 2≤t+1 by omega)
    have := pow4_pos (k+1)
    dsimp [u]; omega
  have h2 := eat_J l u hup hg
  have hu' : u+1=4^(k+1)*(t+1) := by
    have h := Nat.mul_pos (pow4_pos (k+1)) (show 0<t+1 by omega)
    dsimp [u]; omega
  rw [hu'] at h2
  have hx : 2*(4^(k+1)*(t+1))=4*(2*4^k*(t+1)) := by rw [Nat.pow_succ]; simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  rw [hx,← show marker false (R (2*4^k*(t+1))) = R (4*(2*4^k*(t+1))) from R_marker false _ (Nat.mul_pos (Nat.mul_pos (by decide) (pow4_pos k)) (by omega))] at h2
  exact (h0.trans h1).trans h2

theorem factor_odd (n : Nat) (h : 0<n) : ∃ k v, n=2^k*(2*v+1) := by
  by_cases he : n%2=1
  · exact ⟨0,n/2,by simp; omega⟩
  · have hn : 0<n/2 := by omega
    obtain ⟨k,v,hv⟩ := factor_odd (n/2) hn
    exact ⟨k+1,v,by rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc,←hv]; omega⟩
termination_by n
decreasing_by omega

theorem K_decomp (k v : Nat) : K (2^k*(2*v+1)) = bits k 0 (word [false,false,true,false] (K v)) := by
  induction k with
  | zero => simp [bits]
  | succ k ih =>
    rw [Nat.pow_succ,show 2^k*2*(2*v+1)=2*(2^k*(2*v+1)) by simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm],K_even,ih]
    rfl

theorem J_decomp (k v : Nat) : J (2^k*(2*v+1)) = bits k 0 (word [true,false] (K v)) := by
  induction k with
  | zero => simp [bits,K]
  | succ k ih =>
    rw [Nat.pow_succ,show 2^k*2*(2*v+1)=2*(2^k*(2*v+1)) by simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm],J_even,ih]
    rfl

#print axioms drop_K
#print axioms drop_J
#print axioms K_decomp
#print axioms J_decomp
end BB6.Agent46Raw13Sk26
