import Raw13Sk26Tape

namespace BB6.Agent46Raw13Sk26
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def J (n : Nat) : Side :=
  if n = 0 then zside else word [n%2==1,false,false,false] (J (n/2))
termination_by n
decreasing_by omega

def R (n : Nat) : Side :=
  if n ≤ 1 then word [true,true] zside else word [true,n%2==1] (R (n/2))
termination_by n
decreasing_by omega

def L (n : Nat) : Side := word [false,false,false] (J n)
def K (n : Nat) : Side := word [false,false] (J n)

@[simp] theorem J_zero : J 0 = zside := by rw [J]; rfl
@[simp] theorem J_even (n : Nat) : J (2*n) = word [false,false,false,false] (J n) := by
  by_cases h : n=0
  · subst n; simp
  · rw [J]; simp [show 2*n ≠ 0 by omega,show 2*n/2=n by omega,show 2*n%2=0 by omega]
@[simp] theorem J_odd (n : Nat) : J (2*n+1) = word [true,false,false,false] (J n) := by
  rw [J]; simp [show 2*n+1 ≠ 0 by omega,show (2*n+1)/2=n by omega,show (2*n+1)%2=1 by omega]
@[simp] theorem R_one : R 1 = word [true,true] zside := by rw [R]; rfl
@[simp] theorem R_even (n : Nat) (h : 0<n) : R (2*n) = word [true,false] (R n) := by
  rw [R]; simp [show ¬2*n≤1 by omega,show 2*n/2=n by omega,show 2*n%2=0 by omega]
@[simp] theorem R_odd (n : Nat) (h : 0<n) : R (2*n+1) = word [true,true] (R n) := by
  rw [R]; simp [show ¬2*n+1≤1 by omega,show (2*n+1)/2=n by omega,show (2*n+1)%2=1 by omega]
@[simp] theorem L_zero : L 0 = zside := by simp [L]
@[simp] theorem K_zero : K 0 = zside := by simp [K]
@[simp] theorem L_even (n : Nat) : L (2*n) = word [false,false,false,false] (L n) := by simp [L]
@[simp] theorem L_odd (n : Nat) : L (2*n+1) = word [false,false,false,true] (L n) := by simp [L]
@[simp] theorem K_even (n : Nat) : K (2*n) = word [false,false,false,false] (K n) := by simp [K]
@[simp] theorem K_odd (n : Nat) : K (2*n+1) = word [false,false,true,false] (K n) := by simp [K]

-- Arbitrary-tail finite rules. All counts are checked in the quotient machine.
theorem left_even (l r : Side) : runI 7 (left 3 (word [false,false,false,false] l) r) =
    some (right 1 (word [false,false,false,true] l) r) := rfl

theorem left_carry (l r : Side) : runI 4 (left 3 (word [false,false,false,true] l) r) =
    some (left 3 l (word [true,true,true,true] r)) := rfl

theorem left_return (l r : Side) : runI 4 (right 1 l (word [true,true,true,true] r)) =
    some (right 1 (word [false,false,false,false] l) r) := rfl

theorem right_even (l r : Side) : runI 3 (right 2 l (word [true,false] r)) =
    some (left 3 l (word [true,true] r)) := rfl

theorem right_carry (l r : Side) : runI 2 (right 2 l (word [true,true] r)) =
    some (right 2 (word [true,true] l) r) := rfl

theorem right_return (l r : Side) : runI 2 (left 3 (word [true,true] l) r) =
    some (left 3 l (word [true,false] r)) := rfl

theorem right_overflow (l : Side) : runI 6 (right 2 (push true l) (R 1)) =
    some (left 3 l (R 2)) := by rw [R_one,show R 2 = word [true,false] (R 1) by exact R_even 1 (by decide),R_one]; rfl

-- Prefix handling before/after incrementing the right counter.
def marker (a : Bool) (r : Side) : Side := word [true,false,true,a] r
def saved (a : Bool) (l : Side) : Side := word [true,true,true,!a] l

theorem enter_right (a : Bool) (l r : Side) : Reach (right 1 l (marker a (push true r)))
    (right 2 (saved a l) (push true r)) := by
  cases a
  · exact ⟨10,rfl⟩
  · exact ⟨4,rfl⟩

theorem exit_right (a : Bool) (l r : Side) : Reach (left 3 (saved a l) (push true r))
    (left 3 l (marker a (push true r))) := by
  cases a
  · exact ⟨4,rfl⟩
  · exact ⟨10,rfl⟩

theorem R_head (n : Nat) (h : 0<n) : R n 0 = true := by
  rw [R]
  split <;> rfl

theorem R_push (n : Nat) (h : 0<n) : push true (pop (R n)) = R n := by
  rw [← R_head n h,push_head_tail]

theorem left_increment (n : Nat) (r : Side) : Progress (left 3 (L n) r) (right 1 (L (n+1)) r) := by
  by_cases he : n%2=0
  · have h : n=2*(n/2) := by omega
    rw [h, L_even, L_odd]
    exact ⟨7,by decide,left_even (L (n/2)) r⟩
  · have h : n=2*(n/2)+1 := by omega
    have hnext : n+1=2*(n/2+1) := by omega
    rw [hnext,L_even,h,L_odd]
    simp only [show (2*(n/2)+1)/2=n/2 by omega]
    have h0 : Progress (left 3 (word [false,false,false,true] (L (n/2))) r)
        (left 3 (L (n/2)) (word [true,true,true,true] r)) := ⟨4,by decide,left_carry _ _⟩
    have h1 := left_increment (n/2) (word [true,true,true,true] r)
    exact (h0.thenReach h1.reach).thenReach ⟨4,left_return _ _⟩
termination_by n
decreasing_by omega

-- Distance to the last value at the current binary width.
def gap (n : Nat) : Nat := 2^(n.log2+1)-1-n

theorem gap_one : gap 1=0 := by decide

theorem log2_odd (n : Nat) (h : 0<n) : (2*n+1).log2 = n.log2+1 := by
  rw [Nat.log2_def]
  rw [if_pos (by omega),show (2*n+1)/2=n by omega]

theorem gap_even (n : Nat) (h : 0<n) : gap (2*n)=2*gap n+1 := by
  have hh := Nat.lt_log2_self (n:=n)
  unfold gap
  rw [Nat.log2_two_mul (by omega),show n.log2+1+1=(n.log2+1)+1 by omega,Nat.pow_succ]
  omega

theorem gap_odd (n : Nat) (h : 0<n) : gap (2*n+1)=2*gap n := by
  have hh := Nat.lt_log2_self (n:=n)
  unfold gap
  rw [log2_odd n h,show n.log2+1+1=(n.log2+1)+1 by omega,Nat.pow_succ]
  omega

theorem right_increment (n : Nat) (l : Side) (hp : 0<n) (hg : 0<gap n) :
    Reach (right 2 l (R n)) (left 3 l (R (n+1))) := by
  have hgt : 1<n := by
    by_cases h : n=1
    · subst n; simp [gap_one] at hg
    · omega
  by_cases he : n%2=0
  · have h : n=2*(n/2) := by omega
    have hh : 0<n/2 := by omega
    rw [h,R_even _ hh,R_odd _ hh]
    exact ⟨3,right_even l (R (n/2))⟩
  · have h : n=2*(n/2)+1 := by omega
    have hh : 0<n/2 := by omega
    have hgap : 0<gap (n/2) := by rw [h,gap_odd _ hh] at hg; omega
    rw [show n+1=2*(n/2+1) by omega,R_even _ (by omega),h,R_odd _ hh]
    simp only [show (2*(n/2)+1)/2=n/2 by omega]
    exact (Reach.trans ⟨2,right_carry l (R (n/2))⟩ (right_increment (n/2) (word [true,true] l) hh hgap)).trans ⟨2,right_return l (R (n/2+1))⟩
termination_by n
decreasing_by omega

theorem right_inc_all (n : Nat) (l : Side) (hp : 0<n) (hg : gap n=0) :
    Reach (right 2 (push true l) (R n)) (left 3 l (R (n+1))) := by
  by_cases hn : n=1
  · subst n; exact ⟨6,right_overflow l⟩
  · have hh : 0<n/2 := by omega
    have he : n%2≠0 := by
      intro h; have h' : n=2*(n/2) := by omega
      rw [h',gap_even _ hh] at hg; omega
    have h : n=2*(n/2)+1 := by omega
    have hgap : gap (n/2)=0 := by rw [h,gap_odd _ hh] at hg; omega
    rw [show n+1=2*(n/2+1) by omega,R_even _ (by omega),h,R_odd _ hh]
    simp only [show (2*(n/2)+1)/2=n/2 by omega]
    have h0 : Reach (right 2 (push true l) (word [true,true] (R (n/2))))
        (right 2 (push true (word [true,true] l)) (R (n/2))) := ⟨2,rfl⟩
    exact (h0.trans (right_inc_all (n/2) (word [true,true] l) hh hgap)).trans ⟨2,right_return l (R (n/2+1))⟩
termination_by n
decreasing_by omega

#print axioms left_increment
#print axioms right_increment
#print axioms right_inc_all
end BB6.Agent46Raw13Sk26
