import Raw13Sk26Reset

namespace BB6.Agent46Raw13Sk26
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46Raw13Coupled6Quotient
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def ResetInv (m : Nat) : Prop := 2≤m ∧ ∃ j v, gap m+1=2^j*(2*v+1) ∧ 2≤v

theorem gap_shift (j m : Nat) (hm : 0<m) :
    gap (2^j*m)+1=2^j*(gap m+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ,show 2^j*2*m=2*(2^j*m) by simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm],
        gap_even _ (Nat.mul_pos (Nat.two_pow_pos j) hm)]
    rw [Nat.mul_comm (2^j) 2,Nat.mul_assoc]
    omega

theorem pow4_eq (k : Nat) : 4^k=2^(2*k) := by rw [Nat.pow_mul]

theorem reset_arith (k j m : Nat) (a : Bool) (hm : 0<m) (hk : 2^k≤gap m) (hj : k≤j) :
    let s := m+(2^k-1)
    let m' := 2^j*(4*s+2*ab a+1)
    gap m≤gap m' ∧ ResetInv m' := by
  dsimp only
  let P := 2^k
  let Q := 2^j
  let s := m+(P-1)
  let g := gap m-(P-1)
  let x := 4*s+2*ab a+1
  have hP : 0<P := Nat.two_pow_pos k
  have hQ : 0<Q := Nat.two_pow_pos j
  have hPQ : P≤Q := Nat.pow_le_pow_right (by decide) hj
  have hs : 0<s := by dsimp [s]; omega
  have hg : 0<g := by dsimp [g]; omega
  have hx : 0<x := by dsimp [x]; omega
  have ha : ab a≤1 := by cases a <;> decide
  have hgs : gap s=g := gap_add m (P-1) hm (by omega)
  have he : gap (Q*x)+1=Q*(4*g+3-2*ab a) := by
    rw [show Q=2^j by rfl,gap_shift j x hx]
    change 2^j*(gap (4*s+2*ab a+1)+1)=2^j*(4*g+3-2*ab a)
    rw [gap_marker_succ a s hs,hgs]
  have hlow : gap m+1≤Q*(4*g+3-2*ab a) := by
    have h1 := Nat.mul_le_mul_left Q (show g+1≤4*g+3-2*ab a by omega)
    have h2 : g≤Q*g := Nat.le_mul_of_pos_left g hQ
    have h3 : gap m+1=P+g := by dsimp [g]; omega
    rw [Nat.mul_add,Nat.mul_one] at h1
    omega
  change gap m≤gap (Q*x) ∧ ResetInv (Q*x)
  refine ⟨by omega,?_,?_⟩
  · have hx2 : 2≤x := by dsimp [x]; omega
    have h2 : x≤Q*x := Nat.le_mul_of_pos_left x hQ
    omega
  · cases a
    · refine ⟨j,2*g+1,?_,by omega⟩
      rw [he]
      congr 1
      change 4*g+3-2*0=2*(2*g+1)+1
      omega
    · refine ⟨j,2*g,?_,by omega⟩
      rw [he]
      congr 1
      change 4*g+3-2*1=2*(2*g)+1
      omega

theorem step_reset0 (n m : Nat) (a : Bool) (hm : 0<m) (hn : 0<n) (hg : n≤gap m) :
    ∃ v m', Reach (E0 n a m) (E0 v true m') ∧ v<n ∧ v≤gap m' ∧ ResetInv m' := by
  obtain ⟨k,v,hv⟩ := factor_odd n hn
  have hP := Nat.two_pow_pos k
  have hP' : 2^k≤n := by rw [hv]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hv' : 2*v+1≤n := by rw [hv]; exact Nat.le_mul_of_pos_left _ hP
  let m' := 4^k*(4*(m+(2^k-1))+2*ab a+1)
  have h0 := drop_K k (K v) a m hm (by omega)
  have hK : K n=bits k 0 (word [false,false,true,false] (K v)) := by rw [hv,K_decomp]
  have h0' : Reach (E0 n a m) (E0 v true m') := by simpa only [E0,hK,m'] using h0
  have h1 := reset_arith k (2*k) m a hm (by omega) (by omega)
  rw [←pow4_eq] at h1
  change gap m≤gap m' ∧ ResetInv m' at h1
  exact ⟨v,m',h0',by omega,by omega,h1.2⟩

theorem step_reset1 (k v m : Nat) (a : Bool) (hm : 0<m)
    (hP : 2^(k+1)≤gap m) (hn : 2^(k+1)*(2*v+1)≤4*gap m) :
    ∃ m', Reach (E1 (2^(k+1)*(2*v+1)) a m) (E0 v false m') ∧ v≤gap m' ∧ ResetInv m' := by
  let m' := 2*4^k*(4*(m+(2^(k+1)-1))+2*ab a+1)
  have h0 := drop_J k (K v) a m hm (by omega)
  have h0' : Reach (E1 (2^(k+1)*(2*v+1)) a m) (E0 v false m') := by
    simpa only [E1,E0,J_decomp,m'] using h0
  have h1 := reset_arith (k+1) (2*k+1) m a hm hP (by omega)
  have hQ : 2^(2*k+1)=2*4^k := by rw [Nat.pow_succ,←pow4_eq,Nat.mul_comm]
  rw [hQ] at h1
  have htwo : 2≤2^(k+1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
  have hlow := Nat.mul_le_mul_right (2*v+1) htwo
  change gap m≤gap m' ∧ ResetInv m' at h1
  exact ⟨m',h0',by omega,h1.2⟩

theorem reset0 (n m : Nat) (a : Bool) (hm : 0<m) (hn : 0<n) (hg : n≤gap m) :
    ∃ m', Reach (E0 n a m) (E0 0 true m') ∧ ResetInv m' := by
  obtain ⟨v,m',h0,hv,hv',hi⟩ := step_reset0 n m a hm hn hg
  by_cases hz : v=0
  · subst v; exact ⟨m',h0,hi⟩
  · obtain ⟨m'',h1,hi'⟩ := reset0 v m' true (by have := hi.1; omega) (by omega) hv'
    exact ⟨m'',h0.trans h1,hi'⟩
termination_by n
decreasing_by omega

theorem reset1 (k v m : Nat) (a : Bool) (hm : 0<m)
    (hP : 2^(k+1)≤gap m) (hn : 2^(k+1)*(2*v+1)≤4*gap m) :
    ∃ m' a', Reach (E1 (2^(k+1)*(2*v+1)) a m) (E0 0 a' m') ∧ ResetInv m' := by
  obtain ⟨m',h0,hv,hi⟩ := step_reset1 k v m a hm hP hn
  by_cases hz : v=0
  · subst v; exact ⟨m',false,h0,hi⟩
  · obtain ⟨m'',h1,hi'⟩ := reset0 v m' false (by have := hi.1; omega) (by omega) hv
    exact ⟨m'',true,h0.trans h1,hi'⟩

theorem E0_zero (a : Bool) (m : Nat) : E0 0 a m=D 0 a m := by simp [E0,D]

theorem D0_next (m : Nat) (hm : 0<m) :
    ∃ m', Progress (D 0 false m) (D 0 true m') ∧ ResetInv m' := by
  have h0 := D_finish 0 false m hm
  have h1 := start_reset0 (gap m) (m+gap m) (by omega) (gap_finish m hm)
  have hpow := gap_finish_pow m hm
  have hgap : gap (m+gap m+1)=m+gap m := by rw [hpow,gap_pow]; omega
  obtain ⟨m',h2,hi⟩ := reset0 (gap m+1) (m+gap m+1) true (by omega) (by omega) (by omega)
  rw [E0_zero] at h2
  simp only [Nat.zero_add] at h0
  exact ⟨m',(h0.thenProgress h1).thenReach h2,hi⟩

theorem D1_next (m : Nat) (hi : ResetInv m) :
    ∃ m' a', Progress (D 0 true m) (D 0 a' m') ∧ ResetInv m' := by
  obtain ⟨hm,k,v,hv,hv2⟩ := hi
  let w := 2^m.log2
  have h0 := D_finish 0 true m (by omega)
  have h1 := start_reset1 (gap m) (m+gap m) (by omega) (gap_finish m (by omega))
  have hp : m+gap m+1=2*w := by rw [gap_finish_pow m (by omega),Nat.pow_succ]; dsimp [w]; omega
  have hdiv : (m+gap m+1)/2=w := by omega
  have hw : 0<w := Nat.two_pow_pos m.log2
  have hw2 : 2≤w := by
    have h := (Nat.le_log2 (n:=m) (by omega)).2 (show 2^1≤m by omega)
    exact Nat.pow_le_pow_right (n:=2) (by decide) h
  have hG : gap m+1≤w := gap_lt_width m (by omega)
  have hgw : gap w=w-1 := gap_pow m.log2
  have hPv : 5*2^k≤gap m+1 := by
    rw [hv,Nat.mul_comm 5]
    exact Nat.mul_le_mul_left _ (by omega)
  have hP : 2^(k+1)≤gap w := by rw [Nat.pow_succ,hgw]; omega
  have hn : 2^(k+1)*(2*v+1)=2*(gap m+1) := by
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc,←hv]
  obtain ⟨m',a',h2,hi'⟩ := reset1 k v w false hw hP (by rw [hn,hgw]; omega)
  rw [hn,E0_zero] at h2
  rw [hdiv] at h1
  simp only [Nat.zero_add] at h0
  exact ⟨m',a',(h0.thenProgress h1).thenReach h2,hi'⟩

theorem D_next (a : Bool) (m : Nat) (hi : ResetInv m) :
    ∃ m' a', Progress (D 0 a m) (D 0 a' m') ∧ ResetInv m' := by
  cases a
  · obtain ⟨m',h,hi'⟩ := D0_next m (by have := hi.1; omega)
    exact ⟨m',true,h,hi'⟩
  · exact D1_next m hi

theorem seed : Reach (left 0 zside zside) (D 0 false 11) := by
  rw [D,frame,L_zero,show R 11=word [true,true,true,true,true,false,true,true] zside by
    rw [show 11=2*5+1 by decide,R_odd _ (by decide),show 5=2*2+1 by decide,R_odd _ (by decide),show 2=2*1 by decide,R_even _ (by decide),R_one]; rfl]
  exact ⟨85,rfl⟩

theorem seed_inv : ResetInv 11 := ⟨by decide,0,2,by decide,by decide⟩

theorem sk26_never : NeverHalts sk26 := by
  let P (c : IZ) : Prop := ∃ a m, c=D 0 a m ∧ ResetInv m
  apply infinite_of_progress (P:=P) seed ⟨false,11,rfl,seed_inv⟩
  intro c hc
  obtain ⟨a,m,rfl,hi⟩ := hc
  obtain ⟨m',a',h,hi'⟩ := D_next a m hi
  exact ⟨D 0 a' m',⟨a',m',rfl,hi'⟩,h⟩

theorem never (e f : Bool) (m : Machine) (hm : compatible (p e f) m) : NeverHalts m := never_of_sk26 e f sk26_never m hm

theorem bound (e f : Bool) (N : Nat) (m : Machine) (hm : compatible (p e f) m) : WeightedBound N m :=
  (cover_of_sk26 e f N sk26_never).sound m hm

#print axioms sk26_never
#print axioms never
#print axioms bound
end BB6.Agent46Raw13Sk26
