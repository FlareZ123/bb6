import Std
namespace BB6.Agent10FourTokenPeriod
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- A difference between distinct negative beta phase numerators has both
    dyadic and ternary divisibility. The power of two cancels exactly against
    the near-rational-cycle deviation bound. -/
theorem pair_bound_ordered {a b c d u v r C : Nat}
    (huv : u < v) (hr : r ≤ u)
    (hu2 : 2^(a+1) ∣ u-r) (hv2 : 2^(b+1) ∣ v-r)
    (hu3 : 3^c ∣ u) (hv3 : 3^d ∣ v)
    (hv : 3^b*(v-r) ≤ C*r*2^(b+1)) :
    3^(min a b + min c d) ≤ C*r := by
  let m := min a b
  let n := min c d
  have hm_a : m+1 ≤ a+1 := by dsimp [m]; omega
  have hm_b : m+1 ≤ b+1 := by dsimp [m]; omega
  have hn_c : n ≤ c := Nat.min_le_left _ _
  have hn_d : n ≤ d := Nat.min_le_right _ _
  have h2u := Nat.dvd_trans (Nat.pow_dvd_pow 2 hm_a) hu2
  have h2v := Nat.dvd_trans (Nat.pow_dvd_pow 2 hm_b) hv2
  have h3u := Nat.dvd_trans (Nat.pow_dvd_pow 3 hn_c) hu3
  have h3v := Nat.dvd_trans (Nat.pow_dvd_pow 3 hn_d) hv3
  have hdiff : v-r-(u-r)=v-u := by omega
  have h2 : 2^(m+1) ∣ v-u := hdiff ▸ Nat.dvd_sub h2v h2u
  have h3 : 3^n ∣ v-u := Nat.dvd_sub h3v h3u
  have hcop : (2^(m+1)).Coprime (3^n) :=
    (Nat.Coprime.pow_left (m+1) (by decide : Nat.Coprime 2 3)).pow_right n
  have hlow : 2^(m+1)*3^n ≤ v-u := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2 h3)
  have hlow' : 3^b*(2^(m+1)*3^n) ≤ 3^b*(v-r) :=
    Nat.mul_le_mul_left _ (Nat.le_trans hlow (by omega))
  have h0 := Nat.le_trans hlow' hv
  have hmb : m ≤ b := Nat.min_le_right _ _
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hmb
  rw [hj,Nat.pow_add 3 m j,show m+j+1=m+1+j by omega,Nat.pow_add 2 (m+1) j] at h0
  have h1 : 2^(m+1)*(3^(m+n)*3^j) ≤ 2^(m+1)*(C*r*2^j) := by
    rw [Nat.pow_add 3 m n]
    calc
      _ = 3^m*3^j*(2^(m+1)*3^n) := by ac_rfl
      _ ≤ C*r*(2^(m+1)*2^j) := h0
      _ = _ := by ac_rfl
  have h2' := Nat.le_of_mul_le_mul_left h1 (Nat.two_pow_pos _)
  have h3' : 3^(m+n)*2^j ≤ C*r*2^j := Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) j)) h2'
  exact Nat.le_of_mul_le_mul_right h3' (Nat.two_pow_pos _)

theorem pair_bound {a b c d u v r C : Nat}
    (hne : u ≠ v) (hru : r ≤ u) (hrv : r ≤ v)
    (hu2 : 2^(a+1) ∣ u-r) (hv2 : 2^(b+1) ∣ v-r)
    (hu3 : 3^c ∣ u) (hv3 : 3^d ∣ v)
    (hu : 3^a*(u-r) ≤ C*r*2^(a+1))
    (hv : 3^b*(v-r) ≤ C*r*2^(b+1)) :
    3^(min a b + min c d) ≤ C*r := by
  by_cases h : u<v
  · exact pair_bound_ordered h hru hu2 hv2 hu3 hv3 hv
  · rw [Nat.min_comm a b,Nat.min_comm c d]
    exact pair_bound_ordered (by omega) hrv hv2 hu2 hv3 hu3 hu

/-- Four cyclic edges, with all pairwise incoming/outgoing minima and the
    individual valuations bounded by T, have total at most 5T/2. -/
theorem four_cycle_budget (a b c d T : Nat)
    (ha : a≤T) (hb : b≤T) (hc : c≤T) (hd : d≤T)
    (h01 : min d a + min a b ≤ T)
    (h02 : min d b + min a c ≤ T)
    (h03 : min d c + min a d ≤ T)
    (h12 : min a b + min b c ≤ T)
    (h13 : min a c + min b d ≤ T)
    (h23 : min b c + min c d ≤ T) :
    2*(a+b+c+d)≤5*T := by omega

theorem pow_max3 (a b : Nat) : 3^(max a b)=max (3^a) (3^b) := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.max_eq_right h,Nat.max_eq_right (Nat.pow_le_pow_right (by decide : 0<3) h)]
  · rw [Nat.max_eq_left h,Nat.max_eq_left (Nat.pow_le_pow_right (by decide : 0<3) h)]

/-- The improved four-phase lower bound. -/
theorem four_lower {a b c d r : Nat} (h : 3^a≤30*r ∧ 3^b≤30*r ∧ 3^c≤30*r ∧ 3^d≤30*r)
    (h01 : 3^(min d a + min a b)≤30*r)
    (h02 : 3^(min d b + min a c)≤30*r)
    (h03 : 3^(min d c + min a d)≤30*r)
    (h12 : 3^(min a b + min b c)≤30*r)
    (h13 : 3^(min a c + min b d)≤30*r)
    (h23 : 3^(min b c + min c d)≤30*r) :
    3^(2*(a+b+c+d))≤(30*r)^5 := by
  let T := max (max (max a b) (max c d)) (max (max (min d a + min a b) (min d b + min a c))
    (max (max (min d c + min a d) (min a b + min b c)) (max (min a c + min b d) (min b c + min c d))))
  have hT : 3^T≤30*r := by
    simp only [T,pow_max3,Nat.max_le]
    exact ⟨⟨⟨h.1,h.2.1⟩,⟨h.2.2.1,h.2.2.2⟩⟩,⟨⟨h01,h02⟩,⟨⟨h03,h12⟩,⟨h13,h23⟩⟩⟩⟩
  have hA : 2*(a+b+c+d)≤5*T := by
    apply four_cycle_budget
    · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  calc
    _ ≤ 3^(5*T) := Nat.pow_le_pow_right (by decide) hA
    _ = (3^T)^5 := by rw [Nat.mul_comm 5 T,Nat.pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left hT 5

/-- Abstract arithmetic bridge for the repeated two-phase modular gcd bound. -/
theorem repeat_two_lower {u v g r : Nat} (huv : u≤v)
    (hg1 : g≤3*3^u) (hg2 : g^2≤25*2^(v-u))
    (hr : 3^(u+v)≤2*r*g) :
    3^(8*(u+v))≤(9*r)^10 := by
  let s := u+v
  let d := v-u
  have hgd : g^6≤25^3*3^(2*d) := by
    have h := Nat.pow_le_pow_left hg2 3
    rw [← Nat.pow_mul,Nat.mul_pow,← Nat.pow_mul] at h
    have h2 : 2^(d*3)≤3^(d*2) := by
      rw [Nat.mul_comm d 3,Nat.mul_comm d 2,Nat.pow_mul,Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide : 2^3≤3^2) d
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (by simpa [Nat.mul_comm] using h2))
  have hgu := Nat.pow_le_pow_left hg1 4
  rw [Nat.mul_pow,← Nat.pow_mul] at hgu
  have hg10 : g^10 ≤ (3^4*25^3)*3^(2*s) := by
    calc
      _ = g^4*g^6 := by rw [← Nat.pow_add]
      _ ≤ (3^4*3^(u*4))*(25^3*3^(2*d)) := Nat.mul_le_mul hgu hgd
      _ = (3^4*25^3)*3^(2*s) := by
        rw [show 2*s=u*4+2*d by dsimp [s,d]; omega,Nat.pow_add]; ac_rfl
  have hpow := Nat.pow_le_pow_left hr 10
  rw [← Nat.pow_mul,Nat.mul_pow,Nat.mul_pow] at hpow
  have hcancel : 3^(8*s)*3^(2*s)≤(9*r)^10*3^(2*s) := by
    calc
      _ = 3^((u+v)*10) := by rw [← Nat.pow_add]; congr 1; dsimp [s]; omega
      _ ≤ (2^10*r^10)*g^10 := by simpa [Nat.mul_assoc] using hpow
      _ ≤ (2^10*r^10)*((3^4*25^3)*3^(2*s)) := Nat.mul_le_mul_left _ hg10
      _ = (2^10*3^4*25^3)*(r^10*3^(2*s)) := by ac_rfl
      _ ≤ 9^10*(r^10*3^(2*s)) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [Nat.mul_pow]; ac_rfl
  exact Nat.le_of_mul_le_mul_right hcancel (Nat.pow_pos (by decide))


/-- The generic exponential tail step, checked once for both valuation cases. -/
theorem tail_step (B C K p n : Nat) (hn : 100≤n)
    (hcoef : C*101^p≤B*100^p) (h : (K*n)^p*C^n≤B^n) :
    (K*(n+1))^p*C^(n+1)≤B^(n+1) := by
  have hlin : 100*(n+1)≤101*n := by omega
  have hpow := Nat.pow_le_pow_left hlin p
  rw [Nat.mul_pow 100 (n+1) p,Nat.mul_pow 101 n p] at hpow
  have hh : 100^p*((K*(n+1))^p*C^(n+1))≤100^p*B^(n+1) := by
    calc
      _ = (100^p*(n+1)^p)*(K^p*(C*C^n)) := by rw [Nat.mul_pow K (n+1) p,Nat.pow_succ C n]; ac_rfl
      _ ≤ (101^p*n^p)*(K^p*(C*C^n)) := Nat.mul_le_mul_right _ hpow
      _ = (C*101^p)*((K*n)^p*C^n) := by rw [Nat.mul_pow K n p]; ac_rfl
      _ ≤ (B*100^p)*B^n := Nat.mul_le_mul hcoef h
      _ = _ := by rw [Nat.pow_succ B n]; ac_rfl
  exact Nat.le_of_mul_le_mul_left hh (Nat.pow_pos (by decide))

theorem tail_four (A : Nat) (hA : 318≤A) : (152*A)^5*27^A≤32^A := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hA
  clear hA
  induction k with
  | zero => decide +kernel
  | succ k ih => exact tail_step 32 27 152 5 (318+k) (by omega) (by decide) ih

theorem tail_repeat (s : Nat) (hs : 140≤s) : (92*s)^10*(3^12)^s≤(4^10)^s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction k with
  | zero => decide +kernel
  | succ k ih => exact tail_step (4^10) (3^12) 92 10 (140+k) (by omega) (by decide) ih

/-- For four full tokens, the first-difference cap and strict slope band give
    the common upper bound on the beta denominator. -/
theorem beta_upper {A D r : Nat} (hD : 0<D) (hDA : D≤A)
    (hhi : r≤D*(2^D-1)) (hs : 2^(A+4+D)<3^(A+4)) :
    16*(2^A*r)<81*A*3^A := by
  have hp : 2^D-1<2^D := by have := Nat.two_pow_pos D; omega
  have hr : r<A*2^D := Nat.lt_of_le_of_lt hhi (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left hp hD) (Nat.mul_le_mul_right _ hDA))
  calc
    _ < 16*(2^A*(A*2^D)) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left hr (Nat.two_pow_pos _)) (by decide)
    _ = A*2^(A+4+D) := by rw [Nat.pow_add 2 (A+4) D,Nat.pow_add 2 A 4]; change _ = A*(2^A*16*2^D); ac_rfl
    _ < A*3^(A+4) := Nat.mul_lt_mul_of_pos_left hs (by omega)
    _ = _ := by rw [Nat.pow_add 3 A 4]; change A*(3^A*81) = _; ac_rfl

theorem four_cutoff {A D r : Nat} (hD : 0<D) (hDA : D≤A)
    (hlo : 3^(2*A)≤(30*r)^5) (hhi : r≤D*(2^D-1))
    (hs : 2^(A+4+D)<3^(A+4)) : A<318 := by
  have hu := beta_upper hD hDA hhi hs
  have h : 2^A*(30*r)<152*A*3^A := by
    apply Nat.lt_of_mul_lt_mul_left (a:=16)
    calc
      _ = 30*(16*(2^A*r)) := by ac_rfl
      _ < 30*(81*A*3^A) := Nat.mul_lt_mul_of_pos_left hu (by decide)
      _ = (30*81)*(A*3^A) := by ac_rfl
      _ ≤ (16*152)*(A*3^A) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ac_rfl
  have hp := Nat.pow_lt_pow_left h (show 5≠0 by decide)
  rw [Nat.mul_pow (2^A) (30*r) 5,Nat.mul_pow (152*A) (3^A) 5,
      ← Nat.pow_mul 2 A 5,Nat.mul_comm A 5,Nat.pow_mul 2 5 A,
      ← Nat.pow_mul 3 A 5,Nat.mul_comm A 5,Nat.pow_mul 3 5 A] at hp
  change 32^A*(30*r)^5<(152*A)^5*243^A at hp
  have hcancel : 32^A*9^A<((152*A)^5*27^A)*9^A := by
    calc
      _ = 32^A*3^(2*A) := by rw [Nat.pow_mul]
      _ ≤ 32^A*(30*r)^5 := Nat.mul_le_mul_left _ hlo
      _ < (152*A)^5*243^A := hp
      _ = _ := by rw [show 243=27*9 by decide,Nat.mul_pow 27 9 A]; ac_rfl
  have hlt := Nat.lt_of_mul_lt_mul_right hcancel
  by_cases hn : A<318
  · exact hn
  · exact False.elim (Nat.not_lt_of_ge (tail_four A (by omega)) hlt)

theorem repeat_cutoff {s D r : Nat} (hD : 0<D) (hDA : D≤2*s)
    (hlo : 3^(8*s)≤(9*r)^10) (hhi : r≤D*(2^D-1))
    (hs : 2^(2*s+4+D)<3^(2*s+4)) : s<140 := by
  have hu := beta_upper hD hDA hhi hs
  rw [Nat.pow_mul 2 2 s,Nat.pow_mul 3 2 s] at hu
  change 16*(4^s*r)<81*(2*s)*9^s at hu
  have h : 4^s*(9*r)<92*s*9^s := by
    apply Nat.lt_of_mul_lt_mul_left (a:=16)
    calc
      _ = 9*(16*(4^s*r)) := by ac_rfl
      _ < 9*(81*(2*s)*9^s) := Nat.mul_lt_mul_of_pos_left hu (by decide)
      _ = (9*81*2)*(s*9^s) := by ac_rfl
      _ ≤ (16*92)*(s*9^s) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ac_rfl
  have hp := Nat.pow_lt_pow_left h (show 10≠0 by decide)
  rw [Nat.mul_pow (4^s) (9*r) 10,Nat.mul_pow (92*s) (9^s) 10,
      ← Nat.pow_mul 4 s 10,Nat.mul_comm s 10,Nat.pow_mul 4 10 s,
      ← Nat.pow_mul 9 s 10,Nat.mul_comm s 10,Nat.pow_mul 9 10 s] at hp
  have hcancel : (4^10)^s*(3^8)^s<((92*s)^10*(3^12)^s)*(3^8)^s := by
    calc
      _ = (4^10)^s*3^(8*s) := by rw [Nat.pow_mul]
      _ ≤ (4^10)^s*(9*r)^10 := Nat.mul_le_mul_left _ hlo
      _ < (92*s)^10*(9^10)^s := hp
      _ = _ := by rw [show 9^10=3^12*3^8 by decide,Nat.mul_pow (3^12) (3^8) s]; ac_rfl
  have hlt := Nat.lt_of_mul_lt_mul_right hcancel
  by_cases hn : s<140
  · exact hn
  · exact False.elim (Nat.not_lt_of_ge (tail_repeat s (by omega)) hlt)

/-- Only three consecutive D values need checking at fixed A. -/
def dmin (A : Nat) : Nat := (3^A).log2+1-A

theorem D_choices {A D : Nat} (hlo : 3^A<2^(A+D)) (hhi : 2^(A+4+D)<3^(A+4)) :
    D=dmin A ∨ D=dmin A+1 ∨ D=dmin A+2 := by
  have hpos : 3^A ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
  have hlog : A≤(3^A).log2 := (Nat.le_log2 hpos).2 (Nat.pow_le_pow_left (by decide) _)
  have hdlo := (Nat.log2_lt hpos).2 hlo
  have h81 : 3^(A+4)<2^((3^A).log2+8) := by
    calc
      _ = 81*3^A := by rw [Nat.pow_add 3 A 4]; change 3^A*81=81*3^A; ac_rfl
      _ < 81*2^((3^A).log2+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self) (by decide)
      _ ≤ 128*2^((3^A).log2+1) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by
        let k := (3^A).log2+1
        change 128*2^k=2^(k+7)
        calc
          _ = 2^k*2^7 := Nat.mul_comm _ _
          _ = _ := (Nat.pow_add 2 k 7).symm
  have hdhi := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).1 (Nat.lt_trans hhi h81)
  unfold dmin
  omega

def absDiff (a b : Nat) := a-b+(b-a)
def cap (A L D : Nat) : Nat := (absDiff (2^(A+L)) (3^A)).gcd (D*(2^D-1))
def slopeCap (A D : Nat) : Nat := (2^(A+4+D)-3^A).gcd ((2^D-1)^2)

def common (A D : Nat) : Bool := decide
  (0<D ∧ D≤A ∧ 3^A<2^(A+D) ∧ 2^(A+4+D)<3^(A+4) ∧ 1<slopeCap A D)

def eligibleFour (A D : Nat) : Bool := common A D && decide (A<9 ∨ 3^(2*A)≤(30*cap A 4 D)^5)
def eligibleRepeat (s D : Nat) : Bool := common (2*s) D && decide (s<6 ∨ 3^(8*s)≤(9*cap s 2 D)^10)
def smallPair (A D : Nat) : Bool := decide (A=4 ∧ (D=3 ∨ D=4) ∨ A=6 ∧ D=4 ∨ A=10 ∧ (D=6 ∨ D=8))

def capCheckFour : Bool := (List.range 318).all fun A => (List.range 3).all fun i =>
  let D := dmin A+i
  !eligibleFour A D || smallPair A D

def capCheckRepeat : Bool := (List.range 140).all fun s => (List.range 3).all fun i =>
  let D := dmin (2*s)+i
  !eligibleRepeat s D || smallPair (2*s) D

theorem cap_four_checked : capCheckFour=true := by decide +kernel
theorem cap_repeat_checked : capCheckRepeat=true := by decide +kernel

theorem pair_four {A D : Nat} (hA : A<318) (hlo : 3^A<2^(A+D)) (hhi : 2^(A+4+D)<3^(A+4))
    (he : eligibleFour A D=true) : smallPair A D=true := by
  have hh := List.all_eq_true.mp cap_four_checked A (List.mem_range.mpr hA)
  obtain ⟨i,hi,heq⟩ : ∃ i<3, D=dmin A+i := by
    rcases D_choices hlo hhi with h|h|h
    · exact ⟨0,by decide,by omega⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
  have h := List.all_eq_true.mp hh i (List.mem_range.mpr hi)
  dsimp only at h
  rw [←heq,he] at h
  exact h

theorem pair_repeat {s D : Nat} (hs : s<140) (hlo : 3^(2*s)<2^(2*s+D)) (hhi : 2^(2*s+4+D)<3^(2*s+4))
    (he : eligibleRepeat s D=true) : smallPair (2*s) D=true := by
  have hh := List.all_eq_true.mp cap_repeat_checked s (List.mem_range.mpr hs)
  obtain ⟨i,hi,heq⟩ : ∃ i<3, D=dmin (2*s)+i := by
    rcases D_choices hlo hhi with h|h|h
    · exact ⟨0,by decide,by omega⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
  have h := List.all_eq_true.mp hh i (List.mem_range.mpr hi)
  dsimp only at h
  rw [←heq,he] at h
  exact h

theorem four_total {A D r : Nat} (hD : 0<D) (hDA : D≤A)
    (hlo : 3^A<2^(A+D)) (hhi : 2^(A+4+D)<3^(A+4))
    (hq : 1<slopeCap A D)
    (hr : r∣D*(2^D-1)) (hrV : r∣absDiff (2^(A+4)) (3^A))
    (hbound : A<9 ∨ 3^(2*A)≤(30*r)^5) : smallPair A D=true := by
  have hH : 0<2^D-1 := by
    have := Nat.pow_lt_pow_right (by decide : 1<2) hD
    simp only [Nat.pow_zero] at this
    omega
  have hrhi := Nat.le_of_dvd (Nat.mul_pos hD hH) hr
  have hA : A<318 := by
    rcases hbound with h|h
    · omega
    · exact four_cutoff hD hDA h hrhi hhi
  have hcap : r≤cap A 4 D := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hD hH)) (Nat.dvd_gcd hrV hr)
  have hb : A<9 ∨ 3^(2*A)≤(30*cap A 4 D)^5 := hbound.imp_right fun h =>
    Nat.le_trans h (Nat.pow_le_pow_left (Nat.mul_le_mul_left 30 hcap) 5)
  apply pair_four hA hlo hhi
  unfold eligibleFour common
  rw [Bool.and_eq_true]; exact ⟨decide_eq_true ⟨hD,hDA,hlo,hhi,hq⟩,decide_eq_true hb⟩

theorem repeat_total {s D r : Nat} (hD : 0<D) (hDA : D≤2*s)
    (hlo : 3^(2*s)<2^(2*s+D)) (hhi : 2^(2*s+4+D)<3^(2*s+4))
    (hq : 1<slopeCap (2*s) D)
    (hr : r∣D*(2^D-1)) (hrV : r∣absDiff (2^(s+2)) (3^s))
    (hbound : s<6 ∨ 3^(8*s)≤(9*r)^10) : smallPair (2*s) D=true := by
  have hH : 0<2^D-1 := by
    have := Nat.pow_lt_pow_right (by decide : 1<2) hD
    simp only [Nat.pow_zero] at this
    omega
  have hrhi := Nat.le_of_dvd (Nat.mul_pos hD hH) hr
  have hs : s<140 := by
    rcases hbound with h|h
    · omega
    · exact repeat_cutoff hD hDA h hrhi hhi
  have hcap : r≤cap s 2 D := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hD hH)) (Nat.dvd_gcd hrV hr)
  have hb : s<6 ∨ 3^(8*s)≤(9*cap s 2 D)^10 := hbound.imp_right fun h =>
    Nat.le_trans h (Nat.pow_le_pow_left (Nat.mul_le_mul_left 9 hcap) 10)
  apply pair_repeat hs hlo hhi
  unfold eligibleRepeat common
  rw [Bool.and_eq_true]; exact ⟨decide_eq_true ⟨hD,hDA,hlo,hhi,hq⟩,decide_eq_true hb⟩

/-- Strict slope band implies these single-token inequalities. -/
def admissible (a d : Nat) : Bool := decide (3*3^a<2^(a+2+d) ∧ 2^(a+d)<2*3^a)
def tokens : List (Nat × Nat) := (List.range 11).flatMap fun a =>
  ((List.range (a+1)).filter (admissible a)).map fun d => (a,d)

/-- The unreduced integer numerator and denominator of the cyclic fixed point
    for z ↦ 3^a*(z+1)/2^(a+1+d), in chronological token order. -/
def affineStep (s : Nat × Nat × Nat) (t : Nat × Nat) : Nat × Nat × Nat :=
  let (P,R,S) := s
  let (a,d) := t
  (P*2^(a+1+d),R*3^a,3^a*(S+P))
def fixedPoint (w : List (Nat × Nat)) : Nat × Nat :=
  let (P,R,S) := w.foldl affineStep (1,1,0)
  (P-R,S)
def strictPoint (w : List (Nat × Nat)) : Bool :=
  let (Q,n) := fixedPoint w
  decide (Q<2*n ∧ n<Q)

def candidate (t u v w : Nat × Nat) : Bool :=
  let A := t.1+u.1+v.1+w.1
  let D := t.2+u.2+v.2+w.2
  if smallPair A D && !(t.1==u.1 && u.1==v.1 && v.1==w.1) then
    let (Q,n) := fixedPoint [t,u,v,w]
    let q := Q/Q.gcd n
    strictPoint [t,u,v,w] && strictPoint [u,v,w,t] &&
      strictPoint [v,w,t,u] && strictPoint [w,t,u,v] &&
      decide (1<q ∧ (2^D-1)^2 % q=0)
  else false

def smallCheck : Bool := tokens.all fun t => tokens.all fun u => tokens.all fun v => tokens.all fun w => !candidate t u v w

theorem small_checked : smallCheck=true := by decide +kernel

theorem token_mem {a d : Nat} (ha : a<11) (hd : d≤a) (h : admissible a d=true) : (a,d)∈tokens := by
  unfold tokens
  exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,
    List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),h⟩,rfl⟩⟩

theorem small_pair_total {A D : Nat} (h : smallPair A D=true) : A≤10 := by
  have h' : A=4 ∧ (D=3 ∨ D=4) ∨ A=6 ∧ D=4 ∨ A=10 ∧ (D=6 ∨ D=8) := of_decide_eq_true h
  omega

theorem no_small_candidate {a b c d e f g h : Nat}
    (hp : smallPair (a+b+c+d) (e+f+g+h)=true)
    (he : e≤a) (hf : f≤b) (hg : g≤c) (hh : h≤d)
    (ht : admissible a e=true) (hu : admissible b f=true)
    (hv : admissible c g=true) (hw : admissible d h=true) :
    candidate (a,e) (b,f) (c,g) (d,h)=false := by
  have hA := small_pair_total hp
  have h1 := List.all_eq_true.mp small_checked _ (token_mem (by omega) he ht)
  have h2 := List.all_eq_true.mp h1 _ (token_mem (by omega) hf hu)
  have h3 := List.all_eq_true.mp h2 _ (token_mem (by omega) hg hv)
  have h4 := List.all_eq_true.mp h3 _ (token_mem (by omega) hh hw)
  exact (Bool.not_eq_true' _).mp h4

#print axioms small_checked
#print axioms no_small_candidate
#print axioms pair_bound
#print axioms four_cycle_budget
#print axioms four_lower
#print axioms repeat_two_lower
#print axioms four_cutoff
#print axioms repeat_cutoff
#print axioms cap_four_checked
#print axioms cap_repeat_checked
#print axioms four_total
#print axioms repeat_total
end BB6.Agent10FourTokenPeriod
