import Std

namespace H023.NestedPhase

/-- A positive integer on a ternary ray, with its 3-free mantissa bounded. -/
structure Ray (L N : Nat) where
  base : Nat
  exponent : Nat
  base_pos : 0 < base
  base_le : base ≤ L
  base_mod : base % 3 ≠ 0
  value : N = base * 3^exponent

theorem near_multiples_equal (g a b C : Nat)
    (ha : g∣a) (hb : g∣b) (h1 : a≤b+C) (h2 : b≤a+C) (hg : C<g) : a=b := by
  by_cases hn : a=b
  · exact hn
  · rcases Nat.lt_or_gt_of_ne hn with h | h
    · have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hb ha)
      omega
    · have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub ha hb)
      omega

theorem ray_pos {L N : Nat} (r : Ray L N) : 0<N := by
  rw [r.value]
  exact Nat.mul_pos r.base_pos (Nat.pow_pos (by decide))

theorem ray_dvd {L N : Nat} (r : Ray L N) : 3^r.exponent∣N := by
  exact (congrArg (fun n => 3^r.exponent∣n) r.value).mpr
    (Nat.dvd_mul_left _ _)

theorem ray_large_power {L N C : Nat} (r : Ray L N)
    (h : L*C<N) : C<3^r.exponent := by
  have hh : N≤L*3^r.exponent := by
    calc
      N = r.base*3^r.exponent := r.value
      _ ≤ L*3^r.exponent := Nat.mul_le_mul_right _ r.base_le
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h hh)

theorem close_ray_equal {L P Q C : Nat} (p : Ray L P) (q : Ray L Q)
    (hbig : 2*L*C<P) (h1 : P≤Q+C) (h2 : Q≤P+C) : P=Q := by
  have hL : 0<L := by have := p.base_pos; have := p.base_le; omega
  have hc : C≤L*C := Nat.le_mul_of_pos_left _ hL
  have hbig' : L*C+L*C<P := by
    simpa [Nat.mul_assoc, Nat.two_mul, Nat.add_mul] using hbig
  have hp : C<3^p.exponent := ray_large_power p (by omega)
  have hq : C<3^q.exponent := ray_large_power q (by omega)
  by_cases h : p.exponent≤q.exponent
  · exact near_multiples_equal _ _ _ _ (ray_dvd p)
      (Nat.dvd_trans (Nat.pow_dvd_pow 3 h) (ray_dvd q)) h1 h2 hp
  · exact near_multiples_equal _ _ _ _
      (Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega)) (ray_dvd p))
      (ray_dvd q) h1 h2 hq

theorem factor_unique (a b e f : Nat)
    (ha : a%3≠0) (hb : b%3≠0) (h : a*3^e=b*3^f) : a=b ∧ e=f := by
  induction e generalizing f with
  | zero =>
    cases f with
    | zero => simp at h; exact ⟨h,rfl⟩
    | succ f =>
      simp only [Nat.pow_zero,Nat.mul_one,Nat.pow_succ,← Nat.mul_assoc] at h
      have hh := congrArg (fun x : Nat => x%3) h
      simp at hh
      exact False.elim (ha hh)
  | succ e ih =>
    cases f with
    | zero =>
      simp only [Nat.pow_zero,Nat.mul_one,Nat.pow_succ,← Nat.mul_assoc] at h
      have hh := congrArg (fun x : Nat => x%3) h
      simp at hh
      exact False.elim (hb hh.symm)
    | succ f =>
      rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc] at h
      have hh := ih f (Nat.mul_right_cancel (by decide) h)
      exact ⟨hh.1, congrArg Nat.succ hh.2⟩

theorem equal_ray_base {L P Q : Nat} (p : Ray L P) (q : Ray L Q)
    (h : P=Q) : p.base=q.base := by
  exact (factor_unique _ _ _ _ p.base_mod q.base_mod
    (by rw [← p.value,← q.value,h])).1

theorem copy_ray_base {L R Q a : Nat} (r : Ray L R) (q : Ray L Q)
    (h : Q=R*3^a) : q.base=r.base := by
  apply (factor_unique q.base r.base q.exponent (r.exponent+a) q.base_mod r.base_mod ?_).1
  rw [← q.value,Nat.pow_add,← Nat.mul_assoc,← r.value,h]

theorem threshold_weaker {L P C : Nat} (hL : 0<L)
    (hbig : 4*L*L*C<P) : 2*L*C<P := by
  have h : 2*L≤4*L*L := by
    calc
      2*L ≤ 4*L := by omega
      _ ≤ (4*L)*L := Nat.le_mul_of_pos_right _ hL
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right C h) hbig

/-- A strict scale increase on bounded rays, close to the sum of
the previous scale and a replayed scale, is an *exact* sum if the
error is small relative to the previous scale. -/
theorem replay_exact_sum {L P R Q C a : Nat}
    (p : Ray L P) (r : Ray L R) (q : Ray L Q)
    (hbig : 4*L*L*C<P) (hup : P<Q) (hcopy : Q=R*3^a)
    (h1 : P+R≤Q+C) (h2 : Q≤P+R+C) : P+R=Q := by
  have hL : 0<L := by have := p.base_pos; have := p.base_le; omega
  have hc : C≤L*C := Nat.le_mul_of_pos_left _ hL
  have hr : L*C<R := by
    by_cases h : L*C<R
    · exact h
    · have hr' : R+C≤2*(L*C) := by omega
      have hh := Nat.mul_le_mul_left (2*L) hr'
      have hprod : (2*L)*(2*(L*C))=4*L*L*C := by
        calc
          (2*L)*(2*(L*C)) = (2*2)*(L*L*C) := by ac_rfl
          _ = 4*L*L*C := by rw [show (2:Nat)*2=4 by decide]; ac_rfl
      rw [hprod] at hh
      have heq := close_ray_equal p q (C:=R+C) (by omega)
        (by omega) (by omega)
      omega
  have hp : L*C<P := by
    have hh := threshold_weaker hL hbig
    have hh' : L*C≤2*L*C := by rw [Nat.mul_assoc,Nat.two_mul]; omega
    omega
  have hpp := ray_large_power p hp
  have hrp := ray_large_power r hr
  have hRQ : R≤Q := by
    rw [hcopy]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have hdiv : R∣Q := by rw [hcopy]; exact Nat.dvd_mul_right _ _
  have hR : 3^r.exponent∣Q-R := Nat.dvd_sub
    (Nat.dvd_trans (ray_dvd r) hdiv) (ray_dvd r)
  have heq : P=Q-R := by
    by_cases h : p.exponent≤r.exponent
    · exact near_multiples_equal _ _ _ _ (ray_dvd p)
        (Nat.dvd_trans (Nat.pow_dvd_pow 3 h) hR) (by omega) (by omega) hpp
    · exact near_multiples_equal _ _ _ _
        (Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega)) (ray_dvd p))
        hR (by omega) (by omega) hrp
  omega

theorem replay_base_descent {L P R Q a : Nat}
    (p : Ray L P) (r : Ray L R) (q : Ray L Q)
    (hcopy : Q=R*3^a) (hsum : P+R=Q) :
    0<a ∧ p.base=(3^a-1)*q.base ∧ q.base<p.base := by
  have hP := ray_pos p
  have ha : 0<a := by
    by_cases hh : 0<a
    · exact hh
    · have hz : a=0 := by omega
      simp [hz] at hcopy
      omega
  have hpow : 3^a-1≥2 := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 1≤a by omega)
    rw [hn,Nat.pow_add]
    have hh := Nat.pow_pos (a:=3) (n:=n) (by decide)
    omega
  have hmod : (3^a-1)%3=2 := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 1≤a by omega)
    rw [hn,Nat.pow_add]
    have hh := Nat.pow_pos (a:=3) (n:=n) (by decide)
    omega
  have hcoef : ((3^a-1)*r.base)%3≠0 := by
    rw [Nat.mul_mod,hmod]
    have hh := Nat.mod_lt r.base (show 0<3 by decide)
    have hnr := r.base_mod
    omega
  have hfactor : P=(3^a-1)*R := by
    rw [Nat.mul_sub_right_distrib,Nat.one_mul,Nat.mul_comm (3^a) R,← hcopy]
    omega
  have hbase : p.base=(3^a-1)*r.base :=
    (factor_unique _ _ _ _ p.base_mod hcoef (by
      rw [← p.value,Nat.mul_assoc,← r.value,hfactor])).1
  have hqr := copy_ray_base r q hcopy
  have hlt : r.base<(3^a-1)*r.base := by
    have hh := Nat.mul_le_mul_right r.base hpow
    have hpos := r.base_pos
    omega
  exact ⟨ha,by rw [hbase,hqr],by omega⟩

/-- Bounded-error replay dynamics cannot have a late downward jump.
Every late upward jump forces strict descent of the mantissa. -/
theorem ray_step {L P Q C : Nat} (p : Ray L P) (q : Ray L Q)
    (hbig : 4*L*L*C<P) (hdown : P≤Q+C)
    (hstep : Q≤P+C ∨ ∃ R a, Nonempty (Ray L R) ∧ Q=R*3^a ∧
        P+R≤Q+C ∧ Q≤P+R+C) :
    P≤Q ∧ q.base≤p.base ∧ (P<Q → q.base<p.base) := by
  have hL : 0<L := by have := p.base_pos; have := p.base_le; omega
  have hweak := threshold_weaker hL hbig
  have hmono : P≤Q := by
    by_cases hh : P≤Q
    · exact hh
    · have heq := close_ray_equal p q hweak hdown (by omega)
      omega
  by_cases heq : P=Q
  · have hb := equal_ray_base p q heq
    omega
  · have hup : P<Q := by omega
    rcases hstep with hold | ⟨R,a,⟨r⟩,hc,h1,h2⟩
    · have hh := close_ray_equal p q hweak hdown hold
      omega
    · have hh := replay_exact_sum p r q hbig hup hc h1 h2
      have hdec := (replay_base_descent p r q hc hh).2.2
      omega

theorem segment_steps (N b : Nat→Nat) (I : Nat)
    (h : ∀ i, I≤i → N i≤N (i+1) ∧ b (i+1)≤b i ∧
      (N i<N (i+1) → b (i+1)<b i))
    (i n : Nat) (hi : I≤i) :
    N i≤N (i+n) ∧ b (i+n)≤b i ∧ (N i<N (i+n) → b (i+n)<b i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := h (i+n) (by omega)
    rw [show i+(n+1)=i+n+1 by omega]
    constructor
    · omega
    constructor
    · omega
    · intro hlt
      by_cases hlt' : N i<N (i+n)
      · have hb := ih.2.2 hlt'
        omega
      · have hb := hh.2.2 (by omega)
        omega

/-- The arithmetic obstruction: an unbounded sequence on finitely
many ternary rays cannot eventually be generated only by bounded-
error old paths or approximate addition of a replayed earlier scale
followed by multiplication of that scale by a power of three. -/
theorem no_infinite_replay_scales
    (L : Nat) (N : Nat→Nat) (r : ∀ i, Ray L (N i))
    (hg : ∀ B : Nat, ∃ j, ∀ i, j≤i → B≤N i)
    (I : Nat)
    (hstep : ∀ i, I≤i → ∃ C, 4*L*L*C<N i ∧ N i≤N (i+1)+C ∧
      (N (i+1)≤N i+C ∨ ∃ j a, j≤i ∧ N (i+1)=N j*3^a ∧
        N i+N j≤N (i+1)+C ∧ N (i+1)≤N i+N j+C)) : False := by
  let b := fun i => (r i).base
  have h : ∀ i, I≤i → N i≤N (i+1) ∧ b (i+1)≤b i ∧
      (N i<N (i+1) → b (i+1)<b i) := by
    intro i hi
    obtain ⟨C,hbig,hdown,hh⟩ := hstep i hi
    apply ray_step (r i) (r (i+1)) hbig hdown
    rcases hh with hh | ⟨j,a,_,hc,h1,h2⟩
    · exact Or.inl hh
    · exact Or.inr ⟨N j,a,⟨r j⟩,hc,h1,h2⟩
  have hdrop (i : Nat) (hi : I≤i) : ∃ j, i≤j ∧ b j<b i := by
    obtain ⟨j,hj⟩ := hg (N i+1)
    let k := max i j
    have hik : i≤k := Nat.le_max_left _ _
    have hjk : j≤k := Nat.le_max_right _ _
    have hk := hj k hjk
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hik
    have hs := segment_steps N b I h i n hi
    rw [← hn] at hs
    exact ⟨k,hik,hs.2.2 (by omega)⟩
  have aux : ∀ a, ∀ i, I≤i → b i=a → False := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a ih =>
      intro i hi he
      obtain ⟨j,hij,hbj⟩ := hdrop i hi
      exact ih (b j) (by omega) j (by omega) rfl
  exact aux (b I) I (by omega) rfl

#print axioms factor_unique
#print axioms replay_exact_sum
#print axioms replay_base_descent
#print axioms no_infinite_replay_scales


/-- Normalize an arbitrary positive old contact base, without a
finite numerical search or factoring assumptions. -/
theorem normalize_ray (n : Nat) (hn : 0<n) : Nonempty (Ray n n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n%3=0
    · let m := n/3
      have hm : 0<m ∧ m<n ∧ n=m*3 := by dsimp [m]; omega
      obtain ⟨r⟩ := ih m hm.2.1 hm.1
      refine ⟨⟨r.base,r.exponent+1,r.base_pos,by have := r.base_le; omega,r.base_mod,?_⟩⟩
      calc
        n = m*3 := hm.2.2
        _ = (r.base*3^r.exponent)*3 := congrArg (fun x => x*3) r.value
        _ = r.base*3^(r.exponent+1) := by rw [Nat.pow_succ,Nat.mul_assoc]
    · exact ⟨⟨n,0,hn,by omega,h,by simp⟩⟩

theorem extend_ray {L N Q a : Nat} (r : Ray L N) (h : Q=N*3^a) :
    Nonempty (Ray L Q) := by
  refine ⟨⟨r.base,r.exponent+a,r.base_pos,r.base_le,r.base_mod,?_⟩⟩
  calc
    Q = N*3^a := h
    _ = (r.base*3^r.exponent)*3^a := congrArg (fun x => x*3^a) r.value
    _ = r.base*3^(r.exponent+a) := by rw [Nat.pow_add,Nat.mul_assoc]

/-- Every new output either derives from the old finite atlas or copies
an earlier output ray. New record births cannot create new mantissas. -/
theorem ray_roster (L : Nat) (N : Nat→Nat)
    (h : ∀ i, (∃ b e, 0<b ∧ b≤L ∧ N i=b*3^e) ∨
      ∃ j e, j<i ∧ N i=N j*3^e) :
    ∀ i, Nonempty (Ray L (N i)) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases h i with ⟨b,e,hpos,hcap,hv⟩ | ⟨j,e,hj,hv⟩
    · obtain ⟨r⟩ := normalize_ray b hpos
      let r' : Ray L b := ⟨r.base,r.exponent,r.base_pos,
        Nat.le_trans r.base_le hcap,r.base_mod,r.value⟩
      exact extend_ray r' hv
    · obtain ⟨r⟩ := ih j hj
      exact extend_ray r hv

/-- Gate mass is a physical left/right frontier identity. -/
theorem gate_frontier_mass (M F W k d : Nat)
    (hm : 2*M=2*k+d+9) (hw : W+F=2*k+d+5) :
    2*M=F+W+4 := by omega

/-- An Ezero record born during a nested counter return has exactly
the output gate's scale as its fixed receiving-counter base. -/
theorem fresh_Ezero_scale (N q r k d : Nat)
    (hk : k=q+4) (hd : d+3=2*r)
    (hn : 2*N=2*k+3*d+9) : N=q+3*r+4 := by omega

theorem CE_frontier_growth (M M' F F' W W' Wc e : Nat)
    (hm : 2*M=F+W+4) (hm' : 2*M'=F'+W'+4)
    (hf : F'=F+8) (hinc : 2*M'=2*M+Wc+1+2*e) :
    W'+7=W+Wc+2*e := by omega

theorem T_frontier_growth (M M' F F' W W' Wc : Nat)
    (hm : 2*M=F+W+4) (hm' : 2*M'=F'+W'+4)
    (hf : F'=F+4) (hinc : 2*M'+3=2*M+Wc) :
    W'+7=W+Wc := by omega

/-- Replaying the same receiving-counter parameters at a larger
initial j cannot decrease its first full-reset stopping level.
The threshold list includes the cumulative full-reset consumption. -/
theorem first_stop_mono (bound : Nat→Nat) (j1 j2 e1 e2 : Nat)
    (hj : j1≤j2) (h1 : ∀ i<e1, bound i<j1)
    (h2 : j2≤bound e2) : e1≤e2 := by
  by_cases h : e1≤e2
  · exact h
  · have hh := h1 e2 (by omega)
    omega

/-- Direct fresh Ezero copy: the historical gate's mass is added,
less its birth-frontier correction, plus the reset count. -/
theorem fresh_Ezero_replay_mass (M Mj M' Fj Wj e : Nat)
    (hj : 2*Mj=Fj+Wj+4) (hm : 2*M'=2*M+Wj+1+2*e) :
    2*M'+Fj+3=2*M+2*Mj+2*e := by omega

/-- Fresh T copies a historical T*CE suffix. G is its fixed total
contact gain excluding the final counter reset count. A larger
incoming tail has the same G and at least the old reset count. -/
theorem fresh_T_replay_mass (M Mj Mh M' Fj Wj G eold enew : Nat)
    (hj : 2*Mj=Fj+Wj+4) (_hw : 3≤Wj)
    (hh : Mh=Mj+G+eold)
    (hm : 2*M'+3=2*M+Wj+2*G+2*enew)
    (he : eold≤enew) :
    2*M'+Fj+7=2*M+2*Mh+2*(enew-eold) := by omega

/-- Low-gain T contacts incur bounded debt. A sufficiently large
C/E gain pays it off, so the mass grows at any prescribed mean rate. -/
theorem debt_growth (M D : Nat→Nat) (K R I n : Nat)
    (hd : ∀ i, D i≤R)
    (hs : ∀ i, I≤i → M i+K*D i+K≤M (i+1)+K*D (i+1)) :
    M I+K*n≤M (I+n)+K*R := by
  have hh : ∀ m, M I+K*D I+K*m≤M (I+m)+K*D (I+m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := hs (I+m) (by omega)
      rw [show I+(m+1)=I+m+1 by omega,Nat.mul_add,Nat.mul_one]
      omega
  have h := hh n
  have hb := Nat.mul_le_mul_left K (hd (I+n))
  omega

/-- With bounded frontier advance and a debt certificate at every
rate K, the physical frontier is eventually smaller than any fixed
fraction of mass. No real-number limit theory is needed. -/
theorem frontier_sublinear (M F : Nat→Nat)
    (hf : ∀ i, F (i+1)≤F i+8)
    (hdebt : ∀ K, ∃ (I R : Nat) (D : Nat→Nat), (∀ i, D i≤R) ∧
      (∀ i, I≤i → M i+K*D i+K≤M (i+1)+K*D (i+1))) :
    ∀ B, ∃ J, ∀ i, J≤i → B*F i<M i := by
  intro B
  let K := 8*B+1
  obtain ⟨I,R,D,hd,hs⟩ := hdebt K
  refine ⟨I+B*F I+K*R+1,?_⟩
  intro i hi
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show I≤i by omega)
  have hF : ∀ m, F (I+m)≤F I+8*m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := hf (I+m)
      rw [show I+(m+1)=I+m+1 by omega]
      omega
  have hM := debt_growth M D K R I n hd hs
  have hBF := Nat.mul_le_mul_left B (hF n)
  rw [Nat.mul_add] at hBF
  have hK : K*n=B*(8*n)+n := by
    dsimp [K]
    rw [Nat.add_mul,Nat.one_mul]
    congr 1
    ac_rfl
  rw [hK] at hM
  rw [hn] at hi ⊢
  omega

#print axioms ray_roster
#print axioms gate_frontier_mass
#print axioms fresh_Ezero_scale
#print axioms CE_frontier_growth
#print axioms T_frontier_growth
#print axioms first_stop_mono
#print axioms fresh_Ezero_replay_mass
#print axioms fresh_T_replay_mass
#print axioms frontier_sublinear

end H023.NestedPhase
