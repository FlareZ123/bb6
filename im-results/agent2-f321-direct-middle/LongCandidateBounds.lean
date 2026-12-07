import SignedLongArithmetic

namespace BB6.Agent2F321LongTail
open BB6.Agent2F321WordAffine

private theorem two_mono {n m : Nat} (h : n≤m) :
    (2:Int)^n≤2^m := by
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) h

private theorem two_strict {n m : Nat} (h : n<m) :
    (2:Int)^n<2^m := by
  have hh := two_mono (show n+1≤m by omega)
  rw [Int.pow_succ] at hh
  have hp : 0<(2:Int)^n := Int.pow_pos (by decide)
  omega

private theorem two_dvd {n m : Nat} (h : n≤m) :
    (2:Int)^n∣2^m := by
  refine ⟨2^(m-n),?_⟩
  rw [←Int.pow_add]
  congr 1
  omega

private theorem odd_pow {a : Int} (ha : a%2=1) (t : Nat) :
    a^t%2=1 := by
  induction t with
  | zero => simp
  | succ t ih => rw [Int.pow_succ,Int.mul_emod,ih,ha]; decide

theorem leading_not16 {a C : Int} (ha : a%2=1) (hC : C=4∨C=5∨C=8)
    (t : Nat) : ¬(16:Int)∣(16+7*C*a)*a^t := by
  have ht := odd_pow ha t
  intro hd
  rcases hC with h|h|h
  · subst C
    have h8 : (8:Int)∣(16+7*4*a)*a^t :=
      Int.dvd_trans (by decide) hd
    have hh := Int.emod_eq_zero_of_dvd h8
    have he : (16+7*4*a)*a^t=4*((4+7*a)*a^t) := by grind
    rw [he] at hh
    have ho : ((4+7*a)*a^t)%2=1 := by
      rw [Int.mul_emod,ht]
      omega
    omega
  · subst C
    have h2 : (2:Int)∣(16+7*5*a)*a^t :=
      Int.dvd_trans (by decide) hd
    have hh := Int.emod_eq_zero_of_dvd h2
    rw [Int.mul_emod,ht] at hh
    omega
  · subst C
    have hh := Int.emod_eq_zero_of_dvd hd
    have he : (16+7*8*a)*a^t=8*((2+7*a)*a^t) := by grind
    rw [he] at hh
    have ho : ((2+7*a)*a^t)%2=1 := by
      rw [Int.mul_emod,ht]
      omega
    omega

theorem high_shift {K v : Int} {n s : Nat}
    (hK : 0<K) (hnd : ¬(16:Int)∣K) (hs : s<n)
    (he : K*2^s=2^n*v) :
    let d := n-s
    0<v ∧ 1≤d ∧ d≤3 ∧ K=2^d*v := by
  let d := n-s
  have hp : (2:Int)^n=2^s*2^d := by
    rw [←Int.pow_add]
    congr 1
    omega
  have hK' : K=2^d*v := by
    rw [hp,Int.mul_assoc,Int.mul_comm K] at he
    exact Int.eq_of_mul_eq_mul_left (by have := Int.pow_pos (n:=2) (m:=s) (by decide); omega) he
  have hv : 0<v := by
    by_cases hn : v≤0
    · have h := Int.mul_le_mul_of_nonneg_left hn (Int.pow_nonneg (n:=2) (m:=d) (by decide))
      simp at h
      omega
    · omega
  have hd : d≤3 := by
    by_cases h : d≤3
    · exact h
    · exfalso
      have hh := two_dvd (show 4≤d by omega)
      rw [show (2:Int)^4=16 by decide] at hh
      apply hnd
      rw [hK']
      exact Int.dvd_trans hh (Int.dvd_mul_right _ _)
  exact ⟨hv,by omega,hd,hK'⟩

private theorem a_pow_ge_two {a : Int} (ha : 2≤a) (t : Nat) : (2:Int)^t≤a^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Int.pow_succ,Int.pow_succ]
    have h := Int.mul_le_mul_of_nonneg_right ih (by omega : 0≤a)
    have h' := Int.mul_le_mul_of_nonneg_left ha (Int.pow_nonneg (n:=2) (m:=t) (by decide))
    omega

/-- Long consecutive Far runs with arbitrary High-leading, High-ending
tails have a double-logarithmic tail-width bound. The split candidates
are indexed by t,s (or t,delta), not by the full Far-run length. -/
theorem long_candidate_bounds {k r b j : Nat} {C a f : Int}
    (hr : 0<r) (hb : 2≤b) (hbM : b≤24*k+21)
    (hrM : r≤24*k+23) (hC : C=4∨C=5∨C=8)
    (ha : 0<a ∧ a<2^b) (ha2 : a%2=1) (hwidth : 2^b≤2*a)
    (hf : -(3*(b:Int))*a≤f ∧ f≤a)
    (hj : k+1≤2^j)
    (hbig : longCut b ((24*k+21)/(b+2*r)) j+
      longExp b ((24*k+21)/(b+2*r))+2≤b+2*r)
    (hmod : (2^(b+2*r)-a)∣
      (16+7*C*a)*2^(24*k+21)+42*(r:Int)*a-(42*(k:Int)+44+7*f)) :
    let n := b+2*r
    let m := 24*k+21
    let t := m/n
    let s := m%n
    let K := (16+7*C*a)*a^t
    let L : Int := 42*(k:Int)+44
    let T := L+7*f
    35*(r:Int)*a<L ∧ a≤(t:Int) ∧ t<j+10 ∧
    (2:Nat)^b≤2*(j+10) ∧ a∣T ∧
    ((1≤t ∧ s<j+7 ∧ K*2^s+42*(r:Int)*a=T) ∨
      ∃ d v, 1≤d ∧ d≤3 ∧ d=n-s ∧ 0<v ∧
      K=2^d*v ∧ a*(42*(r:Int)+v)=T) := by
  let n := b+2*r
  let m := 24*k+21
  let t := m/n
  let s := m%n
  let K := (16+7*C*a)*a^t
  let L : Int := 42*(k:Int)+44
  let T := L+7*f
  have hn : 0<n := by omega
  have hs : s<n := Nat.mod_lt m hn
  have hmt : n*t+s=m := Nat.div_add_mod m n
  have hC8 : 0≤C ∧ C≤8 := by omega
  have haL : 2≤a := by
    have h := two_mono hb
    change 4≤2^b at h
    omega
  have hK0 : 0<K := by
    have h1 := Int.mul_nonneg hC8.1 (by omega : 0≤a)
    have h2 : 0<16+7*C*a := by
      rw [Int.mul_assoc]
      omega
    exact Int.mul_pos h2 (Int.pow_pos ha.1)
  have hsplit := long_split hr (by omega : 1≤b) hbM hrM hC8 ha hf hj hbig hmod
  change K*2^s+42*(r:Int)*a=T ∨
    ∃ v, 0≤v ∧ v≤K ∧ K*2^s=2^n*v ∧ a*(42*(r:Int)+v)=T at hsplit
  have hnd := leading_not16 ha2 hC t
  change ¬(16:Int)∣K at hnd
  have hsplit' :
      (K*2^s+42*(r:Int)*a=T) ∨
      ∃ d v, 1≤d ∧ d≤3 ∧ d=n-s ∧ 0<v ∧
        K=2^d*v ∧ a*(42*(r:Int)+v)=T := by
    rcases hsplit with h|⟨v,_,_,he,hv⟩
    · exact Or.inl h
    · obtain ⟨hv0,hd1,hd3,hK⟩ := high_shift hK0 hnd hs he
      exact Or.inr ⟨n-s,v,hd1,hd3,rfl,hv0,hK,hv⟩
  have hT : 42*(r:Int)*a<T := by
    rcases hsplit' with h|⟨d,v,_,_,_,hv,hK,he⟩
    · have hh := Int.mul_pos hK0 (Int.pow_pos (n:=2) (m:=s) (by decide))
      omega
    · have hh := Int.mul_pos ha.1 hv
      grind
  have h35 : 35*(r:Int)*a<L := by
    have h := Int.mul_le_mul_of_nonneg_right (show 1≤(r:Int) by omega) (by omega : 0≤a)
    grind
  have h7 : 7*a<L := by
    have hh := Int.mul_le_mul_of_nonneg_right (show 1≤(r:Int) by omega) (by omega : 0≤a)
    grind
  have hT2 : T<2*L := by dsimp [T]; omega
  have hL0 : 0<L := by dsimp [L]; omega
  have hJ0 : 0≤42*(r:Int)*a := Int.mul_nonneg (by omega) (by omega)
  have hn4 : n≤4*r := by
    have hE : b≤longExp b t := by
      unfold longExp
      have hh := Nat.mul_le_mul_left b (Nat.succ_le_succ (Nat.zero_le t))
      simp at hh
      omega
    have hd : b≤longCut b t j := by unfold longCut; omega
    change longCut b t j+longExp b t+2≤n at hbig
    omega
  have hm4 : (m:Int)<4*(r:Int)*((t:Int)+1) := by
    have h1 := Nat.mul_le_mul_right (t+1) hn4
    have h2 : m<n*(t+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    exact_mod_cast (show m<4*r*(t+1) by omega)
  have hat : a≤(t:Int) := by
    by_cases h : a≤(t:Int)
    · exact h
    · exfalso
      have hh := Int.mul_le_mul_of_nonneg_left (show (t:Int)+1≤a by omega) (show 0≤(r:Int) by omega)
      have hh' : L<3*(m:Int) := by dsimp [L,m]; omega
      grind
  have ht0 : 1≤t := by omega
  have hKa : a^t≤K := by
    have hh := Int.mul_nonneg hC8.1 (by omega : 0≤a)
    have h1 : 1≤16+7*C*a := by rw [Int.mul_assoc]; omega
    have h := Int.mul_le_mul_of_nonneg_right h1 (Int.pow_nonneg (m:=t) (by omega : 0≤a))
    simpa [K] using h
  have hK16 : K<16*L := by
    rcases hsplit' with h|⟨d,v,hd1,hd3,_,hv,hK,he⟩
    · have hpow : 1≤(2:Int)^s := by
        have h := Int.pow_pos (n:=2) (m:=s) (by decide)
        omega
      have hh := Int.mul_le_mul_of_nonneg_left hpow (by omega : 0≤K)
      simp at hh
      omega
    · have hp := two_mono hd3
      change (2:Int)^d≤8 at hp
      have hh := Int.mul_le_mul_of_nonneg_right hp (by omega : 0≤v)
      have hh' : v≤T := by
        have h1 := Int.mul_le_mul_of_nonneg_right (show 1≤a by omega) (show 0≤v by omega)
        have h2 := Int.mul_nonneg (by omega : 0≤a) (show 0≤42*(r:Int) by omega)
        grind
      omega
  have h2t := a_pow_ge_two haL t
  have hj' : (k:Int)+1≤2^j := by exact_mod_cast hj
  have htp : (2:Int)^t<2^(j+10) := by
    rw [Int.pow_add,show (2:Int)^10=1024 by decide]
    dsimp [L] at hK16
    omega
  have htj : t<j+10 := by
    by_cases h : t<j+10
    · exact h
    · have hh := two_mono (show j+10≤t by omega)
      omega
  have hdouble : (2:Nat)^b≤2*(j+10) := by
    have he : (2:Int)^b≤2*((j+10:Nat):Int) := by omega
    exact_mod_cast he
  have hdiv : a∣T := by
    rcases hsplit' with h|⟨d,v,_,_,_,_,_,he⟩
    · have hpow : a∣a^t := by
        refine ⟨a^(t-1),?_⟩
        rw [Int.mul_comm a,←Int.pow_succ,show (t-1).succ=t by omega]
      have hK' : a∣K := by
        unfold K
        exact Int.dvd_trans hpow (Int.dvd_mul_left _ _)
      rw [←h]
      exact Int.dvd_add (Int.dvd_trans hK' (Int.dvd_mul_right _ _)) (Int.dvd_mul_left _ _)
    · exact ⟨_,he.symm⟩
  refine ⟨h35,hat,htj,hdouble,hdiv,?_⟩
  rcases hsplit' with h|h
  · have hh := Int.mul_le_mul_of_nonneg_right (show 1≤K by omega) (Int.pow_nonneg (n:=2) (m:=s) (by decide))
    simp at hh
    have hsp : (2:Int)^s<2^(j+7) := by
      rw [Int.pow_add,show (2:Int)^7=128 by decide]
      dsimp [L] at hT2
      omega
    have hsj : s<j+7 := by
      by_cases h : s<j+7
      · exact h
      · have hh := two_mono (show j+7≤s by omega)
        omega
    exact Or.inl ⟨ht0,hsj,h⟩
  · exact Or.inr h

#print axioms leading_not16
#print axioms high_shift
#print axioms long_candidate_bounds
end BB6.Agent2F321LongTail
