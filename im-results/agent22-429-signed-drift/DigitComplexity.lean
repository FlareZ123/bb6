import DigitFinitePeriod

namespace Signed429Digit

theorem shift_finite {u r : Nat → Nat} {d : Nat → Digit} {N : Nat}
    (h : FinitePath u r d N) (a n : Nat) (ha : a+n≤N) :
    FinitePath (fun i => u (a+i)) (fun i => r (a+i)) (fun i => d (a+i)) n := by
  constructor
  · intro i hi
    simpa [Nat.add_assoc] using h.step (a+i) (by omega)
  · intro i hi
    exact h.interior (a+i) (by omega)

/-- A common typed factor with initial rank gap L has a length bound
of order sqrt(L) plus a logarithmic rank term. -/
theorem shared_factor_bound {u r v s : Nat → Nat} {d : Nat → Digit} {N P t hdepth : Nat}
    (h : FinitePath u r d N) (h' : FinitePath v s d N) (hr : r 0<s 0)
    (hP : ∀ i, i≤N → r i≤P ∧ s i≤P) (hpow : 2*P<4^t) :
    let L := s 0-r 0
    let B := 2^hdepth*(L/(3*4^hdepth)+1)
    N<max (t+hdepth+B) (2*t+5*B) := by
  let L := s 0-r 0
  let B := 2^hdepth*(L/(3*4^hdepth)+1)
  change N<max (t+hdepth+B) (2*t+5*B)
  by_cases hs : N<t+hdepth+B
  · exact Nat.lt_of_lt_of_le hs (Nat.le_max_left _ _)
  have hcone := shared_factor_cone h h' hr (hP 0 (by omega)) (by omega : P<4^t)
  let z := fun i => ((v i:Int)-(u i:Int)).toNat
  let b := fun i => mark (d i)
  change (∀ i, t≤i → i≤N → 3*z i≤L) ∧ (∀ i, t≤i → i<N → 4*z (i+1)=z i+L*b i) at hcone
  obtain ⟨a,c,ha,hac,hc,he⟩ := deep_history_repeat z b L t hdepth N (fun i => mark_le_one _) hcone.1 hcone.2 (by omega : t+hdepth+B≤N)
  change N-B≤a at ha
  have hat : t≤a := by omega
  have hL : 0<L := by dsimp [L]; omega
  have hshift := collision_back (z:=fun i => z (t+i)) (b:=fun i => b (t+i)) hL
    (by omega : a-t<c-t) (fun i => mark_le_one _)
    (fun i hi => hcone.1 (t+i) (by omega) (by omega))
    (fun i hi => by simpa [Nat.add_assoc] using hcone.2 (t+i) (by omega) (by omega))
    (by simp only [show t+(a-t)=a by omega,show t+(c-t)=c by omega]; exact he)
  have hper (i : Nat) (hi : i+(c-a)<c-t) : mark (d (t+(i+(c-a))))=mark (d (t+i)) := by
    have hh := hshift i (by omega)
    rw [show c-t-(a-t)=c-a by omega] at hh
    exact hh.symm
  have hp := shift_finite h t (c-t) (by omega)
  have hb := finite_binary_period_bound hp (fun i hi => (hP (t+i) (by omega)).1) hpow (by omega : 0<c-a) hper
  have hh : N<2*t+5*B := by omega
  exact Nat.lt_of_lt_of_le hh (Nat.le_max_right _ _)

theorem infinite_prefix {u r : Nat → Nat} {d : Nat → Digit}
    (h : InfinitePath u r d) (N : Nat) : FinitePath u r d N := ⟨fun i _ => h.step i,fun i _ => h.interior i⟩

/-- Starting positions of identical parity carry the same typed digits
whenever the binary mark factors agree. -/
theorem same_mark_same_type {u r : Nat → Nat} {d : Nat → Digit}
    (h : InfinitePath u r d) {a c n : Nat} (hpar : a%2=c%2)
    (hm : ∀ i, i<n → mark (d (a+i))=mark (d (c+i))) :
    ∀ i, i<n → d (a+i)=d (c+i) := by
  intro i hi
  apply digit_eq_of_mark_parity (r:=r (a+i)) (s:=r (c+i)) (hm i hi)
  · have hf := infinite_prefix h (a+c+i)
    rw [rank_parity hf (a+i) (by omega),rank_parity hf (c+i) (by omega)]
    omega
  · exact (h.step (a+i)).typeParity
  · exact (h.step (c+i)).typeParity

/-- A concrete local factor-separation theorem, in terms of arbitrary
length and start budget rather than logarithms or asymptotics. -/
theorem early_factor_separation {u r : Nat → Nat} {d : Nat → Digit}
    (h : InfinitePath u r d) {n M t depth : Nat}
    (hpow : 2*(r 0+7*(2*M+n))<4^t)
    (hgap : 14*M<3*4^depth)
    (hlen : max (t+depth+2^depth) (2*t+5*2^depth)≤n) :
    ∀ a c, a<c → c<M → ¬ (∀ i, i<n → mark (d (2*a+i))=mark (d (2*c+i))) := by
  intro a c hac hc hm
  have ht := same_mark_same_type h (a:=2*a) (c:=2*c) (by omega) hm
  let P := r 0+7*(2*M+n)
  have hf := infinite_prefix h (2*M+n)
  have hp := shift_finite hf (2*a) n (by omega)
  have hp' := shift_finite hf (2*c) n (by omega)
  have hpp' : FinitePath (fun i => u (2*c+i)) (fun i => r (2*c+i)) (fun i => d (2*a+i)) n := by
    constructor
    · intro i hi
      have hh := hp'.step i hi
      rw [←ht i hi] at hh
      exact hh
    · exact hp'.interior
  have hrc := rank_growth hf (2*a) (2*c-2*a) (by omega)
  rw [show 2*a+(2*c-2*a)=2*c by omega] at hrc
  have hrlt : r (2*a)<r (2*c) := by omega
  have hL : r (2*c)-r (2*a)<3*4^depth := by omega
  have hP (i : Nat) (hi : i≤n) : r (2*a+i)≤P ∧ r (2*c+i)≤P := by
    have ha := rank_growth hf 0 (2*a+i) (by omega)
    have hc' := rank_growth hf 0 (2*c+i) (by omega)
    simp only [Nat.zero_add] at ha hc'
    dsimp [P]; omega
  have hh := shared_factor_bound (hdepth:=depth) hp hpp' (by simpa using hrlt) hP hpow
  simp only [Nat.add_zero] at hh
  rw [Nat.div_eq_of_lt hL,Nat.zero_add,Nat.mul_one] at hh
  omega

/-- For each sufficiently large power-of-two length, at least 4^(k-5)
mutually distinct binary factors occur among the first 2*4^(k-5) digits. -/
theorem quadratic_dyadic_factor_complexity {u r : Nat → Nat} {d : Nat → Digit}
    (h : InfinitePath u r d) (k : Nat) (hk : 6≤k) (hr : 8*r 0≤4^k) :
    ∀ a c, a<c → c<4^(k-5) → ¬ (∀ i, i<2^k → mark (d (2*a+i))=mark (d (2*c+i))) := by
  have hpow1 : 4^k=1024*4^(k-5) := by
    calc
      4^k = 4^(k-5+5) := by congr 1; omega
      _ = 1024*4^(k-5) := by rw [Nat.pow_add,Nat.mul_comm]
  have hpow2 : 4^(k-3)=16*4^(k-5) := by
    calc
      4^(k-3) = 4^(k-5+2) := by congr 1; omega
      _ = 16*4^(k-5) := by rw [Nat.pow_add,Nat.mul_comm]
  have hpow3 : 2^k=8*2^(k-3) := by
    calc
      2^k = 2^(k-3+3) := by congr 1; omega
      _ = 8*2^(k-3) := by rw [Nat.pow_add,Nat.mul_comm]
  have hpow4 : 4^k=2^k*2^k := by
    rw [show (4:Nat)=2*2 by decide,Nat.mul_pow]
  have hmin : 64≤2^k := by
    have hh := Nat.pow_le_pow_right (n:=2) (by decide : 0<2) (show 6≤k by omega)
    simpa using hh
  have hsquare : 64*2^k≤4^k := by
    rw [hpow4]
    exact Nat.mul_le_mul_right _ hmin
  have hlinear (j : Nat) (hj : 6≤j) : 2*j≤3*2^(j-3) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases he : j=5
      · subst j; decide
      · have hprev : 6≤j := by omega
        have hh := ih hprev
        have hpow : 2^(j+1-3)=2^(j-3)*2 := by rw [show j+1-3=j-3+1 by omega,Nat.pow_succ]
        rw [hpow]
        omega
  have hpow5 : 2*(r 0+7*(2*4^(k-5)+2^k))<4^k := by omega
  have hgap : 14*4^(k-5)<3*4^(k-3) := by
    have hh : 0<4^(k-5) := Nat.pow_pos (by decide)
    omega
  have hlen : max (k+(k-3)+2^(k-3)) (2*k+5*2^(k-3))≤2^k := by
    have hh := hlinear k hk
    apply Nat.max_le.mpr
    constructor <;> omega
  exact early_factor_separation h hpow5 hgap hlen

#print axioms shared_factor_bound
#print axioms early_factor_separation
#print axioms quadratic_dyadic_factor_complexity
end Signed429Digit
