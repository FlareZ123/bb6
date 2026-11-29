import DigitDifferencePacking
import PeriodExtraction

namespace Signed429Digit
open BB429PeriodExtraction

theorem rank_parity {u r : Nat → Nat} {d : Nat → Digit} {N : Nat}
    (h : FinitePath u r d N) (i : Nat) (hi : i≤N) : r i%2=(r 0+i)%2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hr := (h.step i (by omega)).rank
    have hc := (rank_bounds (d i)).2.2
    have hh := ih (by omega)
    omega

theorem rank_growth {u r : Nat → Nat} {d : Nat → Digit} {N : Nat}
    (h : FinitePath u r d N) (a n : Nat) (hn : a+n≤N) :
    r a+3*n≤r (a+n) ∧ r (a+n)≤r a+7*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := ih (by omega)
    have hs := (h.step (a+n) (by omega)).rank
    have hb := rank_bounds (d (a+n))
    change r a+3*(n+1)≤r (a+n+1) ∧ r (a+n+1)≤r a+7*(n+1)
    omega

theorem typed_repeat {u r : Nat → Nat} {d : Nat → Digit} {N q : Nat}
    (h : FinitePath u r d N) (hq : q%2=0)
    (hb : ∀ i, i+q<N → mark (d (i+q))=mark (d i)) :
    ∀ i, i+q<N → d (i+q)=d i := by
  intro i hi
  apply digit_eq_of_mark_parity (r:=r (i+q)) (s:=r i) (hb i hi)
  · rw [rank_parity h (i+q) (by omega),rank_parity h i (by omega)]
    omega
  · exact (h.step (i+q) hi).typeParity
  · exact (h.step i (by omega)).typeParity

theorem finite_period_extension {b : Nat → Nat} {p N : Nat} (hp : 0<p)
    (hper : ∀ i, i+p<N → b (i+p)=b i) : ∀ i, i<N → b i=b (i%p) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hs : i<p
    · rw [Nat.mod_eq_of_lt hs]
    · have hsub : i-p+p=i := by omega
      have hh := hper (i-p) (by omega)
      rw [hsub] at hh
      rw [hh,ih (i-p) (by omega) (by omega),←Nat.mod_eq_sub_mod (by omega : p≤i)]

theorem no_zero_run {u r : Nat → Nat} {d : Nat → Digit} {N P t : Nat}
    (h : FinitePath u r d N) (hp : r 0≤P) (hpow : P<4^t)
    (hz : ∀ i, i<N → mark (d i)=0) : N<t := by
  have he (i : Nat) (hi : i≤N) : 4^i*u i=u 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hh := (h.step i (by omega)).height
      have hm := hz i (by omega)
      have hd : d i=.f := by cases hdi : d i <;> simp_all [mark]
      rw [hd] at hh
      simp [mark,offset] at hh
      rw [Nat.pow_succ,Nat.mul_assoc,hh,ih (by omega)]
  have hu := (h.interior N (by omega)).1
  have h0 := (h.interior 0 (by omega)).2.1
  have hle : 4^N≤4^N*u N := by simpa using Nat.mul_le_mul_left (4^N) hu
  rw [he N (by omega)] at hle
  by_cases hn : N<t
  · exact hn
  · have hpow' : 4^t≤4^N := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem no_one_run {u r : Nat → Nat} {d : Nat → Digit} {N P t : Nat}
    (h : FinitePath u r d N) (hp : r 0≤P) (hpow : P<4^t)
    (ho : ∀ i, i<N → mark (d i)=1) : N≤t := by
  let z := fun i => r i-3*u i
  have h4 (i : Nat) (hi : i<N) : 4≤z i := by
    have hs := h.step i hi
    obtain ⟨hu,hr,hne⟩ := h.interior i (by omega)

    have hheight := hs.height
    have hm := ho i hi
    dsimp [z]
    cases hd : d i <;> simp [hd,mark,offset] at hm hheight <;> omega
  have hstep (i : Nat) (hi : i<N) (hi' : i+1<N) : 4*(z (i+1)-3)≤z i-3 := by
    have h1 := h4 i hi
    have h2 := h4 (i+1) hi'
    have hs := h.step i hi
    have hheight := hs.height
    have hrank := hs.rank
    have hm := ho i hi
    dsimp [z] at *
    cases hd : d i <;> simp [hd,mark,offset,cost] at hm hheight hrank <;> omega
  by_cases hn : N≤t
  · exact hn
  · have he (i : Nat) (hi : i<N) : 4^i*(z i-3)≤z 0-3 := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hh := hstep i (by omega) (by omega)
        rw [Nat.pow_succ,Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_left _ hh) (ih (by omega))
    have hpos : 1≤z t-3 := by have := h4 t (by omega); omega
    have hle : 4^t≤4^t*(z t-3) := by simpa using Nat.mul_le_mul_left (4^t) hpos
    have hlt := he t (by omega)
    have h0 : z 0-3≤P := by dsimp [z]; omega
    omega

#print axioms no_zero_run
#print axioms no_one_run
end Signed429Digit
