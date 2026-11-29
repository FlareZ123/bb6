import DigitPeriodBound
import PeriodicGridPacking

namespace Signed429Digit
open BB429PeriodExtraction

theorem mark_le_one (d : Digit) : mark d≤1 := by cases d <;> decide

/-- Reverse uniqueness propagates a slope collision throughout the past. -/
theorem collision_back {z b : Nat → Nat} {K a c : Nat} (hK : 0<K) (hac : a<c)
    (hb : ∀ i, b i≤1) (hc : ∀ i, i≤c → 3*z i≤K)
    (hs : ∀ i, i<c → 4*z (i+1)=z i+K*b i) (he : z a=z c) :
    ∀ i, i<a → b i=b (i+(c-a)) := by
  have hback (n : Nat) (hn : n≤a) : z (a-n)=z (c-n) := by
    induction n with
    | zero => simpa using he
    | succ n ih =>
      have h1 : a-(n+1)+1=a-n := by omega
      have h2 : c-(n+1)+1=c-n := by omega
      have ha := hs (a-(n+1)) (by omega)
      have hc' := hs (c-(n+1)) (by omega)
      rw [h1,ih (by omega)] at ha
      rw [h2] at hc'
      exact (slope_reverse_unique hK (hc _ (by omega)) (hc _ (by omega)) (hb _) (hb _) ha hc').1
  intro i hi
  have h1 : a-(a-(i+1))=i+1 := by omega
  have h2 : c-(a-(i+1))=i+(c-a)+1 := by omega
  have h := hback (a-(i+1)) (by omega)
  rw [h1,h2] at h
  have ha := hs i (by omega)
  have hc' := hs (i+(c-a)) (by omega)
  rw [h] at ha
  exact (slope_reverse_unique hK (hc _ (by omega)) (hc _ (by omega)) (hb _) (hb _) ha hc').2

private theorem extend_closed {v b : Nat → Nat} {K k : Nat} (hk : 0<k)
    (hstep : ∀ i, i<k → 4*v (i+1)=v i+K*b i) (hclose : v k=v 0)
    (hbper : Period b k) :
    ∀ i, 4*v ((i+1)%k)=v (i%k)+K*b i := by
  intro i
  have hi := Nat.mod_lt i hk
  have h := hstep (i%k) hi
  rw [value_mod hbper i]
  rw [←Nat.mod_add_mod]
  by_cases he : i%k+1=k
  · rw [he,hclose] at h
    rw [he,Nat.mod_self]
    exact h
  · rw [Nat.mod_eq_of_lt (by omega : i%k+1<k)]
    exact h

/-- A primitive periodic binary slope path with both marks cannot fit
its closed integer grid within a budget K≤6k. -/
theorem primitive_binary_cycle_no_go (v b : Nat → Nat) (K k : Nat)
    (hK : 0<K) (hbudget : K≤6*k) (hper : Period b k)
    (hmin : ∀ j, 0<j → j<k → ¬ Period b j)
    (hb : ∀ i, b i≤1) (hzero : ∃ i, b i=0) (hone : ∃ i, b i=1)
    (hstep : ∀ i, i<k → 4*v (i+1)=v i+K*b i) (hclose : v k=v 0) : False := by
  let w := fun i => v (i%k)
  have hwper : Period w k := ⟨hper.1,fun i => by simp [w,Nat.add_mod_right]⟩
  have hs (i : Nat) : 4*w (i+1)=w i+K*b i := extend_closed hper.1 hstep hclose hper i
  let g : Nat → Int := fun i => (K:Int)-3*(w i:Int)
  have hgper : Period g k := ⟨hper.1,fun i => by dsimp [g]; rw [hwper.2 i]⟩
  have hgm (i : Nat) : g i≤4*g (i+1) := by
    have hh := hs i
    have hb' := hb i
    have hb'' : b i=0 ∨ b i=1 := by omega
    rcases hb'' with h0|h1
    · rw [h0] at hh; simp at hh; dsimp [g]; omega
    · rw [h1] at hh; simp at hh; dsimp [g]; omega
  have hg (i : Nat) : 0≤g i := by
    let P := (g 0).natAbs+1
    obtain ⟨t,ht⟩ := exists_power_above (M:=4) (B:=P) (by decide)
    have h0 : -(P:Int)<g 0 := by dsimp [P]; omega
    have hti : t≤i+k*t := by
      have hh := Nat.mul_le_mul_right t hper.1
      simp at hh
      omega
    have hn := nonneg_after g (i+k*t) P t h0 (fun j _ => hgm j) ht (i+k*t) hti (by omega)
    rw [period_mul hgper i t] at hn
    exact hn
  have hwc (i : Nat) : 3*w i≤K := by have hh := hg i; dsimp [g] at hh; omega
  obtain ⟨a,ha⟩ := hone
  obtain ⟨c,hc⟩ := hzero
  have hwpos (i : Nat) : 0<w i := by
    have hpos : 0<w (a+1) := by have hh := hs a; rw [ha,Nat.mul_one] at hh; omega
    have hprop (n : Nat) : 0<w (a+1+n) := by
      induction n with
      | zero => simpa using hpos
      | succ n ih =>
        have hh := hs (a+1+n)
        change 0<w (a+1+n+1)
        omega
    let m := a+1
    have hle : m≤i+k*m := by
      have hh := Nat.mul_le_mul_right m hper.1
      simp at hh
      omega
    have hp := hprop (i+k*m-m)
    change 0<w (m+(i+k*m-m)) at hp
    rw [show m+(i+k*m-m)=i+k*m by omega,period_mul hwper i m] at hp
    exact hp
  have hgpos (i : Nat) : 0<g i := by
    have hpos : 0<g (c+1) := by
      have hh := hs c
      rw [hc,Nat.mul_zero,Nat.add_zero] at hh
      have hgc := hg c
      dsimp [g] at *
      omega
    have hprop (n : Nat) : 0<g (c+1+n) := by
      induction n with
      | zero => simpa using hpos
      | succ n ih =>
        have hh := hgm (c+1+n)
        change 0<g (c+1+n+1)
        omega
    let m := c+1
    have hle : m≤i+k*m := by
      have hh := Nat.mul_le_mul_right m hper.1
      simp at hh
      omega
    have hp := hprop (i+k*m-m)
    change 0<g (m+(i+k*m-m)) at hp
    rw [show m+(i+k*m-m)=i+k*m by omega,period_mul hgper i m] at hp
    exact hp
  have hstrict (i : Nat) : 3*w i<K := by have hh := hgpos i; dsimp [g] at hh; omega
  have hgood (i : Nat) : PeriodicGrid.Good K (w (i+1)) := by
    have hp := hwpos (i+1)
    have hc' := hstrict (i+1)
    have hprev := hstrict i
    have hp' := hwpos i
    have hh := hs i
    have hb' := hb i
    have hb'' : b i=0 ∨ b i=1 := by omega
    unfold PeriodicGrid.Good
    rcases hb'' with h0|h1
    · rw [h0] at hh; simp at hh; omega
    · rw [h1] at hh; simp at hh; omega
  have hinj (a c : Nat) (ha : a<k) (hc : c<k) (he : w a=w c) : a=c := by
    have horder (a c : Nat) (ha : a<k) (hc : c<k) (hlt : a<c) (he : w a=w c) : False := by
      have he' : w (a+k)=w (c+k) := by rw [hwper.2,hwper.2,he]
      have hback := collision_back hK (by omega : a+k<c+k) hb (fun i _ => hwc i) (fun i _ => hs i) he'
      apply hmin (c-a) (by omega) (by omega)
      refine ⟨by omega,?_⟩
      intro i
      have hh := hback (i%k) (by have := Nat.mod_lt i hper.1; omega)
      rw [show c+k-(a+k)=c-a by omega] at hh
      rw [value_mod hper (i+(c-a)),value_mod hper i,←Nat.mod_add_mod]
      rw [←value_mod hper (i%k+(c-a))]
      exact hh.symm
    rcases Nat.lt_trichotomy a c with h|h|h
    · exact False.elim (horder a c ha hc h he)
    · exact h
    · exact False.elim (horder c a hc ha h he.symm)
  let xs := (List.range k).map w
  have hnd : xs.Nodup := by
    rw [List.nodup_iff_eq_of_getElem_eq]
    intro i j hi hj he
    have hi' : i<k := by simpa [xs] using hi
    have hj' : j<k := by simpa [xs] using hj
    apply hinj i j hi' hj'
    simpa [xs,List.getElem_map] using he
  have hgs : ∀ x, x∈xs → PeriodicGrid.Good K x := by
    intro x hx
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hx
    rw [←he]
    have hh := hgood (i+k-1)
    rw [show i+k-1+1=i+k by have := hper.1; omega,hwper.2] at hh
    exact hh
  exact PeriodicGrid.no_periodic_rank_budget_direct K k hbudget hper.1 xs (by simp [xs]) hnd hgs

#print axioms collision_back
#print axioms primitive_binary_cycle_no_go
end Signed429Digit
