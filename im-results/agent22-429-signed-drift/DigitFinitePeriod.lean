import DigitCycle

namespace Signed429Digit
open BB429PeriodExtraction

private theorem int_contract (f : Nat → Int) (n : Nat)
    (h : ∀ i, i<n → 4*f (i+1)=f i) : (4:Int)^n*f n=f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ,Int.mul_assoc,h n (by omega)]
    exact ih (fun i hi => h i (by omega))

private theorem closed_int_nonneg (v : Nat → Int) (b : Nat → Nat) (K k : Nat)
    (hk : 0<k) (hper : Period b k)
    (hs : ∀ i, i<k → 4*v (i+1)=v i+(K:Int)*(b i:Int))
    (hclose : v k=v 0) : ∀ i, i≤k → 0≤v i := by
  let w := fun i => v (i%k)
  have hwper : Period w k := ⟨hk,fun i => by simp [w,Nat.add_mod_right]⟩
  have hwstep (i : Nat) : 4*w (i+1)=w i+(K:Int)*(b i:Int) := by
    have hi := Nat.mod_lt i hk
    have hh := hs (i%k) hi
    dsimp [w]
    rw [value_mod hper i,←Nat.mod_add_mod]
    by_cases he : i%k+1=k
    · rw [he,hclose] at hh
      rw [he,Nat.mod_self]
      exact hh
    · rw [Nat.mod_eq_of_lt (by omega : i%k+1<k)]
      exact hh
  have hm (i : Nat) : w i≤4*w (i+1) := by
    have hh := hwstep i
    have hmul := Int.mul_nonneg (Int.natCast_nonneg K) (Int.natCast_nonneg (b i))
    omega
  let P := (w 0).natAbs+1
  obtain ⟨t,ht⟩ := exists_power_above (M:=4) (B:=P) (by decide)
  have h0 : -(P:Int)<w 0 := by dsimp [P]; omega
  intro i hi
  have hti : t≤i+k*t := by
    have hh := Nat.mul_le_mul_right t hk
    simp at hh
    omega
  have hn := nonneg_after w (i+k*t) P t h0 (fun j _ => hm j) ht (i+k*t) hti (by omega)
  rw [period_mul hwper i t] at hn
  dsimp [w] at hn
  by_cases he : i=k
  · rw [he,Nat.mod_self] at hn
    rw [he,hclose]
    exact hn
  · rwa [Nat.mod_eq_of_lt (by omega : i<k)] at hn

private theorem double_budget {u r : Nat → Nat} {d : Nat → Digit} {N k : Nat}
    (h : FinitePath u r d N) (hk : k%2=1) (hlen : k+k≤N)
    (hper : ∀ i, i+k<N → mark (d (i+k))=mark (d i)) : r (k+k)-r 0≤12*k := by
  have hpair (i : Nat) (hi : i<k) : cost (d i)+cost (d (i+k))≤12 := by
    have hm := hper i (by omega)
    have ht := (h.step i (by omega)).typeParity
    have ht' := (h.step (i+k) (by omega)).typeParity
    have hp := rank_parity h i (by omega)
    have hp' := rank_parity h (i+k) (by omega)
    cases he : d i <;> cases he' : d (i+k) <;> simp [he,he',mark,cost,parity] at * <;> omega
  have hsum (i : Nat) (hi : i≤k) : r i+r (k+i)≤r 0+r k+12*i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 := (h.step i (by omega)).rank
      have h2 := (h.step (i+k) (by omega)).rank
      have hp := hpair i (by omega)
      have hh := ih (by omega)
      rw [show k+(i+1)=i+k+1 by omega,show k+i=i+k by omega] at *
      omega
  have hh := hsum k (by omega)
  omega

/-- A finite binary periodic itinerary in the exact digit clock cannot
last 4p+t digits when all ranks are bounded by P<4^t/2. -/
theorem finite_binary_period_bound {u r : Nat → Nat} {d : Nat → Digit} {N P t p : Nat}
    (h : FinitePath u r d N) (hP : ∀ i, i≤N → r i≤P) (hpow : 2*P<4^t)
    (hp : 0<p) (hper : ∀ i, i+p<N → mark (d (i+p))=mark (d i)) : N<4*p+t := by
  apply Classical.byContradiction
  intro hlong
  let b := fun i => mark (d (i%p))
  have hbper : Period b p := ⟨hp,fun i => by simp [b,Nat.add_mod_right]⟩
  have hb (i : Nat) : b i≤1 := mark_le_one _
  have hbd (i : Nat) (hi : i<N) : mark (d i)=b i := finite_period_extension (b:=fun i => mark (d i)) hp hper i hi
  obtain ⟨k,hkper,hmin⟩ := least_period b p hbper
  have hk : 0<k := hkper.1
  have hkp : k≤p := by
    apply Classical.byContradiction
    intro hgt
    exact hmin p hp (by omega) hbper
  by_cases hz : ∃ i, b i=0
  · by_cases ho : ∃ i, b i=1
    · let q := if k%2=0 then k else k+k
      have hq : 0<q := by dsimp [q]; split <;> omega
      have hqe : q%2=0 := by dsimp [q]; split <;> omega
      have hqk : q≤2*k := by dsimp [q]; split <;> omega
      have hN : 2*q+t≤N := by omega
      have hqper : Period b q := by
        refine ⟨hq,?_⟩
        intro i
        dsimp [q]
        split
        · exact hkper.2 i
        · rw [←Nat.add_assoc,hkper.2,hkper.2]
      have hdper : ∀ i, i+q<N → d (i+q)=d i := by
        apply typed_repeat h hqe
        intro i hi
        rw [hbd (i+q) hi,hbd i (by omega),hqper.2]
      let L := r q-r 0
      have hL : 0<L := by
        have hh := rank_growth h 0 q (by omega)
        simp at hh
        dsimp [L]; omega
      have hLe : L%2=0 := by
        have hh := rank_parity h q (by omega)
        dsimp [L]; omega
      have hgap (i : Nat) (hi : i+q≤N) : r (i+q)=r i+L := by
        induction i with
        | zero => simp only [Nat.zero_add]; dsimp [L]; omega
        | succ i ih =>
          have h1 := (h.step i (by omega)).rank
          have h2 := (h.step (i+q) (by omega)).rank
          have he := hdper i (by omega)
          rw [he] at h2
          have hh := ih (by omega)
          change r (i+1+q)=r (i+1)+L
          rw [show i+1+q=i+q+1 by omega]
          omega
      let s : Nat → Int := fun i => (u (i+q):Int)-(u i:Int)
      have hs (i : Nat) (hi : i+q<N) : 4*s (i+1)=s i+(L:Int)*(b i:Int) := by
        have h1 := (h.step i (by omega)).height
        have h2 := (h.step (i+q) hi).height
        rw [hdper i hi,hgap i (by omega)] at h2
        have hb' := hbd i (by omega)
        dsimp [s]
        rw [show i+1+q=i+q+1 by omega]
        cases he : d i <;> simp [he,mark,offset] at h1 h2 hb' <;> rw [←hb'] <;> omega
      let dd : Nat → Int := fun i => s (i+q)-s i
      have hdd (i : Nat) (hi : i<t) : 4*dd (i+1)=dd i := by
        have h1 := hs i (by omega)
        have h2 := hs (i+q) (by omega)
        rw [hqper.2] at h2
        dsimp [dd]
        rw [show i+1+q=i+q+1 by omega]
        omega
      have hcon := int_contract dd t hdd
      have hbound (i : Nat) (hi : i≤N) : u i≤P := by
        have hh := (h.interior i hi).2.1
        have hp' := hP i hi
        omega
      have ha := hbound 0 (by omega)
      have hc := hbound q (by omega)
      have hd := hbound (q+q) (by omega)
      have hdd0 : -(2*(P:Int))≤dd 0 ∧ dd 0≤2*(P:Int) := by
        dsimp [dd,s]; simp only [Nat.zero_add]; omega
      have hpow' : (2*(P:Int))<(4:Int)^t := by exact_mod_cast hpow
      have hddz : dd 0=0 := by
        by_cases hd0 : 0<dd t
        · have hh := Int.mul_le_mul_of_nonneg_left (by omega : 1≤dd t) (Int.pow_nonneg (n:=4) (m:=t) (by decide))
          rw [Int.mul_one,hcon] at hh
          omega
        · by_cases hd1 : dd t<0
          · have hh := Int.mul_le_mul_of_nonneg_left (by omega : dd t≤ -1) (Int.pow_nonneg (n:=4) (m:=t) (by decide))
            rw [Int.mul_neg,Int.mul_one,hcon] at hh
            omega
          · have he : dd t=0 := by omega
            rw [he,Int.mul_zero] at hcon
            omega
      have hcloseq : s q=s 0 := by dsimp [dd] at hddz; simp at hddz; omega
      have hclosek : s k=s 0 := by
        by_cases he : k%2=0
        · have hq' : q=k := by simp [q,he]
          rwa [hq'] at hcloseq
        · have hq' : q=k+k := by simp [q,he]
          let f := fun i => s (i+k)-s i
          have hf (i : Nat) (hi : i<k) : 4*f (i+1)=f i := by
            have h1 := hs i (by omega)
            have h2 := hs (i+k) (by omega)
            rw [hkper.2] at h2
            dsimp [f]
            rw [show i+1+k=i+k+1 by omega]
            omega
          have hh := int_contract f k hf
          have hh' : f k= -(f 0) := by dsimp [f]; simp only [Nat.zero_add]; rw [hq'] at hcloseq; omega
          rw [hh',Int.mul_neg] at hh
          have hpos : 0<(4:Int)^k := Int.pow_pos (by decide)
          by_cases hpos' : 0<f 0
          · have hm := Int.mul_pos hpos hpos'
            omega
          · by_cases hneg' : f 0<0
            · have hm := Int.mul_pos hpos (by omega : 0< -(f 0))
              rw [Int.mul_neg] at hm
              omega
            · have hh'' : f 0=0 := by omega
              dsimp [f] at hh''; simp at hh''; omega
      have heven (i : Nat) (hi : i≤k) : s i%2=0 := by
        by_cases hlt : i<k
        · have h1 := (h.step i (by omega)).inputParity
          have h2 := (h.step (i+q) (by omega)).inputParity
          rw [hdper i (by omega)] at h2
          dsimp [s]; omega
        · have he : i=k := by omega
          rw [he,hclosek]
          have h1 := (h.step 0 (by omega)).inputParity
          have h2 := (h.step q (by omega)).inputParity
          have hh := hdper 0 (by omega)
          simp at hh
          rw [hh] at h2
          dsimp [s]; simp only [Nat.zero_add]; omega
      have hnonneg := closed_int_nonneg s b L k hk hkper (fun i hi => hs i (by omega)) hclosek
      let K := L/2
      let v := fun i => (s i).toNat/2
      have hK : 0<K := by dsimp [K]; omega
      have hbudget : K≤6*k := by
        by_cases he : k%2=0
        · have hq' : q=k := by simp [q,he]
          have hg := rank_growth h 0 q (by omega)
          simp at hg
          dsimp [K,L]; omega
        · have hq' : q=k+k := by simp [q,he]
          have hg := double_budget h (by omega : k%2=1) (by omega : k+k≤N) (fun i hi => by rw [hbd (i+k) hi,hbd i (by omega),hkper.2])
          dsimp [K,L]; rw [hq']; omega
      have hv (i : Nat) (hi : i<k) : 4*v (i+1)=v i+K*b i := by
        have h1 := hs i (by omega)
        have he := heven i (by omega)
        have he' := heven (i+1) (by omega)
        have hn := hnonneg i (by omega)
        have hn' := hnonneg (i+1) (by omega)
        have hcast : ((s i).toNat:Int)=s i := Int.toNat_of_nonneg hn
        have hcast' : ((s (i+1)).toNat:Int)=s (i+1) := Int.toNat_of_nonneg hn'
        have hbi := hb i
        have hcases : b i=0 ∨ b i=1 := by omega
        dsimp [v,K]
        rcases hcases with h0|h1'
        · rw [h0] at h1 ⊢; simp at h1 ⊢; omega
        · rw [h1'] at h1 ⊢; simp at h1 ⊢; omega
      have hvc : v k=v 0 := by dsimp [v]; rw [hclosek]
      exact primitive_binary_cycle_no_go v b K k hK hbudget hkper hmin hb hz ho hv hvc
    · have hall (i : Nat) (hi : i<N) : mark (d i)=0 := by
        rw [hbd i hi]
        have hh := hb i
        apply Classical.byContradiction
        intro hne
        exact ho ⟨i,by omega⟩
      have hh := no_zero_run h (hP 0 (by omega)) (by omega : P<4^t) hall
      omega
  · have hall (i : Nat) (hi : i<N) : mark (d i)=1 := by
      rw [hbd i hi]
      have hh := hb i
      apply Classical.byContradiction
      intro hne
      exact hz ⟨i,by omega⟩
    have hh := no_one_run h (hP 0 (by omega)) (by omega : P<4^t) hall
    omega

#print axioms finite_binary_period_bound
end Signed429Digit
