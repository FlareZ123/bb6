import E4B2CounterClock

namespace BB6.Agent48E4B2Counter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def fillCap (C J N : Nat) : Nat := 2*C*C+32*C+4*C*J+24*N
def phaseCap (C J N : Nat) : Nat := fillCap C J N+34+4*J+24*N

theorem fillCap_sound (d j p C J N t : Nat)
    (hd : d≤C) (hj : j≤J) (hp : p≤N)
    (ht : t≤2*d*d+32*d+4*d*j+24*p) : t≤fillCap C J N := by
  have hdd := Nat.mul_le_mul hd hd
  have hdj := Nat.mul_le_mul hd hj
  unfold fillCap
  simp only [Nat.mul_assoc] at ht ⊢
  omega

/-- Uniform finite descent in the number of blocks following M. The large
    numerical caps are symbolic, and the proof is by induction on r alone. -/
theorem finishMarkedZero (C J N r n j : Nat)
    (hn : 0<n) (hsize : n+r≤N)
    (hc : ∀ k≤N, 2^k≤C)
    (hj : j+(r+1)*(C+1)≤J) :
    ∃ t z, run0 table t (a j (rep ZB n++(M++(rep ZB r++S))))=some z ∧
      (z.q,z.l.headD false)=(4,true) ∧ t≤(r+1)*phaseCap C J N := by
  induction r generalizing n j with
  | zero =>
    let d := 2^n-1
    have hd : d≤C := by
      have hh := hc n (by omega)
      dsimp only [d]
      omega
    have hj' : j+d≤J := by
      simp only [Nat.zero_add,Nat.one_mul] at hj
      omega
    obtain ⟨t,hr,ht⟩ := fillZero n j (M++(rep ZB 0++S))
    have ht' : t≤fillCap C J N := by
      have h : t≤2*d*d+32*d+4*d*j+24*0 := by
        change t+24*n=2*d*d+32*d+4*d*j at ht
        omega
      exact fillCap_sound d j 0 C J N t hd (by omega) (by omega) h
    obtain ⟨z,hz,hread⟩ := markedFinalN (j+d) n hn
    have hr' : run0 table t (a j (rep ZB n++(M++(rep ZB 0++S))))=
        some (a (j+d) (rep U n++(M++S))) := by
      simpa only [rep,List.nil_append] using hr
    refine ⟨t+(19+2*(j+d)+14*n),z,join0 hr' hz,hread,?_⟩
    simp only [Nat.zero_add,Nat.one_mul,phaseCap]
    omega
  | succ r ih =>
    let d := 2^n-1
    have hd : d≤C := by
      have hh := hc n (by omega)
      dsimp only [d]
      omega
    have hj' : j+d+1+(r+1)*(C+1)≤J := by
      rw [show (r+1+1)*(C+1)=(r+1)*(C+1)+(C+1) by simp only [Nat.add_mul,Nat.one_mul]] at hj
      omega
    have hj'' : j+d≤J := by omega
    obtain ⟨t,hr,ht⟩ := fillZero n j (M++(rep ZB (r+1)++S))
    have ht' : t≤fillCap C J N := by
      have h : t≤2*d*d+32*d+4*d*j+24*0 := by
        change t+24*n=2*d*d+32*d+4*d*j at ht
        omega
      exact fillCap_sound d j 0 C J N t hd (by omega) (by omega) h
    have hr' : run0 table t (a j (rep ZB n++(M++(rep ZB (r+1)++S))))=
        some (a (j+d) (rep U n++(M++(ZB++(rep ZB r++S))))) := by
      simpa only [rep,List.append_assoc] using hr
    have hov := markedOverflowN (j+d) n (rep ZB r++S) hn
    obtain ⟨s,z,hs,hread,hbound⟩ := ih (n+1) (j+d+1) (by omega) (by omega) hj'
    have hrun := join0 (join0 hr' hov) hs
    refine ⟨t+(34+4*(j+d)+24*n)+s,z,hrun,hread,?_⟩
    rw [show (r+1+1)*phaseCap C J N=(r+1)*phaseCap C J N+phaseCap C J N by simp only [Nat.add_mul,Nat.one_mul]]
    unfold phaseCap at *
    omega

/-- A one-valued initial word followed by r+1 trailing zero blocks.
    One marked overflow yields the all-zero descent above. -/
theorem finishMarkedOne (C J N r n j : Nat)
    (hsize : n+1+(r+1)≤N)
    (hc : ∀ k≤N, 2^k≤C)
    (hj : j+(r+2)*(C+1)≤J) :
    ∃ t z, run0 table t (a j (U++(rep ZB n++(M++(rep ZB (r+1)++S)))))=some z ∧
      (z.q,z.l.headD false)=(4,true) ∧ t≤(r+2)*phaseCap C J N := by
  let d := 2^(n+1)-2
  have hd : d≤C := by
    have hh := hc (n+1) (by omega)
    dsimp only [d]
    omega
  have hj' : j+d+1+(r+1)*(C+1)≤J := by
    rw [show (r+2)*(C+1)=(r+1)*(C+1)+(C+1) by simp only [show r+2=r+1+1 by omega,Nat.add_mul,Nat.one_mul]] at hj
    omega
  have hj'' : j+d≤J := by omega
  obtain ⟨t,hr,ht⟩ := fillOne n j (M++(rep ZB (r+1)++S))
  have ht' : t≤fillCap C J N := by
    have h : t≤2*d*d+32*d+4*d*j+24*1 := by
      change t+24*(n+1)=2*d*d+32*d+4*d*j+24 at ht
      omega
    exact fillCap_sound d j 1 C J N t hd (by omega) (by omega) h
  have hr' : run0 table t (a j (U++(rep ZB n++(M++(rep ZB (r+1)++S)))))=
      some (a (j+d) (rep U (n+1)++(M++(ZB++(rep ZB r++S))))) := by
    simpa only [rep,List.append_assoc] using hr
  have hov := markedOverflowN (j+d) (n+1) (rep ZB r++S) (by omega)
  obtain ⟨s,z,hs,hread,hbound⟩ := finishMarkedZero C J N r (n+2) (j+d+1)
    (by omega) (by omega) hc hj'
  have hrun := join0 (join0 hr' hov) hs
  refine ⟨t+(34+4*(j+d)+24*(n+1))+s,z,hrun,hread,?_⟩
  rw [show (r+2)*phaseCap C J N=(r+1)*phaseCap C J N+phaseCap C J N by simp only [show r+2=r+1+1 by omega,Nat.add_mul,Nat.one_mul]]
  unfold phaseCap at *
  omega

theorem lePowTwo (n : Nat) : n≤2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0<2^n := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

theorem phaseCap_simple (C J N : Nat) (hC : 1≤C) (hJ : J≤42*C) (hN : N≤C) :
    phaseCap C J N≤512*(C*C) := by
  have hcc : C≤C*C := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left C hC
  have hcj : C*J≤42*(C*C) := by
    calc
      C*J ≤ C*(42*C) := Nat.mul_le_mul_left C hJ
      _ = 42*(C*C) := by rw [Nat.mul_left_comm C 42 C]
  unfold phaseCap fillCap
  simp only [Nat.mul_assoc]
  omega

/-- Conservative complete score cap. The proof never reduces 2^N for the
    concrete 338623-bit width; it uses only monotonicity and power algebra. -/
theorem capRootBound (N : Nat) (hN : 42≤N) :
    2063780550533+20*phaseCap (2^N) (21*(2^N+1)) N+6≤2^(2*N+16) := by
  let C := 2^N
  have hC : 1≤C := Nat.pow_pos (by decide)
  have hJ : 21*(C+1)≤42*C := by omega
  have hNN : N≤C := lePowTwo N
  have hinit : 2063780550533≤C :=
    Nat.le_trans (by decide : 2063780550533≤2^42) (Nat.pow_le_pow_right (by decide) hN)
  have hphase := phaseCap_simple C (21*(C+1)) N hC hJ hNN
  have hcc : C≤C*C := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left C hC
  have hbig : 2063780550533+20*phaseCap C (21*(C+1)) N+6≤65536*(C*C) := by omega
  have he : 65536*(C*C)=2^(2*N+16) := by
    change 2^16*(2^N*2^N)=2^(2*N+16)
    rw [←Nat.pow_add,←Nat.pow_add]
    congr 1
    omega
  rw [he] at hbig
  exact hbig

#print axioms finishMarkedZero
#print axioms finishMarkedOne
#print axioms capRootBound
end BB6.Agent48E4B2Counter
