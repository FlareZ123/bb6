import BB429LowBoundary

namespace BB429.OddBurstPump
open LowReturnBand LowBoundary

/-- An even endpoint below the first-branch boundary resets in one step.
    Both rank residues have exact section coordinates, including d=1. -/
theorem even_exit (u w : Nat) (hw : w % 2 = 0) (h : w < 2*u) :
    next (u,w) = if (2*u+w)%4=2 then some (0,2*u+w+10)
      else some (11,2*u+w-2) := by
  have h0 : ¬ w ≥ 2*u+3 := by omega
  have h1 : w ≠ 2*u+2 := by omega
  have h2 : w ≠ 2*u+1 := by omega
  have h3 : w ≠ 2*u := by omega
  by_cases hd : u-w/2=1
  · have hr : (2*u+w)%4=2 := by omega
    simp [next,h0,h1,h2,h3,hw,hd,hr]
    omega
  · by_cases he : (u-w/2)%2=0
    · have hr : (2*u+w)%4≠2 := by omega
      simp [next,h0,h1,h2,h3,hw,hd,he,hr]
    · have hr : (2*u+w)%4=2 := by omega
      simp [next,h0,h1,h2,h3,hw,hd,he,hr]

/-- A terminal odd F-burst after Oe,F always has an even endpoint.
    If it is strictly below w=2u, it returns to a section with the
    explicit rank translation. This is an all-length, exact guard test. -/
theorem odd_burst_return (u d t : Nat) (hd : 6 ≤ d) (he : d%2=0)
    (hp : (u+1)%4=d%4) (hu : d+19 ≤ u) (ht : t%2=1)
    (hlo : 2* (2^t*(u+9-d)) ≤ 3*u+d+32+3*t)
    (hhi : 3*u+d+38+3*t < 4*(2^t*(u+9-d))) :
    run (t+3) (phase u d) =
      if t%4=1 then some (0,3*u+d+36+3*t)
      else some (11,3*u+d+24+3*t) := by
  let R := 3*u+d+26+3*t
  let v := 2^t*(u+9-d)-3
  let w := R-2*v
  have hp2 : 1 ≤ 2^t := Nat.pow_pos (by decide)
  have hv0 : u+9-d ≤ 2^t*(u+9-d) := by
    have h := Nat.mul_le_mul_right (u+9-d) hp2
    simpa using h
  have hv : v+3=2^t*(u+9-d) := by dsimp [v]; omega
  have hvR : 2*v+w=R := by dsimp [w,R] at *; omega
  have hpair := two_step u d hd he hp hu
  have hburst : run t (u+6-d,u+14+3*d)=some (v,w) := by
    apply section_burst
    · rw [hv,Nat.mul_comm]
      congr 1
      omega
    · rw [hvR]; dsimp [R]; omega
  have hwe : w%2=0 := by dsimp [R] at hvR; omega
  have hless : w<2*v := by dsimp [R] at hvR; omega
  have hreset := even_exit v w hwe hless
  rw [hvR] at hreset
  have hmod : (R%4=2) ↔ t%4=1 := by dsimp [R]; omega
  simp only [hmod] at hreset
  rw [show t+3=2+t+1 by omega,run_add,run_add,hpair]
  simp only [Option.bind_some,hburst,run,Option.some.injEq]
  change next (v,w) = _
  rw [hreset]
  by_cases ht4 : t%4=1
  · simp [ht4,R]
    omega
  · simp [ht4,R]
    omega

/-- Exact four-step return Oe,F,F,Eo, with a large geometric interval.
    The guard is stated in phase coordinates to avoid truncated subtraction. -/
theorem one_burst_return (u d : Nat) (hd : 6≤d) (he : d%2=0)
    (hp : (u+1)%4=d%4) (hu : d+19≤u)
    (hlo : u+1≤5*d) (hhi : 9*d≤5*u+25) :
    run 4 (phase u d) = some (0,3*u+d+39) := by
  have h := odd_burst_return u d 1 hd he hp hu (by decide) (by simp; omega) (by simp; omega)
  simpa using h

/-- Boundary-cycle composition. An arbitrary number j of complete cycles
    is followed by Oe,F and an odd F-burst; C and D determine the endpoint. -/
theorem cycle_odd_burst (j u0 d0 u t : Nat) (hd : 6≤d0) (he : d0%2=0)
    (hp : (u0+1)%4=d0%4) (hc : 3*u0+d0+24*j=3*u+d0*16^j)
    (hu : d0*16^j+19≤u) (ht : t%2=1)
    (hlo : 2*(2^t*(u+9-d0*16^j))≤3*u+d0*16^j+32+3*t)
    (hhi : 3*u+d0*16^j+38+3*t<4*(2^t*(u+9-d0*16^j))) :
    run (4*j+t+3) (phase u0 d0) =
      if t%4=1 then some (0,3*u0+d0+24*j+36+3*t)
      else some (11,3*u0+d0+24*j+24+3*t) := by
  have hD : 6≤d0*16^j := by
    have h := Nat.le_mul_of_pos_right d0 (Nat.pow_pos (a:=16) (n:=j) (by decide))
    omega
  obtain ⟨hr,hp',he'⟩ := cycles_to_boundary j u0 d0 u hd he hp hc (by omega)
  rw [show 4*j+t+3=4*j+(t+3) by omega,run_add,hr]
  simp only [Option.bind_some]
  rw [odd_burst_return u (d0*16^j) t hD he' hp' hu ht hlo hhi,←hc]

/-- Exact one-burst band in initial coordinates. This covers a different
    geometric band from the six-step LowReturnBand.return_test. -/
theorem cycle_one_test (j u0 d0 : Nat) (hd : 6≤d0) (he : d0%2=0)
    (hp : (u0+1)%4=d0%4)
    (hguard : 4*(d0*16^j)+57≤3*u0+d0+24*j)
    (hlo : 3*u0+d0+24*j+3≤16*(d0*16^j))
    (hhi : 32*(d0*16^j)≤5*(3*u0+d0+24*j)+75) :
    run (4*j+4) (phase u0 d0) = some (0,3*u0+d0+24*j+39) := by
  let C := 3*u0+d0+24*j
  let D := d0*16^j
  have hm : D%3=d0%3 := by dsimp [D]; rw [Nat.mul_mod,Nat.pow_mod]; simp
  have hcmod : C%3=D%3 := by dsimp [C]; omega
  let u := (C-D)/3
  have hc : 3*u+D=C := by dsimp [u]; omega
  have hu : D+19≤u := by omega
  have hu1 : u+1≤5*D := by omega
  have hu2 : 9*D≤5*u+25 := by omega
  have hD : 6≤D := by
    dsimp [D]
    have h := Nat.le_mul_of_pos_right d0 (Nat.pow_pos (a:=16) (n:=j) (by decide))
    omega
  obtain ⟨hr,hp',he'⟩ := cycles_to_boundary j u0 d0 u hd he hp hc.symm (by omega)
  rw [run_add,hr]
  simp only [Option.bind_some]
  change run 4 (phase u D)=some (0,C+39)
  rw [one_burst_return u D hD he' hp' hu hu1 hu2,hc]

/-- The zero-section family used in the low-side resonance program. -/
def prepared (m d : Nat) : State := (0,72*16^m+d-(12*m+6))

def center (m j d : Nat) : Nat := 72*16^m-9+d+24*j

def inBand (m j d : Nat) : Prop :=
    4*(d*16^j)+57≤center m j d ∧
    center m j d+3≤16*(d*16^j) ∧
    32*(d*16^j)≤5*center m j d+75

private theorem scale_ge (m : Nat) : 16*m≤16^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    have h : 0<16^m := Nat.pow_pos (by decide)
    omega

/-- Exact same-section translation on the whole new one-burst band. -/
theorem zero_pump (m j d : Nat) (hd : 6≤d) (hp : d%4=2)
    (hb : inBand m j d) :
    run (4*m+4*j+7) (prepared m d) =
      some (prepared m (d+(12*m+24*j+36))) := by
  let X := 16^m
  let u := 24*X-3
  have hX : 1≤X := Nat.pow_pos (by decide)
  have hscale : 16*m≤X := scale_ge m
  have hpow : 2^(4*m+3)=8*X := by
    rw [Nat.pow_add,Nat.pow_mul]
    change X*8=8*X
    omega
  have hbur : u+3=3*2^(4*m+3) := by rw [hpow]; dsimp [u]; omega
  have hcoord : 3*u+12+d=(prepared m d).2+3*(4*m+3) := by
    dsimp [u,prepared]; omega
  have hr : run (4*m+3) (prepared m d)=some (phase u d) := by
    apply zero_burst _ _ _ _ hbur
    change 2*u+(u+12+d)=(prepared m d).2+3*(4*m+3)
    omega
  have hphase : (u+1)%4=d%4 := by dsimp [u]; omega
  have hC : center m j d=3*u+d+24*j := by dsimp [center,u]; omega
  obtain ⟨hg,hl,hh⟩ := hb
  rw [hC] at hg hl hh
  have hret := cycle_one_test j u d hd (by omega) hphase hg hl hh
  rw [show 4*m+4*j+7=(4*m+3)+(4*j+4) by omega,run_add,hr]
  simp only [Option.bind_some,hret,Option.some.injEq,Prod.mk.injEq]
  change (0,3*u+d+24*j+39) = (0,72*16^m+(d+(12*m+24*j+36))-(12*m+6))
  simp only [Prod.mk.injEq,true_and]
  dsimp [u,X]; omega

/-- The exact guard set is an interval in the deviation, for fixed scale
    and cycle count. Hence two endpoint checks suffice for any pump count. -/
theorem inBand_between (m j a b d : Nat) (ha : inBand m j a)
    (hb : inBand m j b) (hl : a≤d) (hh : d≤b) : inBand m j d := by
  let P := 16^j
  have hP : 1≤P := Nat.pow_pos (by decide)
  have hg1 : a*P+(d-a)≤d*P := by
    have h := Nat.mul_le_mul_left (d-a) hP
    have he : d=a+(d-a) := by omega
    conv => rhs; rw [he,Nat.add_mul]
    simp only [Nat.mul_one] at h
    omega
  have hg2 : d*P+(b-d)≤b*P := by
    have h := Nat.mul_le_mul_left (b-d) hP
    have he : b=d+(b-d) := by omega
    conv => rhs; rw [he,Nat.add_mul]
    simp only [Nat.mul_one] at h
    omega
  obtain ⟨_,hal,_⟩ := ha
  obtain ⟨hbg,_,hbh⟩ := hb
  change center m j a+3≤16*(a*P) at hal
  change 4*(b*P)+57≤center m j b at hbg
  change 32*(b*P)≤5*center m j b+75 at hbh
  have hc1 : center m j a+(d-a)=center m j d := by unfold center; omega
  have hc2 : center m j d+(b-d)=center m j b := by unfold center; omega
  change 4*(d*P)+57≤center m j d ∧ center m j d+3≤16*(d*P) ∧
    32*(d*P)≤5*center m j d+75
  omega

def shift (m j : Nat) : Nat := 12*m+24*j+36

def length (m j : Nat) : Nat := 4*m+4*j+7

/-- Arbitrarily many exact zero-section returns, checking only the first
    and last starting deviations. -/
theorem repeat_pump (m j d r : Nat) (hd : 6≤d) (hp : d%4=2)
    (hfirst : inBand m j d) (hlast : inBand m j (d+shift m j*(r-1))) :
    run (length m j*r) (prepared m d) = some (prepared m (d+shift m j*r)) := by
  induction r with
  | zero => simp [run]
  | succ r ih =>
    have hlast' : inBand m j (d+shift m j*r) := by simpa using hlast
    have hmul := Nat.mul_le_mul_left (shift m j) (show r-1≤r by omega)
    have hprev : inBand m j (d+shift m j*(r-1)) :=
      inBand_between m j d _ _ hfirst hlast' (by omega) (by omega)
    have hrun := ih hprev
    have hmod : shift m j%4=0 := by simp [shift,Nat.add_mod,Nat.mul_mod]
    have hmod' : (d+shift m j*r)%4=2 := by rw [Nat.add_mod,Nat.mul_mod,hmod,hp]; simp
    have hstep := zero_pump m j (d+shift m j*r) (by omega) hmod' hlast'
    change run (length m j) (prepared m (d+shift m j*r)) =
      some (prepared m (d+shift m j*r+shift m j)) at hstep
    rw [Nat.mul_succ,run_add,hrun]
    simp only [Option.bind_some,hstep,Nat.add_assoc,Nat.mul_succ]

/-- A convenient uniformly scaled subinterval. The exact inBand theorem
    remains usable outside this conservative 5X..10X interval. -/
theorem scaled_band (m j d : Nat) (hm : 1≤m) (hj : j≤m)
    (hl : 5*16^m≤d*16^j) (hh : d*16^j≤10*16^m) : inBand m j d := by
  have hX : 16*m≤16^m := scale_ge m
  have hd : d≤d*16^j := Nat.le_mul_of_pos_right d (Nat.pow_pos (by decide))
  unfold inBand center
  omega


/-- The complementary two-step block: a false-phase odd state, followed by
    its even F successor, returns to a true-phase odd state. -/
theorem two_step_false (u d : Nat) (hd : 6≤d) (he : d%2=0)
    (hp : (u+1)%4 ≠ d%4) (hu : d+29≤u) :
    run 2 (phase u d) = some (u-d-2,u+3*d+26) := by
  have huodd : u%2=1 := by omega
  have hstep1 : next (phase u d) =
      some ((u-d-5)/2,2*u+2*d+24) := by
    simp [next,phase]
    omega
  have hstep2 : next ((u-d-5)/2,2*u+2*d+24) =
      some (u-d-2,u+3*d+26) := by
    simp [next]
    omega
  rw [show 2=1+1 by omega,run_add]
  simp [run,hstep1,hstep2]

/-- When the one-F terminal burst overshoots the even reset boundary, one
    further F step and the odd/even exits land exactly on section 11. -/
theorem odd_burst_overrun_return (u d e : Nat)
    (hd : 6≤d) (he : d%2=0) (hp : (u+1)%4=d%4)
    (hu : d+19≤u)
    (hover : 5*u+36≤9*d)
    (heq : 2*e+17*d=13*u+101)
    (heven : e%2=0) (hege : 4≤e)
    (hreset : 35*d<23*u+187) :
    run 6 (phase u d) = some (11,3*u+d+41) := by
  let R := 3*u+d+29
  let v := 2*(u+9-d)-3
  let w := R-2*v
  let ru := 2*v+3
  let rw := w-2*v-3
  let su := e+7
  let sw := 2*rw-4
  have hpair := two_step u d hd he hp hu
  have hv : v+3=2*(u+9-d) := by
    dsimp [v]
    omega
  have hvR : 2*v+w=R := by
    dsimp [w]
    omega
  have hburst : run 1 (u+6-d,u+14+3*d)=some (v,w) := by
    apply section_burst
    · rw [hv,Nat.mul_comm]
      congr 1
      omega
    · rw [hvR]
      dsimp [R]
      omega
  have hru : ru=4*u+33-4*d := by
    dsimp [ru,v]
    omega
  have hw : w=5*d-u-1 := by
    dsimp [w,R,v]
    omega
  have hrw : rw=9*d-5*u-34 := by
    dsimp [rw]
    rw [hw,hru]
    omega
  have hrwOdd : rw%2=1 := by
    rw [hrw]
    omega
  have hrw3 : 3≤rw := by
    rw [hrw]
    omega
  have hstep1 : next (v,w)=some (ru,rw) := by
    have hge : 2*v+3≤w := by
      rw [hrw]
      dsimp [ru]
      omega
    simp [next,hge,ru,rw]
  have heq' : 2*e=2*ru-rw+1 := by
    rw [hru,hrw]
    omega
  have hdiv : 2*(rw/2)=rw-1 := by omega
  have hlow : ru-rw/2=e := by omega
  have hfirst : rw<2*ru+3 := by
    rw [hru,hrw]
    omega
  have hstep2 : next (ru,rw)=some (su,sw) := by
    simp [next,hfirst,hrwOdd,hlow,heven,hege,hrw3,su,sw]
  have hsw : sw=18*d-10*u-72 := by
    dsimp [sw]
    rw [hrw]
    omega
  have hsu2 : 2*su=13*u+115-17*d := by
    dsimp [su]
    omega
  have hsEven : sw%2=0 := by
    rw [hsw]
    omega
  have hsLess : sw<2*su := by
    rw [hsw,hsu2]
    omega
  have hrank : 2*su+sw=3*u+d+43 := by
    rw [hsu2,hsw]
    omega
  have hsMod : (2*su+sw)%4≠2 := by
    rw [hrank]
    omega
  have hreset' : next (su,sw)=some (11,3*u+d+41) := by
    rw [even_exit su sw hsEven hsLess]
    simp [hsMod,hrank]
    omega
  have htail : run 4 (u+6-d,u+14+3*d)=some (11,3*u+d+41) := by
    rw [show 4=1+3 by omega,run_add,hburst]
    simp only [Option.bind_some]
    rw [show 3=1+2 by omega,run_add,hstep1]
    simp only [Option.bind_some]
    rw [show 2=1+1 by omega,run_add,hstep2]
    simp only [Option.bind_some,run,hreset']
  rw [show 6=2+4 by omega,run_add,hpair]
  simpa using htail

#print axioms two_step_false
#print axioms odd_burst_overrun_return

#print axioms inBand_between
#print axioms repeat_pump
#print axioms scaled_band
#print axioms even_exit
#print axioms odd_burst_return
#print axioms cycle_odd_burst
#print axioms cycle_one_test
#print axioms zero_pump
end BB429.OddBurstPump
