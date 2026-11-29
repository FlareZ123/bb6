import OffsetOneSecondParentArithmetic

open CancellationNat
open CancellationGap
open CancellationMidBand
open BB6.Agent46.OffsetOneSecondParent

namespace BB6.Agent46.SecondDigitWideBand

/-- The stronger quadratic lower bound used to make the first binary cut
long enough. -/
theorem nine_pow_ge_sixtyfour_sq (r : Nat) (hr : 3 ≤ r) :
    64*r*r ≤ 9^r := by
  induction r with
  | zero => omega
  | succ r ih =>
      by_cases hbase : r = 2
      · subst r
        norm_num
      · have hr' : 3 ≤ r := by omega
        have ih' := ih hr'
        have hlin : r+1 ≤ 3*r := by omega
        have hsq : (r+1)*(r+1) ≤ (3*r)*(3*r) :=
          Nat.mul_le_mul hlin hlin
        have hscale : 64*(r+1)*(r+1) ≤ 9*(64*r*r) := by
          nlinarith
        have hmul : 9*(64*r*r) ≤ 9*9^r :=
          Nat.mul_le_mul_left 9 ih'
        rw [Nat.pow_succ]
        nlinarith

/-- Powers of three have a five-cycle modulo 22. -/
theorem three_pow_mod22 (k : Nat) :
    3^k%22=1 ∨ 3^k%22=3 ∨ 3^k%22=9 ∨ 3^k%22=5 ∨ 3^k%22=15 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have hstep : 3^(k+1)%22=((3^k%22)*3)%22 := by
        calc
          3^(k+1)%22=(3^k*3)%22 := by rw [Nat.pow_succ]
          _=((3^k%22)*(3%22))%22 := by rw [Nat.mul_mod]
          _=((3^k%22)*3)%22 := by norm_num
      rcases ih with h|h|h|h|h
      · right; left; rw [hstep,h]; norm_num
      · right; right; left; rw [hstep,h]; norm_num
      · right; right; right; left; rw [hstep,h]; norm_num
      · right; right; right; right; rw [hstep,h]; norm_num
      · left; rw [hstep,h]; norm_num

/-- Two representatives below a modulus that differ by a multiple of it
are equal. -/
theorem eq_of_mod_eq_small (u x y X Y : Nat)
    (h : x+u*X = y+u*Y) (hx : x<u) (hy : y<u) :
    x=y := by
  have hm : x%u=y%u := by
    have hh := congrArg (fun z => z%u) h
    simpa [Nat.add_mod, Nat.mul_mod] using hh
  have hxmod : x%u=x := Nat.mod_eq_of_lt hx
  have hymod : y%u=y := Nat.mod_eq_of_lt hy
  omega

/-- The second binary digit of the quotient identity rules out every
immediate predecessor in the enlarged cancellation band. This is an
arithmetic theorem about the exact Space Needle inverse equation. -/
theorem no_second_digit_wide_band_parent
    (r s y : Nat)
    (hr : 50≤r)
    (hy : 55*y = 8*(2^(valuationA r))*P (2^(valuationA r)) r + 25)
    (hlo : valuationA r ≤ (2*r-1)*s)
    (hhi : (2*r-3)*s + 2*cancellation_threshold r + 16 ≤
      2*valuationA r) :
    ¬ ∃ q, y = (2^(valuationA r+s)+3)*q +
      3*2^(valuationA r+s-1) + valuationA r+s+2 := by
  let a := valuationA r
  let d := cancellation_threshold r
  let A := 2^a
  let u := 2^s
  let n := 3^(2*r-1)
  let C := 165*n+110*s-50
  let D := 2^(a+s)+3
  let E := 2*r*s-4
  let U := 2^E
  let S := geomSum u (2*r)

  have hr2 : 2 ≤ r := by omega
  have hr3 : 3 ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  have hval2 : 2*a = 9^r+5 := by
    dsimp [a]
    exact valuationA_double r
  have hpow9 :9^r=3^(2*r) := by
    calc
      9^r=(3^2)^r := by norm_num
      _=3^(2*r) := by rw [Nat.pow_mul]
  have h3n :3*n=9^r := by
    dsimp [n]
    calc
      3*3^(2*r-1)=3^(2*r-1)*3 := Nat.mul_comm _ _
      _=3^((2*r-1)+1) := by rw [← Nat.pow_succ]
      _=3^(2*r) := by congr 1; omega
      _=9^r := hpow9.symm
  have h2a3n : 2*a=3*n+5 := by nlinarith [hval2,h3n]
  have h9sq : 64*r*r ≤ 9^r :=
    nine_pow_ge_sixtyfour_sq r hr3
  have ha32 : 32*r*r ≤ a := by nlinarith [hval2,h9sq]
  have hs16 : 16*r ≤ s := by
    by_contra hnot
    have hs' : s ≤ 16*r-1 := by omega
    have hmul : (2*r-1)*s ≤ (2*r-1)*(16*r-1) :=
      Nat.mul_le_mul_left (2*r-1) hs'
    have hsmall : (2*r-1)*(16*r-1) < 32*r*r := by nlinarith
    omega

  have hlogGap : n+5 ≤ 2^d := by
    dsimp [n,d]
    exact log2_gap_five r hr2
  have hnlt : n < 2^d := by omega
  have hpowlo : 2^(3*r-2) ≤ n := by
    dsimp [n]
    exact pow_three_growth r (by omega)
  have hdlo : 3*r-1 ≤ d := by
    by_contra hnot
    have hdle : d ≤ 3*r-2 := by omega
    have hpowd : 2^d ≤ 2^(3*r-2) :=
      pow_two_mono d (3*r-2) hdle
    omega
  have hpowhi : n < 2^(4*r-3) := by
    dsimp [n]
    have hgap := three_pow_gap r hr2
    omega
  have hloghi : Nat.log2 n < 4*r-3 :=
    (Nat.log2_lt (by positivity : 0<n)).mpr hpowhi
  have hdhi : d ≤ 4*r-3 := by
    dsimp [d,cancellation_threshold]
    omega

  have hupper2 : (2*r-3)*s + 2*d + 16 ≤ 2*a := by
    simpa [a,d] using hhi
  have hstrict : (2*r-3)*s < 3*n := by omega
  have hcoef97 : 97 ≤ 2*r-3 := by omega
  have h97s : 97*s ≤ (2*r-3)*s :=
    Nat.mul_le_mul_right s hcoef97
  have h97slt : 97*s < 3*n := lt_of_le_of_lt h97s hstrict
  have hsn : 2*s < n := by nlinarith
  have hCeq :C+50=165*n+110*s := by
    dsimp [C]
    omega
  have hCbound : C < 220*n := by
    nlinarith [hsn,hCeq]
  have h256pow :256*2^d=2^(d+8) := by
    calc
      256*2^d=2^d*256 := by ring
      _=2^d*2^8 := by norm_num
      _=2^(d+8) := by rw [Nat.pow_add]
  have h256n : 256*n < 2^(d+8) := by
    have h := Nat.mul_lt_mul_of_pos_left hnlt (by decide : 0<256)
    nlinarith [h,h256pow]
  have hCpow : C < 2^(d+8) := by nlinarith [hCbound,h256n]
  have haD : d+10 ≤ a := by nlinarith [ha32,hdhi,hr]
  have hCpowA : C < 2^(a-2) := by
    have hpow : 2^(d+8) ≤ 2^(a-2) :=
      pow_two_mono (d+8) (a-2) (by omega)
    exact lt_of_lt_of_le hCpow hpow
  have hA8 : 8 ≤ A := by
    dsimp [A]
    have hp := pow_two_mono 3 a (by omega)
    norm_num at hp ⊢
    exact hp
  have hu2 : 2 ≤ u := by
    dsimp [u]
    have hp := pow_two_mono 1 s (by omega)
    norm_num at hp ⊢
    exact hp
  have hu3 : 3 ≤ u := by
    dsimp [u]
    have hp := pow_two_mono 2 s (by omega)
    norm_num at hp ⊢
    omega
  have hd3s : d+3 ≤ s := by omega
  have ha4 : 4 ≤ a := by omega
  have hm0T : s ≤ a+s-4 := by omega

  let m0 := a+s-4
  obtain ⟨L,c,m,hcut,hcLo,hcHi,hmLo,hmHi⟩ :=
    choose_cut m0 s (d+2) (by omega) hm0T
  have hLlt : L < 2*r := by
    by_contra hnot
    have hLge : 2*r ≤ L := by omega
    have hmul : 2*r*s ≤ L*s := Nat.mul_le_mul_right s hLge
    rw [hcut] at hmHi
    omega
  have hLplus : L+1 ≤ 2*r := by omega
  have h2rs : a+s ≤ 2*r*s := by
    have hmul : (2*r-1)*s ≤ 2*r*s :=
      Nat.mul_le_mul_right s (by omega)
    omega
  have hmE : m ≤ E := by
    dsimp [E,m0] at hmHi ⊢
    omega
  have hmGeS : s ≤ m := by
    dsimp [m0] at hmLo
    omega
  have hmLower : a+s ≤ m+d+4 := by
    dsimp [m0] at hmLo
    omega
  have hlamLo : 4 ≤ a+s-m := by omega
  have hlamHi : a+s-m ≤ d+4 := by omega

  let lam := a+s-m
  let M := 2^m
  let R := geomSum u (L+1)
  let G := geomSum u (2*r-(L+1))
  let qU := 2^(E-m)
  let Q := 2^(s-c)*G

  have hMform : M=u^L*2^c := by
    dsimp [M,u]
    calc
      2^m = 2^(L*s+c) := by congr 1; exact hcut
      _ = 2^(L*s)*2^c := by rw [Nat.pow_add]
      _ = (2^s)^L*2^c := by rw [Nat.mul_comm L s,Nat.pow_mul]
  have hRlt : R < 2*u^L := by
    dsimp [R]
    exact geomSum_lt_two_mul_pow u L hu2
  have hnpos : 0<n := by positivity
  have h2n : 2*n < 2^c := by
    have hsmall :2*n<2^(d+1) := by
      have h := Nat.mul_lt_mul_of_pos_left hnlt (by decide :0<2)
      calc
        2*n<2*2^d := h
        _=2^d*2 := by ring
        _=2^(d+1) := by rw [Nat.pow_succ]
    exact lt_of_lt_of_le hsmall (pow_two_mono (d+1) c (by omega))
  have hnRlt : n*R < M := by
    calc
      n*R < n*(2*u^L) := Nat.mul_lt_mul_of_pos_left hRlt hnpos
      _ = u^L*(2*n) := by ring
      _ < u^L*2^c := Nat.mul_lt_mul_of_pos_left h2n (by positivity)
      _ = M := hMform.symm
  have hULform : u^(L+1)=M*2^(s-c) := by
    dsimp [u,M]
    have hexp : s*(L+1)=m+(s-c) := by rw [hcut]; omega
    rw [Nat.pow_mul,hexp,Nat.pow_add]
  have hSsplit : S=R+u^(L+1)*G := by
    dsimp [S,R,G]
    have hsum : (L+1)+(2*r-(L+1))=2*r := by omega
    have h := geomSum_add u (L+1) (2*r-(L+1))
    simpa [hsum] using h
  have hMfactor :M=u*2^(m-s) := by
    dsimp [M,u]
    calc
      2^m=2^(s+(m-s)) := by congr 1; omega
      _=2^s*2^(m-s) := by rw [Nat.pow_add]

  have hSpos :0<S := by
    dsimp [S]
    exact geomSum_pos u (2*r) (by omega)
  have hSlt : S < 2*u^(2*r-1) := by
    have h := geomSum_weighted_lt r u 1 hr1 hu2 hu3
    simpa [S] using h
  have hSltPow :S<u^(2*r) := by
    have hpow :u^(2*r)=u^(2*r-1)*u := by
      calc
        u^(2*r)=u^((2*r-1)+1) := by congr 1; omega
        _=u^(2*r-1)*u := by rw [Nat.pow_succ]
    have hmul :2*u^(2*r-1)≤u^(2*r-1)*u := by
      calc
        2*u^(2*r-1)=u^(2*r-1)*2 := by ring
        _ ≤u^(2*r-1)*u := Nat.mul_le_mul_left (u^(2*r-1)) hu2
    rw [hpow]
    exact lt_of_lt_of_le hSlt hmul
  have hUform : u^(2*r)=16*U := by
    dsimp [u,U]
    rw [Nat.pow_mul]
    have hexp : s*(2*r)=4+(2*r*s-4) := by omega
    rw [hexp,Nat.pow_add]
    norm_num
  have hCgt :48*n<C := by
    nlinarith [hCeq,hnpos]
  have hCUgt :48*n*U<C*U :=
    Nat.mul_lt_mul_of_pos_right hCgt (by positivity)
  have hthreeS :3*n*S<3*n*u^(2*r) :=
    Nat.mul_lt_mul_of_pos_left hSltPow (by positivity)
  have hthreeU :3*n*u^(2*r)=48*n*U := by
    rw [hUform]
    ring
  have hZpos :3*n*S<C*U := lt_trans hthreeS (by rw [hthreeU]; exact hCUgt)
  let Z := C*U-3*n*S
  have hZeq : Z+3*n*S=C*U :=
    Nat.sub_add_cancel (Nat.le_of_lt hZpos)

  have hDodd :Odd D := by
    refine ⟨2^(a+s-1)+1, ?_⟩
    dsimp [D]
    calc
      2^(a+s)+3=2^((a+s-1)+1)+3 := by congr 1; omega
      _=2^(a+s-1)*2+3 := by rw [Nat.pow_succ]
      _=2*(2^(a+s-1)+1)+1 := by ring
  have hDcop16 : D.Coprime 16 := by
    have h := Nat.coprime_two_right.mpr hDodd
    have h' := Nat.Coprime.pow_right 4 h
    simpa using h'

  intro hparent
  rcases hparent with ⟨q,hq⟩
  have hy' :55*y=8*A*P A r+25 := by
    simpa [a,A] using hy
  have hDdef :D=2^(a+s)+3 := rfl
  have hpowStep :2^(a+s)=2*2^(a+s-1) := by
    calc
      2^(a+s)=2^((a+s-1)+1) := by congr 1; omega
      _=2^(a+s-1)*2 := by rw [Nat.pow_succ]
      _=2*2^(a+s-1) := by ring
  have hq' :
      y=(2^(a+s)+3)*q+3*2^(a+s-1)+a+s+2 := by
    simpa [D] using hq
  have hParentSum :16*A*P A r=C+55*D*(2*q+3) := by
    have h110a :110*a=165*n+275 := by nlinarith [hval2,h3n]
    rw [hDdef]
    nlinarith [hy',hq',h110a,hpowStep,hCeq]
  have hParentDiff :16*A*P A r-C=55*D*(2*q+3) := by omega
  have hDdivBase :D∣(16*A*P A r-C) :=
    ⟨55*(2*q+3),hParentDiff⟩
  have hDdivBig :D∣u^(2*r)*(16*A*P A r-C) := by
    rcases hDdivBase with ⟨k,hk⟩
    refine ⟨u^(2*r)*k, ?_⟩
    rw [hk]
    ring

  have hAU :A*u+3=D := by
    dsimp [A,u,D]
    rw [← Nat.pow_add]
    congr 1
    omega
  have hcert := cert_identity A u r hA8 hu2
  have h3pow :3^(2*r)=3*n := by
    rw [h3n]
    exact hpow9.symm
  have hcertEq :
      u^(2*r)*A*P A r=3*n*S+D*certC A u r := by
    calc
      u^(2*r)*A*P A r =
          3^(2*r)*geomSum u (2*r)+(A*u+3)*certC A u r := hcert
      _ =3*n*S+D*certC A u r := by rw [h3pow,hAU]; rfl

  have hParentPos :0<16*A*P A r-C := by
    rw [hParentDiff]
    positivity
  have hBigPos :0<u^(2*r)*(16*A*P A r-C) :=
    Nat.mul_pos (by positivity) hParentPos
  have hZle :Z≤D*certC A u r := by
    nlinarith [hcertEq,hZeq,hUform,hBigPos]
  have hBigEq :
      u^(2*r)*(16*A*P A r-C)=16*(D*certC A u r-Z) := by
    calc
      u^(2*r)*(16*A*P A r-C)
          =16*(u^(2*r)*A*P A r)-C*u^(2*r) := by
            rw [Nat.mul_sub_left_distrib]
            ring
      _ =16*(3*n*S+D*certC A u r)-16*(C*U) := by
            rw [hcertEq,hUform]
            ring
      _ =16*(D*certC A u r-Z) := by
            have hsub :D*certC A u r-Z+Z=D*certC A u r :=
              Nat.sub_add_cancel hZle
            omega
  have hDdiv16 :D∣16*(D*certC A u r-Z) := by
    rw [hBigEq] at hDdivBig
    exact hDdivBig
  have hDdivDiff :D∣D*certC A u r-Z := by
    apply hDcop16.dvd_of_dvd_mul_right
    simpa [Nat.mul_comm] using hDdiv16
  have hDdivCert :D∣D*certC A u r :=
    ⟨certC A u r,rfl⟩
  have hDdivZ' := Nat.dvd_sub hDdivCert hDdivDiff
  have hsubZ :D*certC A u r-(D*certC A u r-Z)=Z := by omega
  rw [hsubZ] at hDdivZ'
  rcases hDdivZ' with ⟨z,hz⟩

  have hZlt :Z<C*U := by omega
  have hBz :2^(a+s)*z<C*U := by
    calc
      2^(a+s)*z ≤D*z := by
        apply Nat.mul_le_mul_right
        dsimp [D]
        omega
      _ =Z := hz.symm
      _ <C*U := hZlt
  have hExp :d+8+E≤a+s+m+s-6 := by
    dsimp [E]
    nlinarith [hupper2,hmLower]
  have hCUbound :C*U<2^(d+8+E) := by
    calc
      C*U<2^(d+8)*U :=
        Nat.mul_lt_mul_of_pos_right hCpow (by positivity)
      _ =2^(d+8)*2^E := by rfl
      _ =2^(d+8+E) := by rw [← Nat.pow_add]; ring
  have hBz' :2^(a+s)*z<2^(a+s+m+s-6) :=
    lt_of_lt_of_le (lt_trans hBz hCUbound)
      (pow_two_mono (d+8+E) (a+s+m+s-6) hExp)
  have hpowTarget :
      2^(a+s+m+s-6)=2^(a+s)*(M*2^(s-6)) := by
    dsimp [M]
    have he :a+s+m+s-6=(a+s)+(m+s-6) := by omega
    rw [he,Nat.pow_add]
    have he' :m+s-6=m+(s-6) := by omega
    rw [he',Nat.pow_add]
  rw [hpowTarget] at hBz'
  have hzBound :z<M*2^(s-6) :=
    Nat.lt_of_mul_lt_mul_left hBz'

  have h8n :8*n<2^c := by
    have hsmall :8*n<2^(d+3) := by
      have h := Nat.mul_lt_mul_of_pos_left hnlt (by decide :0<8)
      calc
        8*n<8*2^d := h
        _=2^d*8 := by ring
        _=2^(d+3) := by
          rw [Nat.pow_add]
          norm_num
    exact lt_of_lt_of_le hsmall (pow_two_mono (d+3) c (by omega))
  have h4nR :4*n*R<M := by
    calc
      4*n*R <4*n*(2*u^L) :=
        Nat.mul_lt_mul_of_pos_left hRlt (by positivity)
      _ =u^L*(8*n) := by ring
      _ <u^L*2^c := Nat.mul_lt_mul_of_pos_left h8n (by positivity)
      _ =M := by rw [hMform]; ring

  have hUquot :U=M*qU := by
    dsimp [U,M,qU]
    rw [← Nat.pow_add]
    congr 1
    omega
  have hSform :S=R+M*Q := by
    rw [hSsplit,hULform]
    dsimp [Q]
    ring
  have hEq :
      D*z+3*n*R+M*(3*n*Q)=C*(M*qU) := by
    have h := hZeq
    rw [hz,hSform,hUquot] at h
    nlinarith [h]
  have hDform :D=M*2^lam+3 := by
    dsimp [D,M,lam]
    rw [← Nat.pow_add]
    congr 1
    omega
  have hMpos :0<M := by dsimp [M]; positivity
  have hknDiv :M∣z+n*R := by
    have hdivCU :M∣C*(M*qU) := by
      refine ⟨C*qU, ?_⟩
      ring
    have hdivTail :M∣M*(3*n*Q) :=
      ⟨3*n*Q,rfl⟩
    have hdivCore :M∣D*z+3*n*R := by
      have h := Nat.dvd_sub hdivCU hdivTail
      rw [hEq,Nat.add_sub_cancel_right] at h
      exact h
    have hdivMterm :M∣M*(2^lam*z) :=
      ⟨2^lam*z,rfl⟩
    have hdiv3 :M∣3*(z+n*R) := by
      have h := Nat.dvd_sub hdivCore hdivMterm
      have hEq' :D*z+3*n*R=M*(2^lam*z)+3*(z+n*R) := by
        rw [hDform]
        ring
      rw [hEq',Nat.add_sub_cancel_left] at h
      exact h
    have hdivPow :2^m∣3*(z+n*R) := by
      simpa [M] using hdiv3
    have hdivPow' := pow_two_dvd_three_mul m (z+n*R) hdivPow
    simpa [M] using hdivPow'

  rcases hknDiv with ⟨k,hk⟩
  have hZpos' :0<Z := by omega
  have hzpos :0<z := by rw [hz] at hZpos'; omega
  have hkpos :0<k := by omega
  have hXpos :1≤2^(s-6) := by positivity
  have hknlt :z+n*R<M*2^(s-5) := by
    calc
      z+n*R <M*2^(s-6)+M := Nat.add_lt_add hzBound hnRlt
      _ ≤M*2^(s-6)+M*2^(s-6) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left M hXpos) _
      _ =M*2^(s-5) := by
        rw [show s-5=(s-6)+1 by omega,Nat.pow_succ]
        ring
  have hklt :k<2^(s-5) := by
    rw [hk] at hknlt
    exact Nat.lt_of_mul_lt_mul_left hknlt

  by_cases hdeep :m+s≤E
  · have hEm :s≤E-m := by omega
    have hUfactor' :qU=u*2^(E-m-s) := by
      dsimp [qU,u]
      calc
        2^(E-m)=2^(s+(E-m-s)) := by congr 1; omega
        _=2^s*2^(E-m-s) := by rw [Nat.pow_add]
    have hNpos :1≤2*r-(L+1) := by omega
    have hRfactor :R=1+u*geomSum u L := by
      dsimp [R]
      have h := geomSum_add u 1 L
      simpa [geomSum] using h
    have hGfactor :
        G=1+u*geomSum u (2*r-(L+1)-1) := by
      dsimp [G]
      have hN :2*r-(L+1)=1+(2*r-(L+1)-1) := by omega
      rw [hN]
      have h := geomSum_add u 1 (2*r-(L+1)-1)
      simpa [geomSum] using h
    have hkeyMul :
        M*(3*k+M*2^lam*k+3*n*Q)=
          M*(C*qU+2^lam*n*R) := by
      have hEqD :D*z+D*n*R=D*M*k := by
        calc
          D*z+D*n*R=D*(z+n*R) := by ring
          _ =D*(M*k) := by rw [hk]
          _ =D*M*k := by ring
      nlinarith [hEq,hEqD,hDform]
    have hkey :
        3*k+M*2^lam*k+3*n*Q=C*qU+2^lam*n*R :=
      Nat.mul_left_cancel hMpos hkeyMul
    have hkeyExpanded :
        (3*k+3*n*2^(s-c)) +
          u*(2^(m-s)*2^lam*k+
            3*n*2^(s-c)*geomSum u (2*r-(L+1)-1)) =
        (2^lam*n) +
          u*(C*2^(E-m-s)+2^lam*n*geomSum u L) := by
      rw [hMfactor,hUfactor',hRfactor,hGfactor] at hkey
      dsimp [Q] at hkey
      nlinarith [hkey]
    have hmod :
        (3*k+3*n*2^(s-c))%u=(2^lam*n)%u := by
      have h := congrArg (fun x => x%u) hkeyExpanded
      simpa [Nat.add_mod,Nat.mul_mod] using h
    have hoddSmall :n*2^(s-c)<2^(s-3) := by
      calc
        n*2^(s-c)<2^d*2^(s-c) :=
          Nat.mul_lt_mul_of_pos_right hnlt (by positivity)
        _ =2^(d+s-c) := by rw [← Nat.pow_add]; ring
        _ ≤2^(s-3) := pow_two_mono (d+s-c) (s-3) (by omega)
    have hpow1 :2^s=32*2^(s-5) := by
      calc
        2^s=2^((s-5)+5) := by congr 1; omega
        _=2^(s-5)*2^5 := by rw [Nat.pow_add]
        _=32*2^(s-5) := by
          rw [show 2^5=32 by norm_num, Nat.mul_comm]
    have hpow2 :2^(s-3)=4*2^(s-5) := by
      calc
        2^(s-3)=2^((s-5)+2) := by congr 1; omega
        _=2^(s-5)*2^2 := by rw [Nat.pow_add]
        _=4*2^(s-5) := by
          rw [show 2^2=4 by norm_num, Nat.mul_comm]
    have hAmodlt :3*k+3*n*2^(s-c)<u := by
      dsimp [u]
      nlinarith [hklt,hoddSmall,hpow1,hpow2]
    have hBmodlt :2^lam*n<u := by
      have hexp :lam+d<s := by omega
      have hbound :2^lam*n<2^(lam+d) := by
        calc
          2^lam*n<2^lam*2^d :=
            Nat.mul_lt_mul_of_pos_left hnlt (by positivity)
          _ =2^(lam+d) := by rw [← Nat.pow_add]
      have hp := pow_two_mono (lam+d) s (by omega)
      dsimp [u]
      exact lt_of_lt_of_le hbound hp
    have hAB :
        3*k+3*n*2^(s-c)=2^lam*n :=
      eq_of_mod_eq_small u (3*k+3*n*2^(s-c)) (2^lam*n)
        (2^(m-s)*2^lam*k+
          3*n*2^(s-c)*geomSum u (2*r-(L+1)-1))
        (C*2^(E-m-s)+2^lam*n*geomSum u L)
        hkeyExpanded hAmodlt hBmodlt
    have hdivB :n∣2^lam*n := ⟨2^lam,rfl⟩
    have hdivA :n∣3*n*2^(s-c) :=
      ⟨3*2^(s-c),by ring⟩
    have hdiv3k' := Nat.dvd_sub hdivB hdivA
    have hsub :2^lam*n-3*n*2^(s-c)=3*k := by omega
    rw [hsub] at hdiv3k'
    let p := 3^(2*r-2)
    have hn :n=3*p := by
      dsimp [n,p]
      rw [show 2*r-1=(2*r-2)+1 by omega,Nat.pow_succ]
      ring
    rcases hdiv3k' with ⟨v,hv⟩
    have hv' :3*k=3*(p*v) := by
      calc
        3*k=n*v := hv
        _ =(3*p)*v := by rw [hn]
        _ =3*(p*v) := by ring
    have hkEq :k=p*v :=
      Nat.mul_left_cancel (by decide :0<3) hv'
    have hpK :p∣k := ⟨v,hkEq⟩
    have hpN :p∣n := by
      rw [hn]
      exact ⟨3,rfl⟩
    have hpMK :p∣M*k := by
      refine ⟨M*v, ?_⟩
      rw [hkEq]
      ring
    have hpNR :p∣n*R := by
      rcases hpN with ⟨t,ht⟩
      exact ⟨t*R,by rw [ht]; ring⟩
    have hpZ' := Nat.dvd_sub hpMK hpNR
    have hZdiff :M*k-n*R=z := by omega
    rw [hZdiff] at hpZ'
    have hpZ :p∣z := hpZ'

    have hCdecomp :C=165*n+5*(22*s-10) := by
      omega
    have hpDz :p∣D*z := by
      rcases hpZ with ⟨v,hv⟩
      exact ⟨D*v,by rw [hv]; ring⟩
    have hp3nS :p∣3*n*S := by
      rcases hpN with ⟨t,ht⟩
      exact ⟨3*t*S,by rw [ht]; ring⟩
    have hCUm :D*z+3*n*S=C*U := by
      rw [hz]
      exact hZeq
    have hpCU :p∣C*U := by
      have h := Nat.dvd_add hpDz hp3nS
      rw [hCUm] at h
      exact h
    have hpCop2 :p.Coprime 2 :=
      Nat.Coprime.pow_left (2*r-2) (by decide :Nat.Coprime 3 2)
    have hpCopU :p.Coprime U := by
      dsimp [U]
      exact Nat.Coprime.pow_right E hpCop2
    have hpC :p∣C := by
      apply hpCopU.dvd_of_dvd_mul_right
      simpa [Nat.mul_comm] using hpCU
    have hp165n :p∣165*n := by
      refine ⟨495, ?_⟩
      rw [hn]
      ring
    have hp5x' := Nat.dvd_sub hpC hp165n
    rw [hCdecomp,Nat.add_sub_cancel_left] at hp5x'
    have hpCop5 :p.Coprime 5 :=
      Nat.Coprime.pow_left (2*r-2) (by decide :Nat.Coprime 3 5)
    have hpX :p∣22*s-10 := by
      apply hpCop5.dvd_of_dvd_mul_right
      simpa [Nat.mul_comm] using hp5x'

    have hmul97 :97*s≤(2*r-3)*s :=
      Nat.mul_le_mul_right s hcoef97
    have h97slt' :97*s<3*n := lt_of_le_of_lt hmul97 hstrict
    have h22bound :22*s<3*p := by
      have hmul :22*(97*s)<22*(3*n) :=
        Nat.mul_lt_mul_of_pos_left h97slt' (by decide :0<22)
      rw [hn] at hmul
      nlinarith
    have hxpos :0<22*s-10 := by omega
    have hxlt :22*s-10<3*p := by omega
    rcases hpX with ⟨t,ht⟩
    have htpos :0<t := by nlinarith [hxpos,ht]
    have htlt :t<3 := by
      have hlt' :p*t<3*p := by
        rw [ht] at hxlt
        exact hxlt
      have hpPos :0<p := by dsimp [p]; positivity
      nlinarith [hlt',hpPos]
    have htcases :t=1∨t=2 := by omega
    have hxmod :(22*s-10)%22=12 := by omega
    have hxmod' :(p*t)%22=12 := by simpa [ht] using hxmod
    have hpmodCases :
        p%22=1 ∨ p%22=3 ∨ p%22=9 ∨ p%22=5 ∨ p%22=15 := by
      dsimp [p]
      exact three_pow_mod22 (2*r-2)
    have hpmodnot :p%22≠12 ∧ (p%22*2)%22≠12 := by
      rcases hpmodCases with h|h|h|h|h <;> norm_num [h]
    rcases htcases with ht1|ht2
    · have hbad :p%22=12 := by
        simpa [ht1,Nat.mul_mod] using hxmod'
      exact hpmodnot.1 hbad
    · have hbad :(p%22*2)%22=12 := by
        simpa [ht2,Nat.mul_mod] using hxmod'
      exact hpmodnot.2 hbad
  · have hEle :E≤m+s := by omega
    have hExp2 :d+8+E≤a-2+m+s := by omega
    have hCUbound2 :C*U<2^(d+8+E) := by
      calc
        C*U<2^(d+8)*U :=
          Nat.mul_lt_mul_of_pos_right hCpow (by positivity)
        _ =2^(d+8)*2^E := by rfl
        _ =2^(d+8+E) := by rw [← Nat.pow_add]; ring
    have hBzSmall :2^(a+s)*z<2^(a-2+m+s) := by
      have hpow := pow_two_mono (d+8+E) (a-2+m+s) hExp2
      exact lt_of_lt_of_le (lt_trans hBz hCUbound2) hpow
    have hpowFactor :2^(a-2+m+s)=2^(a+s)*2^(m-2) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hzSmall :z<2^(m-2) := by
      rw [hpowFactor] at hBzSmall
      exact Nat.lt_of_mul_lt_mul_left hBzSmall
    have h4z :4*z<M := by
      dsimp [M]
      have hm4 :m=(m-2)+2 := by omega
      rw [hm4,Nat.pow_add]
      norm_num
      nlinarith [hzSmall]
    have h4sum :4*(z+n*R)<2*M := by nlinarith [h4z,h4nR]
    have h2sum :2*(z+n*R)<M := by omega
    rw [hk] at h2sum
    have hMk :M≤M*k := Nat.mul_le_mul_left M (by omega :1≤k)
    omega

#print axioms no_second_digit_wide_band_parent

end BB6.Agent46.SecondDigitWideBand
