import BB429ResonanceParitySource

namespace BB429.CoarseExit
set_option maxHeartbeats 40000000
set_option maxRecDepth 20000

private theorem parity_pow_exp (b a c : Nat) (hb : 0<b) (h : a≤c) :
    (b:Int)^a≤(b:Int)^c := by
  exact_mod_cast Nat.pow_le_pow_right hb h

private theorem parity_pow_base (a b n : Nat) (h : a≤b) :
    (a:Int)^n≤(b:Int)^n := by
  exact_mod_cast Nat.pow_le_pow_left h n

private theorem parity_linear_pow2 (q : Nat) : (q:Int)+1≤(2:Int)^q := by
  induction q with
  | zero => decide
  | succ q ih => rw [Int.pow_succ,Int.natCast_succ]; omega

/-- Uniform explicit scale regime. If q=floor(m/4) is at least 8(s+1),
    both separated bursts fit and the initial low-cycle error is small
    enough for the second burst. All inequalities are analytic. -/
theorem parity_large_budgets (s q t d : Nat) (hq : 8*(s+1)≤q) (ht : t<4) (hd : d≤16^s) :
    let j := 4*q+t-s
    let j2 := 3*q+t
    2≤j ∧ j+s=j2+q ∧
    3*cap (budget (lowX d j) (lowY d j) (lowL s)) (lowL s)+39<(16:Int)^j ∧
    2*cap (budget (lowX d j) (lowY d j) (lowL s)) (lowL s)+27≤108*(16:Int)^q ∧
    3*cap (budget 0 (lowY d j+84*(s:Int)+33+9*((4*j2+1:Nat):Int)) (2*q+5)) (2*q+5)+39<(2:Int)^(4*j2+1) := by
  let j := 4*q+t-s
  let j2 := 3*q+t
  let B1 := budget (lowX d j) (lowY d j) (lowL s)
  let B2 := budget 0 (lowY d j+84*(s:Int)+33+9*((4*j2+1:Nat):Int)) (2*q+5)
  let T : Int := 2048*(16:Int)^s*((q:Int)+1)
  have hj : 2≤j := by dsimp [j]; omega
  have hm : j+s=j2+q := by dsimp [j,j2]; omega
  have hjq : q+1≤j := by dsimp [j]; omega
  have hd' : (d:Int)≤(16:Int)^s := by exact_mod_cast hd
  have h16 : (1:Int)≤(16:Int)^s := by have h := Int.pow_pos (m:=s) (show (0:Int)<16 by decide); omega
  have hQ : (1:Int)≤(q:Int)+1 := by omega
  have h16Q := Int.mul_le_mul_of_nonneg_left hQ (show 0≤(16:Int)^s by omega)
  have hQ16 := Int.mul_le_mul_of_nonneg_right h16 (show 0≤(q:Int)+1 by omega)
  simp only [Int.mul_one,Int.one_mul] at h16Q hQ16
  have hB1 : B1≤T := by
    have h : B1≤8*(16:Int)^s+768*(q:Int)+1152 := by
      simp [B1,budget,lowX,lowY,lowL,j]
      omega
    dsimp [T]
    rw [Int.mul_assoc]
    omega
  have hB2 : B2≤T := by
    have h : B2≤6*(16:Int)^s+1128*(q:Int)+1224 := by
      simp [B2,budget,lowY,j,j2]
      omega
    dsimp [T]
    rw [Int.mul_assoc]
    omega
  have hB10 : 0≤B1 := by simp [B1,budget,lowX,lowY,lowL]; omega
  have hcap1 : cap B1 (lowL s)≤32000000*(400:Int)^s*((q:Int)+1) := by
    rw [cap_eq]
    have h5 : (5:Int)^(lowL s)=15625*(25:Int)^s := by
      unfold lowL
      rw [Int.pow_add,Int.pow_mul]
      change (25:Int)^s*15625=15625*(25:Int)^s
      exact Int.mul_comm ..
    rw [h5]
    have h := Int.mul_le_mul_of_nonneg_left hB1 (show 0≤(15625:Int)*25^s from Int.mul_nonneg (by decide) (Int.pow_nonneg (by decide)))
    calc
      15625*25^s*B1 ≤ 15625*25^s*T := h
      _ = 32000000*(400:Int)^s*((q:Int)+1) := by
        dsimp [T]
        rw [show (400:Int)=25*16 by decide,Int.mul_pow]
        grind +ring
  have hcap10 : 0≤cap B1 (lowL s) := by rw [cap_eq]; exact Int.mul_nonneg (Int.pow_nonneg (by decide)) hB10
  have hpow400 : (400:Int)^s≤(512:Int)^s := by exact parity_pow_base 400 512 s (by decide)
  have hpow2 := parity_linear_pow2 q
  have hprod1 : (400:Int)^s*((q:Int)+1)≤(512:Int)^s*2^q :=
    Int.mul_le_mul hpow400 hpow2 (by omega) (Int.pow_nonneg (by decide))
  have hprod1pos : 1≤(512:Int)^s*2^q := by
    have h := Int.mul_pos (Int.pow_pos (m:=s) (show (0:Int)<512 by decide)) (Int.pow_pos (m:=q) (show (0:Int)<2 by decide))
    omega
  have hcap1' : 3*cap B1 (lowL s)+39≤(2:Int)^27*(512:Int)^s*2^q := by
    have h := Int.mul_le_mul_of_nonneg_left hprod1 (show (0:Int)≤32000000 by decide)
    have h1 : 32000000*(400:Int)^s*((q:Int)+1)=32000000*((400:Int)^s*((q:Int)+1)) := by grind +ring
    rw [h1] at hcap1
    rw [show (2:Int)^27=134217728 by decide,Int.mul_assoc]
    omega
  have hp1 : (2:Int)^27*(512:Int)^s*2^q≤8*(16:Int)^q := by
    have h := parity_pow_exp 2 (27+9*s+q) (4*q+3) (by decide) (by omega)
    have h1 : (2:Int)^(27+9*s+q)=(2:Int)^27*(512:Int)^s*2^q := by
      rw [Int.pow_add,Int.pow_add,Int.pow_mul]
      rfl
    have h2 : (2:Int)^(4*q+3)=8*(16:Int)^q := by
      rw [Int.pow_add,Int.pow_mul]
      change (16:Int)^q*8=8*(16:Int)^q
      exact Int.mul_comm ..
    change (2:Int)^(27+9*s+q)≤(2:Int)^(4*q+3) at h
    rw [h1,h2] at h
    exact h
  have hj16 := parity_pow_exp 16 (q+1) j (by decide) hjq
  change (16:Int)^(q+1)≤(16:Int)^j at hj16
  rw [Int.pow_succ] at hj16
  have h16q : 0<(16:Int)^q := Int.pow_pos (by decide)
  have hfirst : 3*cap B1 (lowL s)+39<(16:Int)^j := by omega
  have hu2 : 2*cap B1 (lowL s)+27≤108*(16:Int)^q := by omega
  have hprod2 : (16:Int)^s*((q:Int)+1)≤(16:Int)^s*2^q :=
    Int.mul_le_mul_of_nonneg_left hpow2 (Int.pow_nonneg (by decide))
  have hprod2pos : 1≤(16:Int)^s*2^q := by
    have h := Int.mul_pos (Int.pow_pos (m:=s) (show (0:Int)<16 by decide)) (Int.pow_pos (m:=q) (show (0:Int)<2 by decide))
    omega
  have h2small : 9375*B2+39≤(2:Int)^25*(16:Int)^s*2^q := by
    have h := Int.mul_le_mul_of_nonneg_left hprod2 (show (0:Int)≤2048 by decide)
    dsimp [T] at hB2
    rw [Int.mul_assoc] at hB2
    rw [show (2:Int)^25=33554432 by decide,Int.mul_assoc]
    omega
  have hp2 : (2:Int)^25*(16:Int)^s*2^q≤(128:Int)^q := by
    have h := parity_pow_exp 2 (25+4*s+q) (7*q) (by decide) (by omega)
    change (2:Int)^(25+4*s+q)≤(2:Int)^(7*q) at h
    rw [Int.pow_add,Int.pow_add,Int.pow_mul,Int.pow_mul] at h
    exact h
  have h25 : 1≤(25:Int)^q := by have h := Int.pow_pos (m:=q) (show (0:Int)<25 by decide); omega
  have h2 := Int.mul_le_mul_of_nonneg_right (show 9375*B2+39≤(128:Int)^q by omega) (show 0≤(25:Int)^q by omega)
  have hcap2 : 3*cap B2 (2*q+5)+39≤(128:Int)^q*25^q := by
    rw [cap_eq]
    have h5 : (5:Int)^(2*q+5)=3125*(25:Int)^q := by
      rw [Int.pow_add,Int.pow_mul]
      change (25:Int)^q*3125=3125*(25:Int)^q
      exact Int.mul_comm ..
    rw [h5]
    have hgoal : 3*(3125*25^q*B2)=9375*(B2*25^q) := by grind +ring
    have hdistr : (9375*B2+39)*25^q=9375*(B2*25^q)+39*25^q := by grind +ring
    rw [hdistr] at h2
    rw [hgoal]
    omega
  have hp3 : (128:Int)^q*25^q≤(16:Int)^j2 := by
    rw [←Int.mul_pow]
    have h := parity_pow_base 3200 4096 q (by decide)
    have h' := parity_pow_exp 16 (3*q) j2 (by decide) (by dsimp [j2]; omega)
    rw [Int.pow_mul] at h'
    change (4096:Int)^q≤16^j2 at h'
    exact Int.le_trans h h'
  have hsecond : 3*cap B2 (2*q+5)+39<(2:Int)^(4*j2+1) := by
    rw [Int.pow_add,Int.pow_mul]
    change 3*cap B2 (2*q+5)+39<(16:Int)^j2*2
    have hp : 0<(16:Int)^j2 := Int.pow_pos (by decide)
    omega
  exact ⟨hj,hm,hfirst,hu2,hsecond⟩

/-- The low-phase witness exists uniformly when d is below its scale. -/
theorem prepared_parity_cycle_data (s j d : Nat) (hd : d≤16^s) :
    ∃ u : Nat, 3*(24*16^(j+s)-3)+d+24*j=3*u+d*16^j ∧
      5*(d*16^j)+7≤u := by
  let X := 16^(j+s)
  let D := d*16^j
  let C := 3*(24*X-3)+d+24*j
  have hX : 1≤X := Nat.pow_pos (by decide)
  have hD : D≤X := by
    have h := Nat.mul_le_mul_right (16^j) hd
    dsimp [D,X]
    rw [Nat.pow_add,Nat.mul_comm (16^j)]
    exact h
  have hmod16 : 16^j%3=1 := by rw [Nat.pow_mod]; simp
  have hmodD : D%3=d%3 := by dsimp [D]; rw [Nat.mul_mod,hmod16]; simp
  have hmodC : C%3=d%3 := by dsimp [C]; omega
  have hCD : D≤C := by dsimp [C]; omega
  have hmod : (C-D)%3=0 := by omega
  let u := (C-D)/3
  have heq : 3*u+D=C := by
    have h := Nat.mod_add_div (C-D) 3
    dsimp [u]
    omega
  have hguard : 5*D+7≤u := by dsimp [C] at heq; omega
  exact ⟨u,heq.symm,hguard⟩

/-- Explicit unbounded-deviation theorem. The only excluded Cantor words
    have an odd sum of the digits in even powers of four. The threshold is
    linear in the digit length, and the return bound is linear in m. -/
theorem prepared_large_except_odd_digits (s m d : Nat)
    (hm : 32*(s+1)≤m) (hd : 6≤d) (hp : d%4=2) (hdsmall : d≤16^s)
    (hgood : (∀ e : Nat → Bool, (d:Int)≠18+216*word4 e (2*s)) ∨
      lowDigitSum (((d:Int)-18)/216) s%2=0) :
    ∃ k t, 0<k ∧ k≤12*m+31 ∧ run k (prepared m d)=some t ∧ isSection t := by
  let q := m/4
  let t := m%4
  let j := 4*q+t-s
  let j2 := 3*q+t
  have hq : 8*(s+1)≤q := by dsimp [q]; omega
  have ht : t<4 := by dsimp [t]; omega
  have hjs : j+s=m := by dsimp [j,q,t]; omega
  obtain ⟨hj,hrel,hsep,hU2,hsep2⟩ := parity_large_budgets s q t d hq ht hdsmall
  obtain ⟨u,hc,hg⟩ := prepared_parity_cycle_data s j d hdsmall
  by_cases hres : ∃ e : Nat → Bool, (d:Int)=18+216*word4 e (2*s)
  · obtain ⟨e,he⟩ := hres
    have hp8 : d%8=2 := by omega
    have hpar : lowDigitSum (((d:Int)-18)/216) s%2=0 := by
      rcases hgood with h|h
      · exact False.elim (h e he)
      · exact h
    have h := prepared_parity_return s j d u q j2 hd hp8 hpar hj hdsmall hrel.symm hc hg hsep hU2 hsep2
    simpa only [hjs] using h
  · have hn : ∀ e : Nat → Bool, (d:Int)≠18+216*word4 e (2*s) := fun e he => hres ⟨e,he⟩
    have h := prepared_nonresonant s j d u hd hp hn hj hdsmall hc hg hsep
    simpa only [hjs] using h

#print axioms parity_large_budgets
#print axioms prepared_parity_cycle_data
#print axioms prepared_large_except_odd_digits
end BB429.CoarseExit
