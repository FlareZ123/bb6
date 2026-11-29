import BB429ThirdCycle

namespace BB429.CoarseExit
set_option maxHeartbeats 12000000

private theorem linear16 (s : Nat) (hs : 4≤s) : 744*(s:Int)+1128≤16^s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h : 4≤s
    · have hh := ih h
      rw [Int.pow_succ,Int.natCast_succ]
      omega
    · have he : s=3 := by omega
      subst s
      decide

private theorem pow4000 (s : Nat) : (4000:Int)^s≤4096^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Int.pow_succ,Int.pow_succ]
    have hp : 0≤(4096:Int)^s := Int.pow_nonneg (by decide)
    omega

private theorem pow10_large (s : Nat) (hs : 6≤s) : (187540:Int)≤10^s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h : 6≤s
    · have hh := ih h
      rw [Int.pow_succ]
      omega
    · have he : s=5 := by omega
      subst s
      decide

private theorem linear16_weak (s : Nat) : 16*(s:Int)≤16^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Int.pow_succ,Int.natCast_succ]
    have hp : 0<(16:Int)^s := Int.pow_pos (by decide)
    omega

/-- Uniform third-cycle scalar budget for m=4s+t, s>=6. Both endpoint
    deviations can be as large as 16^s. -/
theorem third_large_budget (u0 d s t : Nat) (z : Int)
    (hs : 6≤s) (ht : t<4) (hd : d≤16^s) (hz : 0≤z) (hzhi : z≤(16:Int)^s)
    (hV : Vc (u0,u0+12+d)=216*(16:Int)^(s+(3*s+t))+z) :
    let j := 3*s+t
    let n := 2*(s+j)+8
    let x := 2*(z/3)-6+48*(j:Int)
    let y := z+72*(j:Int)
    16*(d*16^j)+21≤3*u0+d+24*j ∧
    0≤x ∧ 153<y ∧ 360≤216*(16:Int)^(s+j)+y ∧
    3*cap (budget x y (lowL s)) (lowL s)+39<(16:Int)^j ∧
    (4:Int)^n>lowR s*(16:Int)^j+y+42*(lowL s+n)+72 := by
  let j := 3*s+t
  let n := 2*(s+j)+8
  let x := 2*(z/3)-6+48*(j:Int)
  let y := z+72*(j:Int)
  change 16*(d*16^j)+21≤3*u0+d+24*j ∧ 0≤x ∧ 153<y ∧
    360≤216*(16:Int)^(s+j)+y ∧
    3*cap (budget x y (lowL s)) (lowL s)+39<(16:Int)^j ∧
    (4:Int)^n>lowR s*(16:Int)^j+y+42*(lowL s+n)+72
  let X : Int := 16^(s+j)
  have hX : X=(16:Int)^s*16^j := Int.pow_add ..
  have hXp : 0<X := Int.pow_pos (by decide)
  have hD : (d:Int)*16^j≤X := by
    rw [hX]
    exact Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (Int.pow_nonneg (by decide))
  have hv : 9*(u0:Int)+36+3*(d:Int)=216*X+z := by
    simp [Vc] at hV
    push_cast at hV
    dsimp [X,j] at *
    omega
  have hj : 18≤j := by dsimp [j]; omega
  have hguard : 16*(d*16^j)+21≤3*u0+d+24*j := by
    have h : (16:Int)*((d:Int)*16^j)+21≤3*(u0:Int)+d+24*(j:Int) := by omega
    exact_mod_cast h
  have hxy : 0≤x ∧ 153<y := by dsimp [x,y]; omega
  have hRank : 360≤216*X+y := by dsimp [y]; omega
  have hbudget : budget x y (lowL s)≤4*(16:Int)^s := by
    have hl := linear16 s (by omega)
    simp [budget,x,y,lowL,j]
    push_cast
    omega
  have h5 : (5:Int)^lowL s=15625*25^s := by
    dsimp [lowL]
    rw [Int.pow_add,Int.pow_mul]
    change (25:Int)^s*15625=15625*25^s
    exact Int.mul_comm ..
  have h25 : 0<(25:Int)^s := Int.pow_pos (by decide)
  have h400 : 0<(400:Int)^s := Int.pow_pos (by decide)
  have hcap : 3*cap (budget x y (lowL s)) (lowL s)+39≤187500*(400:Int)^s+39 := by
    rw [cap_eq,h5]
    have h400eq : (400:Int)^s=25^s*16^s := by rw [←Int.mul_pow]; rfl
    rw [h400eq]
    have hm := Int.mul_le_mul_of_nonneg_left hbudget (show 0≤(25:Int)^s by omega)
    grind +ring
  have hbig : 187500*(400:Int)^s+39<(4096:Int)^s := by
    have h := Int.mul_le_mul_of_nonneg_right (pow10_large s hs) (show 0≤(400:Int)^s by omega)
    rw [←Int.mul_pow] at h
    change (187540:Int)*400^s≤4000^s at h
    have hh := pow4000 s
    omega
  have hjpow : (4096:Int)^s≤16^j := by
    dsimp [j]; rw [Int.pow_add,Int.pow_mul]
    change (4096:Int)^s≤4096^s*16^t
    have hp : 1≤(16:Int)^t := Int.pow_pos (by decide)
    have hh := Int.mul_le_mul_of_nonneg_left hp (Int.pow_nonneg (m:=s) (by decide : (0:Int)≤4096))
    simpa using hh
  have hPow : (4:Int)^n=65536*X := by
    dsimp [n,X]; rw [Int.pow_add,Int.pow_mul]
    change (16:Int)^(s+j)*65536=65536*16^(s+j)
    exact Int.mul_comm ..
  have hRankScale : 16*((s:Int)+(j:Int))≤X := by
    have h := linear16_weak (s+j)
    simpa [X] using h
  have hzX : z≤X := by
    rw [hX]
    have h := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤16^j from Int.pow_pos (by decide)) (show (0:Int)≤16^s from Int.pow_nonneg (by decide))
    omega
  have hRP : lowR s*(16:Int)^j=216*X := by unfold lowR; rw [hX]; grind +ring
  refine ⟨hguard,hxy.1,hxy.2,hRank,by omega,?_⟩
  rw [hPow,hRP]
  simp [lowL,n,y]
  push_cast
  omega

/-- Uniform actual accelerator return at every sufficiently separated
    double endpoint, provided the third Cantor resonance is absent.
    No extra guard, separation or evacuation hypotheses remain. -/
theorem double_endpoint_large_return (u0 d s t : Nat) (z : Int)
    (hs : 6≤s) (ht : t<4) (hd : 6≤d) (hd8 : d%8=0)
    (hphase : (u0+1)%4=d%4) (hdhi : d≤16^s)
    (hz : 0≤z) (hzhi : z≤(16:Int)^s)
    (hV : Vc (u0,u0+12+d)=216*(16:Int)^(s+(3*s+t))+z)
    (hres : ∀ e : Nat → Bool, (d:Int)≠72+216*word4 e (2*s)) :
    ∃ k p, 0<k ∧ k≤8*(4*s+t)+28 ∧ run k (u0,u0+12+d)=some p ∧ isSection p := by
  obtain ⟨hg,hx,hy,hr,hsep,hbound⟩ := third_large_budget u0 d s t z hs ht hdhi hz hzhi hV
  let j := 3*s+t
  let n := 2*(s+j)+8
  obtain ⟨k,p,hk,hkn,hrun,hp⟩ := double_endpoint_return u0 d s j n z hd hd8 hphase hV
    hg hx hy (by simpa [j, add_assoc] using hr) hsep hbound hres
  exact ⟨k,p,hk,by dsimp [j,n,lowL] at hkn; omega,hrun,hp⟩

#print axioms third_large_budget
#print axioms double_endpoint_large_return
end BB429.CoarseExit
