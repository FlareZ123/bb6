import BB429Resonance882

namespace BB429.CoarseExit

set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

/-- The previous modulo-nine condition is vacuous for the odd second burst:
    the coefficient is 12 modulo 24, incompatible with the final Cantor digit. -/
theorem d882_no_odd_second_resonance (m I : Nat) (e : Nat → Bool) :
    (1176:Int)*m+41916 ≠ 18+54*word4 e I := by
  exact exact_burst_mod24 _ I (by omega) e

private theorem d882_counter_nonneg (m : Nat) (hm : 3≤m) :
    368*m+13078 ≤ 72*16^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 3≤m
    · have hh := ih h
      rw [Nat.pow_succ]
      omega
    · have he : m=2 := by omega
      subst m
      decide

/-- All-scale reindexing of the known exact 13-move cancellation. -/
theorem d882_post_m_from
    (hpost : ∀ j : Nat, run (8*j+28) (prepared (j+3) 882) =
      some (196*j+7571,294912*16^j-368*j-14182))
    (m : Nat) (hm : 3≤m) :
    run (8*m+4) (prepared m 882)=some (196*m+6983,72*16^m-368*m-13078) := by
  obtain ⟨j,rfl⟩ : ∃ j : Nat, m=j+3 := ⟨m-3,by omega⟩
  have h := hpost j
  have hp : 72*16^(j+3)=294912*16^j := by
    rw [Nat.pow_add,show 16^3=4096 by decide]
    omega
  rw [show 8*(j+3)+4=8*j+28 by omega]
  rw [h,hp]
  simp only [Prod.mk.injEq,Option.some.injEq]
  constructor <;> omega

/-- The odd second F burst is deliberately chosen at K=4j+1. It makes the
    second counter odd and the leading V coefficient exactly 27*4^(2s+1).
    The already-proved exact-burst return theorem then has no resonance. -/
theorem d882_second_return_from
    (hpost : ∀ m : Nat, 3≤m →
      run (8*m+4) (prepared m 882)=some (196*m+6983,72*16^m-368*m-13078))
    (hreturn : ∀ (p : State) (I : Nat) (a P y : Int),
      p.2%2=1 → 27≤y → Uc p=a*P → Vc p=(27*4^I)*P+y →
      3*cap (budget 0 y (I+4)) (I+4)+39<P →
      (∀ e : Nat → Bool, a≠18+54*word4 e I) →
      ∃ k t, 0<k ∧ k≤2*(I+4) ∧ run k p=some t ∧ isSection t)
    (s j : Nat) (hm : 3≤j+s)
    (hb : 2*((196*(j+s)+6986)*2^(4*j+1)-3)≤
      72*16^(j+s)+24*(j+s)+888+3*(4*j+1))
    (hsep : 3*cap (budget 0 (72*((j+s:Nat):Int)+2664+9*((4*j+1:Nat):Int)) (2*s+5)) (2*s+5)+39 < (2:Int)^(4*j+1)) :
    ∃ k t, 0<k ∧ k≤12*(j+s)+15 ∧ run k (prepared (j+s) 882)=some t ∧ isSection t := by
  let m := j+s
  let K := 4*j+1
  let I := 2*s+1
  let P := 2^K
  let u := (196*m+6986)*P-3
  let w := 72*16^m+24*m+888+3*K-2*u
  let a : Int := 1176*(m:Int)+41916
  let y : Int := 72*(m:Int)+2664+9*(K:Int)
  have hP : 1≤P := Nat.pow_pos (by decide)
  have hU : u+3=(196*m+6986)*P := by
    have h := Nat.le_mul_of_pos_right (196*m+6986) (by omega : 0<P)
    dsimp [u]; omega
  have hr : 2*u+w=72*16^m+24*m+888+3*K := by
    dsimp [w]
    dsimp [m,K,u,P] at *
    omega
  have hfirst := hpost m hm
  have hw := d882_counter_nonneg m hm
  have hburst : run K (196*m+6983,72*16^m-368*m-13078)=some (u,w) := by
    apply BB429.LowReturnBand.section_burst
    · simpa [P] using hU
    · omega
  have hp : w%2=1 := by
    dsimp [K] at hr
    omega
  have hUc : Uc (u,w)=a*(P:Int) := by
    have h := congrArg (fun z : Nat => (z:Int)) hU
    simp only [Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int] at h
    simp [Uc,a]
    grind +ring
  have hV : Vc (u,w)=(27*4^I)*(P:Int)+y := by
    have h := congrArg (fun z : Nat => (z:Int)) hr
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int] at h
    have hpow : (27:Int)*4^I*(P:Int)=216*16^m := by
      dsimp [I,P,K,m]
      push_cast
      rw [Int.pow_add (4:Int) (2*s) 1,Int.pow_mul,Int.pow_add (2:Int) (4*j) 1,Int.pow_mul,Int.pow_add]
      change 27*((16:Int)^s*4)*((16:Int)^j*2)=216*((16:Int)^j*(16:Int)^s)
      grind +ring
    rw [hpow]
    simp [Vc,y]
    omega
  have hsep' : 3*cap (budget 0 y (I+4)) (I+4)+39<(P:Int) := by
    dsimp [I,P,K,y,m]
    push_cast
    exact hsep
  obtain ⟨k,t,hk,hkn,ht,hs⟩ := hreturn (u,w) I a P y hp
    (by simp [y]; omega) hUc hV hsep' (d882_no_odd_second_resonance m I)
  refine ⟨8*m+4+K+k,t,by omega,by dsimp [m,K,I] at *; omega,?_,hs⟩
  rw [run_add,run_add,hfirst,Option.bind_some,hburst,Option.bind_some,ht]

private theorem d882_burst_growth (s : Nat) (hs : 4≤s) :
    4*(196*(4*s+3)+6986) ≤ 72*16^s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h : 4≤s
    · have hh := ih h
      rw [Nat.pow_succ]
      omega
    · have he : s=3 := by omega
      subst s
      decide

private theorem d882_sep_growth (s : Nat) (hs : 4≤s) :
    (9375:Int)*(1000*s+7000)+40≤128^s := by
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

private theorem d882_pow_compare (s : Nat) : (3200:Int)^s≤4096^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Int.pow_succ,Int.pow_succ]
    have hp : 0≤(4096:Int)^s := Int.pow_nonneg (by decide)
    omega

/-- Uniform large-scale budget discharge; no finite cutoff in m. -/
theorem d882_large_budgets (s t : Nat) (hs : 4≤s) (ht : t<4) :
    let j := 3*s+t
    2*((196*(j+s)+6986)*2^(4*j+1)-3)≤72*16^(j+s)+24*(j+s)+888+3*(4*j+1) ∧
    3*cap (budget 0 (72*((j+s:Nat):Int)+2664+9*((4*j+1:Nat):Int)) (2*s+5)) (2*s+5)+39<(2:Int)^(4*j+1) := by
  let j := 3*s+t
  have hX : 16^(j+s)=16^j*16^s := Nat.pow_add ..
  have hP : 2^(4*j+1)=16^j*2 := by rw [Nat.pow_add,Nat.pow_mul]
  have hbound : 4*(196*(j+s)+6986)≤72*16^s := by
    have hh := d882_burst_growth s hs
    dsimp [j]
    omega
  have hb : 2*((196*(j+s)+6986)*2^(4*j+1)-3)≤72*16^(j+s)+24*(j+s)+888+3*(4*j+1) := by
    have hh := Nat.mul_le_mul_right (16^j) hbound
    rw [hP,hX]
    calc
      2*((196*(j+s)+6986)*(16^j*2)-3) ≤ 4*(196*(j+s)+6986)*16^j := by
        have hh' : 2*((196*(j+s)+6986)*(16^j*2))=4*(196*(j+s)+6986)*16^j := by grind +ring
        omega
      _ ≤ 72*(16^j*16^s) := by simpa [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hh
      _ ≤ 72*(16^j*16^s)+24*(j+s)+888+3*(4*j+1) := by omega
  let L := 2*s+5
  let y : Int := 72*((j+s:Nat):Int)+2664+9*((4*j+1:Nat):Int)
  have hB : budget 0 y L≤1000*(s:Int)+7000 := by
    simp [budget,y,L,j]
    omega
  have h25 : 1≤(25:Int)^s := by have hh := Int.pow_pos (m:=s) (show (0:Int)<25 by decide); omega
  have h5 : (5:Int)^L=3125*25^s := by
    dsimp [L]
    rw [Int.pow_add,Int.pow_mul]
    change (25:Int)^s*3125=3125*25^s
    exact Int.mul_comm ..
  have hcap : 3*cap (budget 0 y L) L+39≤128^s*25^s := by
    rw [cap_eq,h5]
    have hh := Int.mul_le_mul_of_nonneg_right hB (show 0≤(25:Int)^s by omega)
    have hh' := Int.mul_le_mul_of_nonneg_right (d882_sep_growth s hs) (show 0≤(25:Int)^s by omega)
    have hmul : (25:Int)^s*budget 0 y L=budget 0 y L*25^s := Int.mul_comm ..
    have hdist : ((9375:Int)*(1000*s+7000)+40)*25^s=9375*((1000*s+7000)*25^s)+40*25^s := by grind +ring
    have hgoal : 3*(3125*25^s*budget 0 y L)=9375*((25:Int)^s*budget 0 y L) := by grind +ring
    rw [hdist] at hh'
    rw [hgoal,hmul]
    have haux : (40:Int)≤40*25^s := by omega
    omega
  have hbig : (128:Int)^s*25^s≤16^j := by
    rw [←Int.mul_pow]
    change (3200:Int)^s≤16^j
    have h1 := d882_pow_compare s
    have h2 : (4096:Int)^s≤16^j := by
      dsimp [j]
      rw [Int.pow_add,Int.pow_mul]
      change (4096:Int)^s≤4096^s*16^t
      have hp : 1≤(16:Int)^t := by
        have hh := Int.pow_pos (m:=t) (show (0:Int)<16 by decide)
        omega
      have hh := Int.mul_le_mul_of_nonneg_left hp (show 0≤(4096:Int)^s from Int.pow_nonneg (by decide))
      rw [Int.mul_one] at hh
      exact hh
    omega
  have hsep : 3*cap (budget 0 y L) L+39<(2:Int)^(4*j+1) := by
    rw [Int.pow_add,Int.pow_mul]
    change 3*cap (budget 0 y L) L+39<(16:Int)^j*2
    have hp : 0<(16:Int)^j := Int.pow_pos (by decide)
    omega
  exact ⟨hb,hsep⟩

/-- Complete all-scale closure conditional only on the exact already-stated
    first transfer and the general exact-burst theorem. The 16 small scales
    use ordinary kernel reduction, without native_decide. -/
theorem d882_all_from
    (hpost : ∀ j : Nat, run (8*j+28) (prepared (j+3) 882) =
      some (196*j+7571,294912*16^j-368*j-14182))
    (hreturn : ∀ (p : State) (I : Nat) (a P y : Int),
      p.2%2=1 → 27≤y → Uc p=a*P → Vc p=(27*4^I)*P+y →
      3*cap (budget 0 y (I+4)) (I+4)+39<P →
      (∀ e : Nat → Bool, a≠18+54*word4 e I) →
      ∃ k t, 0<k ∧ k≤2*(I+4) ∧ run k p=some t ∧ isSection t)
    (m : Nat) : ∃ k p, 0<k ∧ k≤12*m+15 ∧ run k (prepared m 882)=some p ∧ isSection p := by
  by_cases hm : 16≤m
  · let s := m/4
    let t := m%4
    let j := 3*s+t
    have hs : 4≤s := by dsimp [s]; omega
    have ht : t<4 := by dsimp [t]; omega
    have hjs : j+s=m := by dsimp [j,s,t]; omega
    obtain ⟨hb,hsep⟩ := d882_large_budgets s t hs ht
    have h := d882_second_return_from (d882_post_m_from hpost) hreturn s j
      (by rw [hjs]; omega) hb hsep
    simpa only [hjs] using h
  · have cases : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨9,(11,978),by decide,by decide,by decide,by simp [isSection]⟩
    · exact ⟨9,(11,2038),by decide,by decide,by decide,by simp [isSection]⟩
    · exact ⟨21,(11,19366),by decide,by decide,by decide,by simp [isSection]⟩
    · exact ⟨33,(11,295882),by decide,by decide,by decide,by simp [isSection]⟩
    · exact ⟨45,(11,4719598),by decide,by decide,by decide,by simp [isSection]⟩
    · exact ⟨57,(11,75498514),by decide,by decide,by decide,by simp [isSection]⟩
    · exact ⟨69,(11,1207960630),by decide,by decide,by decide,by simp [isSection]⟩
    · exact ⟨81,(11,19327353946),by decide,by decide,by decide,by simp [isSection]⟩
    · exact ⟨93,(11,309237646462),by decide,by decide,by decide,by simp [isSection]⟩
    · exact ⟨105,(11,4947802326178),by decide,by decide,by decide,by simp [isSection]⟩
    · exact ⟨117,(11,79164837201094),by decide,by decide,by decide,by simp [isSection]⟩
    · exact ⟨129,(11,1266637395199210),by decide,by decide,by decide,by simp [isSection]⟩
    · exact ⟨147,(0,20266198323168564),by decide,by decide,by decide,by simp [isSection]⟩
    · exact ⟨157,(11,324259173170677062),by decide,by decide,by decide,by simp [isSection]⟩
    · exact ⟨169,(11,5188146770730812778),by decide,by decide,by decide,by simp [isSection]⟩
    · exact ⟨183,(0,83010348331692983720),by decide,by decide,by decide,by simp [isSection]⟩

theorem d882_all (m : Nat) :
    ∃ k p, 0<k ∧ k≤12*m+15 ∧ run k (prepared m 882)=some p ∧ isSection p :=
  d882_all_from d882_post return_from_exact_burst m

#print axioms d882_no_odd_second_resonance
#print axioms d882_post_m_from
#print axioms d882_second_return_from
#print axioms d882_large_budgets
#print axioms d882_all_from
#print axioms d882_all

end BB429.CoarseExit
