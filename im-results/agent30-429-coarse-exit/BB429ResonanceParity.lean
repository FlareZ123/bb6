import BB429Resonance

namespace BB429.CoarseExit

set_option maxHeartbeats 30000000
set_option maxRecDepth 20000

/-- The number of false digits at odd temporal positions in a paired word. -/
def falseOddCount (e : Nat → Bool) : Nat → Int
  | 0 => 0
  | s+1 => falseOddCount e s + (if e (2*s+1) then 0 else 1)

/-- Sum of the low base-four digits of the base-sixteen digit pairs. -/
def lowDigitSum (C : Int) : Nat → Int
  | 0 => 0
  | s+1 => C%4 + lowDigitSum (C/16) s

theorem falseOddCount_word (e : Nat → Bool) (s : Nat) :
    falseOddCount e s = lowDigitSum (word4 (fun i => !e i) (2*s)) s := by
  induction s with
  | zero => simp [falseOddCount,lowDigitSum]
  | succ s ih =>
    rw [falseOddCount,show 2*(s+1)=2*s+1+1 by omega,word4,word4,lowDigitSum]
    cases ha : e (2*s) <;> cases hb : e (2*s+1) <;> simp [ha,hb]
    all_goals
      have hq : (4*(4*word4 (fun i => !e i) (2*s)+(if !e (2*s) then 1 else 0))+(if !e (2*s+1) then 1 else 0))/16 = word4 (fun i => !e i) (2*s) := by
        simp [ha,hb] <;> omega
      simp [ha,hb] at hq
      rw [hq,←ih] <;> omega

theorem phaseBlocks_paired_residue (U V : Nat → Int) (e ph : Nat → Bool) (n : Nat)
    (hs : PhaseBlocks U V e ph n) (hph : ph 0=true)
    (hu : U 0%12=0) (hv : V 0%24=15) :
    ∀ s, 2*s≤n → ph (2*s)=true ∧ U (2*s)%12=0 ∧
      V (2*s)%24=(15+12*falseOddCount e s)%24 := by
  intro s hsN
  induction s with
  | zero => simpa [falseOddCount] using And.intro hph (And.intro hu hv)
  | succ s ih =>
    obtain ⟨hp,hU,hV⟩ := ih (by omega)
    obtain ⟨hp1,hU1,hV1⟩ := hs (2*s) (by omega)
    obtain ⟨hp2,hU2,hV2⟩ := hs (2*s+1) (by omega)
    have hf : ph (2*s+1)=false := by simp [hp1,hp]
    have hph2 : ph (2*s+1+1)=true := by simp [hp2,hf]
    rw [show 2*(s+1)=2*s+1+1 by omega]
    refine ⟨hph2,?_,?_⟩
    · cases ha : e (2*s) <;> cases hb : e (2*s+1) <;>
        simp [ha,hb,hp,hf] at hU1 hV1 hU2 hV2 <;> omega
    · rw [falseOddCount]
      cases ha : e (2*s) <;> cases hb : e (2*s+1) <;>
        simp [ha,hb,hp,hf] at hV1 hV2 ⊢ <;> omega

/-- Extract the half-block that cancels the large first coordinate, using the
    actual source transition rather than assuming a synthetic word is realizable. -/
theorem resonance_half_cancel (p q t : State)
    (hp : p.2%2=1) (_hph : phaseOf p=true)
    (h1 : next p=some q) (h2 : next q=some t)
    (hq : ¬isSection q) (ht : ¬isSection t)
    (hv : Vc t=Vc p+42) :
    q.2%2=0 ∧ Uc q=2*Uc p-Vc p+27 ∧ Vc q=Vc p+33 := by
  obtain ⟨he,hh⟩ := ordinary_odd_phase p q h1 hp hq
  obtain ⟨_,_,hV⟩ := ordinary_even q t h2 he ht
  rcases hh with h|h|h
  · omega
  · exact ⟨he,h.2.1,h.2.2⟩
  · omega

/-- Once the phase word has a zero leading coefficient after the forced 10
    suffix, the leading coefficient already cancels at the preceding Oe half
    step. The U error at that half step is small and has the useful residue. -/
theorem half_cancel_error (r P a y : Int) (i : Nat) (e : Nat → Bool)
    (U V : Nat → Int) (q : State) (M : Int)
    (hzero : lead r a e (i+2)=0) (ht : e i=true) (hf : e (i+1)=false)
    (hue : U i-lead r a e i*P≤M)
    (hve : 0≤V i-r*P ∧ V i-r*P≤y+42*i)
    (hUq : Uc q=2*U i-V i+27) (hVq : Vc q=V i+33)
    (hum : U i%12=0) (hvm : V i%24=15) :
    Uc q%24=12 ∧ Uc q≤2*M+27 ∧
      33≤Vc q-r*P ∧ Vc q-r*P≤y+42*i+33 := by
  have hz : 2*lead r a e i=r := by
    rw [show i+2=(i+1)+1 by omega,lead,lead,ht,hf] at hzero
    simp at hzero
    omega
  have hm := congrArg (fun v : Int => v*P) hz
  have hm' : 2*lead r a e i*P=r*P := hm
  rw [Int.mul_assoc] at hm'
  refine ⟨?_,?_,?_,?_⟩ <;> omega

/-- Generic odd second burst, independent of the exact first cancellation
    word. The bound on U and the upper bound Y on the rank error suffice. -/
theorem small_even_return_from
    (hreturn : ∀ (p : State) (I : Nat) (a P y : Int),
      p.2%2=1 → 27≤y → Uc p=a*P → Vc p=(27*4^I)*P+y →
      3*cap (budget 0 y (I+4)) (I+4)+39<P →
      (∀ e : Nat → Bool, a≠18+54*word4 e I) →
      ∃ k t, 0<k ∧ k≤2*(I+4) ∧ run k p=some t ∧ isSection t)
    (p : State) (s j : Nat) (Y : Int)
    (he : p.2%2=0) (hm : Uc p%24=12)
    (hu : Uc p≤108*(16:Int)^s)
    (hV : 33≤Vc p-216*(16:Int)^(j+s) ∧ Vc p-216*(16:Int)^(j+s)≤Y)
    (hsep : 3*cap (budget 0 (Y+9*((4*j+1:Nat):Int)) (2*s+5)) (2*s+5)+39<(2:Int)^(4*j+1)) :
    ∃ k t, 0<k ∧ k≤4*(j+s)+11 ∧ run k p=some t ∧ isSection t := by
  obtain ⟨a,b⟩ := p
  let K := 4*j+1
  let I := 2*s+1
  let P := 2^K
  let u := (a+3)*P-3
  let R := 2*a+b+3*K
  let w := R-2*u
  let y := Vc (a,b)-216*(16:Int)^(j+s)+9*(K:Int)
  have hP : 1≤P := Nat.pow_pos (by decide)
  have hU : u+3=(a+3)*P := by
    have h := Nat.le_mul_of_pos_right (a+3) (by omega : 0<P)
    dsimp [u]; omega
  have hA : a+3≤18*16^s := by
    simp [Uc] at hu
    have hp : ((16^s:Nat):Int)=(16:Int)^s := by push_cast; rfl
    rw [←hp] at hu
    omega
  have hR : 72*16^(j+s)≤2*a+b := by
    simp [Vc] at hV
    have hp : ((16^(j+s):Nat):Int)=(16:Int)^(j+s) := by push_cast; rfl
    rw [←hp] at hV
    omega
  have hB : 2*u≤R := by
    have h := Nat.mul_le_mul_right (16^j) hA
    have hp : P=16^j*2 := by
      dsimp [P,K]
      rw [Nat.pow_add,Nat.pow_mul]
    have hx : 16^(j+s)=16^j*16^s := Nat.pow_add ..
    rw [hp] at hU
    have heq : (a+3)*(16^j*2)=2*((a+3)*16^j) := by grind +ring
    have heq' : 18*16^s*16^j=18*(16^j*16^s) := by grind +ring
    rw [heq] at hU
    rw [heq'] at h
    rw [hx] at hR
    dsimp [R]
    omega
  have hr : 2*u+w=R := by dsimp [w]; omega
  have hburst : run K (a,b)=some (u,w) := by
    apply BB429.LowReturnBand.section_burst
    · exact hU
    · simpa [R] using hr
  have hp : w%2=1 := by
    simp only [Prod.snd] at he
    dsimp [R,K] at hr
    omega
  have hUc : Uc (u,w)=Uc (a,b)*(P:Int) := by
    have h := congrArg (fun z : Nat => (z:Int)) hU
    simp only [Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int] at h
    simp [Uc]
    grind +ring
  have hV' : Vc (u,w)=(27*4^I)*(P:Int)+y := by
    have h := congrArg (fun z : Nat => (z:Int)) hr
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int] at h
    have hpow : (27:Int)*4^I*(P:Int)=216*16^(j+s) := by
      dsimp [I,P,K]
      push_cast
      rw [Int.pow_add (4:Int) (2*s) 1,Int.pow_mul,Int.pow_add (2:Int) (4*j) 1,Int.pow_mul,Int.pow_add]
      change 27*((16:Int)^s*4)*((16:Int)^j*2)=216*((16:Int)^j*(16:Int)^s)
      grind +ring
    rw [hpow]
    simp [Vc,y]
    dsimp [R] at h
    push_cast at h
    omega
  have hy : 27≤y := by dsimp [y]; omega
  have hsep' : 3*cap (budget 0 y (I+4)) (I+4)+39<(P:Int) := by
    have hb : budget 0 y (I+4)≤budget 0 (Y+9*(K:Int)) (I+4) := by
      simp [budget,y]
      omega
    have h := Int.mul_le_mul_of_nonneg_left hb (show 0≤(5:Int)^(I+4) from Int.pow_nonneg (by decide))
    rw [←cap_eq,←cap_eq] at h
    dsimp [I] at h ⊢
    rw [show 2*s+1+4=2*s+5 by omega] at h ⊢
    have hh : 3*cap (budget 0 (Y+9*(K:Int)) (2*s+5)) (2*s+5)+39<(P:Int) := by
      dsimp [P,K]
      push_cast
      exact hsep
    omega
  obtain ⟨k,t,hk,hkn,ht,hs⟩ := hreturn (u,w) I (Uc (a,b)) (P:Int) y hp
    hy hUc hV' hsep' (exact_burst_mod24 _ I hm)
  refine ⟨K+k,t,by omega,by dsimp [K,I] at *; omega,?_,hs⟩
  rw [run_add,hburst,Option.bind_some,ht]

#print axioms falseOddCount_word
#print axioms phaseBlocks_paired_residue
#print axioms resonance_half_cancel
#print axioms half_cancel_error
#print axioms small_even_return_from
end BB429.CoarseExit
