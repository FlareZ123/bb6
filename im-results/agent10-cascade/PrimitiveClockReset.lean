import PrimitiveClockArithmetic
namespace BB6.Agent10.PrimitiveClock
open BB6Coverage

def Eval.out (e : Eval) : Nat × Nat := (e.a,e.b)

theorem evalP_even_prefix (q r n : Nat) :
    (evalP (r+q) n (2*q+1)).out = (evalP r (n+2*q) 1).out := by
  induction q generalizing n with
  | zero => simp
  | succ q ih =>
    rw [show r+(q+1)=r+q+1 by omega,show 2*(q+1)+1=(2*q+1)+2 by omega,evalP]
    change (evalP (r+q) (n+2) (2*q+1)).out = _
    rw [ih,show n+2+2*q=n+2*(q+1) by omega]

theorem evalP_two_out (r n : Nat) :
    (evalP r n 1).out = (n+3*r/2+1,if r%2=0 then 1 else 3) := by
  rcases r with _|_|r
  · simp [evalP,Eval.out]
  · simp [evalP,Eval.out,Eval.addCost]
  · rw [show r+2=r+1+1 by omega,evalP,evalP]
    change (evalP r (n+1+1) 2).out = _
    by_cases hr : r%2=0
    · have h : r=2*(r/2) := by omega
      have he := evalP_three_even (r/2) (n+1+1)
      rw [← h] at he
      rw [he]
      simp only [Eval.out,show (r+1+1)%2=0 by omega,ite_true]
      congr 1; omega
    · have h : r=2*(r/2)+1 := by omega
      have he := evalP_three_odd (r/2) (n+1+1)
      rw [← h] at he
      rw [he]
      simp only [Eval.out,show (r+1+1)%2≠0 by omega,ite_false]
      congr 1; omega

-- Exit on a physical even trailing counter <=2a+2, after the fatal b=2
-- case has been removed. This endpoint is independent of the counted cost.
theorem evalC_low_even (a q : Nat) (hq : 2≤q) (hqa : q≤a+1) :
    (evalC a (2*q-3)).out = ((3*a+q+1)/2,if (a+1-q)%2=0 then 1 else 3) := by
  have ha : a=(a-(q-1))+(q-1) := by omega
  have hb : (2*q-3)+2=2*(q-1)+1 := by omega
  change (evalP a 0 ((2*q-3)+2)).out = _
  have h := evalP_even_prefix (q-1) (a-(q-1)) 0
  rw [← ha,← hb,evalP_two_out] at h
  rw [h,show a-(q-1)=a+1-q by omega]
  congr 1; omega


def Band (h k : Nat) : Prop :=
  (∀ j, j<k → 8*2^j≤h+j+5) ∧ h+k+5<8*2^k

def Fatal (h k : Nat) : Prop := h+k+4=4*2^k

theorem pow_linear (k : Nat) : k+1≤2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem band_exists (h : Nat) : ∃ k, Band h k := by
  have hex : ∃ k, h+k+5<8*2^k := by
    refine ⟨h+10,?_⟩
    have he := pow_linear (h+10)
    omega
  obtain ⟨b,hb⟩ := hex
  have hmin : ∀ b, h+b+5<8*2^b → ∃ k, Band h k := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro hb
      by_cases hp : ∃ j, j<b ∧ h+j+5<8*2^j
      · obtain ⟨j,hj,hf⟩ := hp
        exact ih j hj hf
      · refine ⟨b,?_,hb⟩
        intro j hj
        exact Nat.le_of_not_gt (fun hf => hp ⟨j,hj,hf⟩)
  exact hmin b hb

theorem band_low {h k : Nat} (hb : Band h k) : 4*2^k≤h+k+4 := by
  cases k with
  | zero => simp
  | succ k =>
    have h := hb.1 k (by omega)
    rw [Nat.pow_succ]
    omega

theorem band_mono {h k u l : Nat} (hh : Band h k) (hu : Band u l) (hle : h≤u) : k≤l := by
  by_cases hn : k≤l
  · exact hn
  · have h := hh.1 l (by omega)
    have g := hu.2
    omega

theorem band_unique {h k l : Nat} (hh : Band h k) (hl : Band h l) : k=l :=
  Nat.le_antisymm (band_mono hh hl (Nat.le_refl _)) (band_mono hl hh (Nat.le_refl _))

def A (k : Nat) := 4*2^k-2
-- B is the physical count of trailing ones.
def B (h k : Nat) := 2*h+2*k+10-8*2^k

def W (k : Nat) := 4*A k*A k+12*A k+12

def sweepClock : Nat → Nat
  | 0 => 0
  | k+1 => sweepClock k + W k

theorem A_eq (k : Nat) : A k+2=4*2^k := by
  have hp := Nat.one_le_pow k 2 (by decide)
  simp [A]; omega

theorem W_bound (k : Nat) : W k≤64*4^k := by
  have ha := A_eq k
  have he : 4^k=(2^k)*(2^k) := by rw [← Nat.mul_pow]
  rw [he]
  have hb : W k≤4*(A k+2)*(A k+2) := by unfold W; grind
  rw [ha] at hb
  have hm : 4*(4*2^k)*(4*2^k)=64*(2^k*2^k) := by
    generalize 2^k=p
    grind
  rw [hm] at hb
  exact hb

theorem sweepClock_bound (k : Nat) : sweepClock k≤22*4^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hw := W_bound k
    rw [sweepClock,Nat.pow_succ]
    omega

theorem sweepPrefix (h k : Nat) (hg : ∀ j, j<k → 8*2^j≤h+j+5) :
    ticks (6*h+21+sweepClock k) (C h 1) = some (C (A k) (B h k)) := by
  induction k with
  | zero => simpa [A,B,sweepClock] using C_one h
  | succ k ih =>
    have hprev := ih (fun j hj => hg j (by omega))
    have hguard := hg k (by omega)
    have ha := A_eq k
    have hb : B h k=2*A k+B h (k+1)+2 := by
      unfold B
      rw [Nat.pow_succ]
      omega
    have hbpos : 1≤B h (k+1) := by
      unfold B
      rw [Nat.pow_succ]
      omega
    have hn : A (k+1)=2*A k+2 := by
      have hg := A_eq (k+1)
      rw [Nat.pow_succ] at hg
      omega
    have hhigh := C_high (A k) (B h (k+1)-1)
    rw [show 2*A k+(B h (k+1)-1)+3=B h k by omega,
        show B h (k+1)-1+1=B h (k+1) by omega,← hn] at hhigh
    simpa only [sweepClock,Nat.add_assoc,W] using join hprev hhigh

-- Ordinary terminal clock and complete successful-core clock.
def terminalClock (h k : Nat) := 6*h+21+sweepClock k+2*A k+2

def coreClock (h k : Nat) := 6*h+21+sweepClock k+(evalC (A k) (B h k-3)).cost

def qExit (h k : Nat) := h+k+5-4*2^k

def exitHeight (h k : Nat) := 4*2^k+(h+k)/2

theorem fatalClock_sound {h k : Nat} (hb : Band h k) (hf : Fatal h k) :
    ticks (terminalClock h k) (C h 1) = some (terminal (A k)) := by
  have hs := sweepPrefix h k hb.1
  have hB : B h k=2 := by unfold B; unfold Fatal at hf; omega
  rw [hB] at hs
  simpa only [terminalClock,Nat.add_assoc] using join hs (C_two (A k))

theorem coreClock_sound {h k : Nat} (hb : Band h k) (hn : ¬Fatal h k) :
    ticks (coreClock h k) (C h 1) = some (C (exitHeight h k) (if (h+k)%2=0 then 1 else 3)) := by
  have hl := band_low hb
  have hh := hb.2
  have ha := A_eq k
  unfold Fatal at hn
  have hq : 2≤qExit h k := by unfold qExit; omega
  have hqa : qExit h k≤A k+1 := by unfold qExit; omega
  have hB : B h k=2*qExit h k := by unfold B qExit; omega
  have he := evalC_low_even (A k) (qExit h k) hq hqa
  rw [show 2*qExit h k-3=B h k-3 by omega] at he
  have hao : (evalC (A k) (B h k-3)).a=exitHeight h k := by
    have heq := congrArg Prod.fst he
    simp only [Eval.out] at heq
    unfold qExit at heq
    unfold exitHeight
    omega
  have hbo : (evalC (A k) (B h k-3)).b=(if (h+k)%2=0 then 1 else 3) := by
    have heq := congrArg Prod.snd he
    simp only [Eval.out] at heq
    have hp : (A k+1-qExit h k)%2=(h+k)%2 := by unfold qExit; omega
    rw [hp] at heq
    exact heq
  have hmacro := evalC_sound (A k) (B h k-3)
  rw [show B h k-3+3=B h k by omega,hao,hbo] at hmacro
  simpa only [coreClock] using join (sweepPrefix h k hb.1) hmacro

theorem coreClock_bound {h k : Nat} (hb : Band h k) : coreClock h k≤134*4^k := by
  have hh := hb.2
  have hcore := evalC_upper (A k) (B h k-3)
  rw [A_eq] at hcore
  have he : 4^k=(2^k)*(2^k) := by rw [← Nat.mul_pow]
  have hp := Nat.pow_le_pow_left (n := 2) (m := 4) (by decide) k
  have hs := sweepClock_bound k
  unfold coreClock
  have hm : 4*(4*2^k)*(4*2^k)=64*4^k := by
    rw [he]
    generalize 2^k=p
    grind
  rw [hm] at hcore
  omega

theorem terminalClock_bound {h k : Nat} (hb : Band h k) (hf : Fatal h k) : terminalClock h k+1≤50*4^k := by
  have hs := sweepClock_bound k
  have ha := A_eq k
  unfold Fatal at hf
  unfold terminalClock
  cases k with
  | zero => simp at hf; subst h; decide
  | succ k =>
    have hp := Nat.one_le_pow k 2 (by decide)
    have he : 4^(k+1)=(2^(k+1))*(2^(k+1)) := by rw [← Nat.mul_pow]
    have h2 : 2≤2^(k+1) := by rw [Nat.pow_succ]; omega
    have hsq := Nat.mul_le_mul_right (2^(k+1)) h2
    rw [he] at hs ⊢
    omega


-- A factorization by powers of two always exists and is finite.
theorem factor_twos (q : Nat) (hq : 0<q) : ∃ t d, q=2^t*d ∧ d%2=1 := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases hodd : q%2=1
    · exact ⟨0,q,by simp,hodd⟩
    · have hq2 : 0<q/2 := by omega
      have hlt : q/2<q := by omega
      obtain ⟨t,d,heq,hd⟩ := ih (q/2) hlt hq2
      refine ⟨t+1,d,?_,hd⟩
      have hmul : q=2*(q/2) := by omega
      rw [hmul,heq,Nat.pow_succ]
      ac_rfl

theorem pow3_odd (t : Nat) : 3^t%2=1 := by
  induction t with
  | zero => decide
  | succ t ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

def drainClock : Nat → Nat → Nat
  | 0,d => 3*d*d-4*d-3
  | t+1,d => let q := 2^(t+1)*d; 3*q*q-4*q+drainClock t (3*d)

def drainX (t d : Nat) := 3^(t+1)*d

theorem drainX_ge (t d : Nat) : 3*(2^t*d)≤drainX t d := by
  have h := Nat.pow_le_pow_left (n := 2) (m := 3) (by decide) t
  have h' := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 3 h)
  unfold drainX
  rw [Nat.pow_succ]
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h'

theorem drainX_odd (t d : Nat) (hd : d%2=1) : drainX t d%2=1 := by
  unfold drainX
  rw [Nat.mul_mod,pow3_odd,hd]

theorem drainX_succ (t d : Nat) : drainX (t+1) d=drainX t (3*d) := by
  unfold drainX
  rw [Nat.pow_succ 3 (t+1),Nat.mul_assoc]

theorem drain_sound (t d : Nat) (hd : d%2=1) (hq : 3≤2^t*d) :
    ticks (drainClock t d) (C (2^t*d-3) 3) = some (C ((drainX t d-5)/2) 1) := by
  induction t generalizing d with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at hq ⊢
    have he : d=2*((d-3)/2)+3 := by omega
    let m := (d-3)/2
    have he' : d=2*m+3 := he
    have hc : drainClock 0 d=12*m*m+28*m+12 := by
      rw [drainClock,he']
      have heq : 3*(2*m+3)*(2*m+3)=12*m*m+36*m+27 := by grind
      rw [heq]
      omega
    have ha : d-3=2*m := by omega
    have hx : (drainX 0 d-5)/2=3*m+2 := by
      simp [drainX]; omega
    rw [hc,ha,hx]
    exact C_three_even m
  | succ t ih =>
    let q := 2^(t+1)*d
    have hq4 : 4≤q := by
      have he : q=2*(2^t*d) := by unfold q; rw [Nat.pow_succ]; ac_rfl
      change 3≤q at hq
      omega
    have hqe : q%2=0 := by
      unfold q
      rw [Nat.pow_succ,show (2^t*2)*d=2*(2^t*d) by ac_rfl]
      omega
    let m := (q-4)/2
    have hm : q=2*m+4 := by dsimp [m]; omega
    have hq' : 2^t*(3*d)=3*m+6 := by
      have he : 2*(2^t*(3*d))=3*q := by unfold q; rw [Nat.pow_succ]; ac_rfl
      omega
    have hd' : (3*d)%2=1 := by omega
    have hnext := ih (3*d) hd' (by omega)
    have hfirst := C_three_odd m
    have hc : 3*q*q-4*q=12*m*m+40*m+32 := by
      rw [hm]
      have he : 3*(2*m+4)*(2*m+4)=12*m*m+48*m+48 := by grind
      rw [he]; omega
    rw [show 2^t*(3*d)-3=3*m+3 by omega,← drainX_succ] at hnext
    have h := join hfirst hnext
    change ticks (3*q*q-4*q+drainClock t (3*d)) (C (q-3) 3) = _
    rw [hc,show q-3=2*m+1 by omega]
    exact h

-- Geometric amortization of all drain costs, not just their last block.
theorem drain_bound (t d : Nat) :
    5*drainClock t d + 12*(2^t*d)*(2^t*d) ≤ 3*drainX t d*drainX t d := by
  induction t generalizing d with
  | zero =>
    simp only [drainClock,drainX,Nat.pow_zero,Nat.one_mul,Nat.pow_one]
    have h : 3*d*d-4*d-3≤3*d*d := by omega
    have he : 3*(3*d)*(3*d)=27*d*d := by grind
    rw [he]
    simp only [Nat.mul_assoc] at *
    omega
  | succ t ih =>
    let q := 2^(t+1)*d
    let r := 2^t*(3*d)
    have h := ih (3*d)
    change 5*drainClock t (3*d)+12*r*r≤3*drainX t (3*d)*drainX t (3*d) at h
    have hrq : 2*r=3*q := by unfold q r; rw [Nat.pow_succ]; ac_rfl
    have hs : 12*r*r=27*q*q := by
      have he := congrArg (fun x : Nat => x*x) hrq
      have h1 : (2*r)*(2*r)=4*(r*r) := by grind
      have h2 : (3*q)*(3*q)=9*(q*q) := by grind
      rw [h1,h2] at he
      have h3 : 12*r*r=12*(r*r) := by ac_rfl
      have h4 : 27*q*q=27*(q*q) := by ac_rfl
      omega
    rw [hs,← drainX_succ] at h
    change 5*(3*q*q-4*q+drainClock t (3*d))+12*q*q≤_ 
    have hle : 3*q*q-4*q≤3*q*q := by omega
    simp only [Nat.mul_assoc] at *
    omega

#print axioms coreClock_sound
#print axioms coreClock_bound
#print axioms fatalClock_sound
#print axioms terminalClock_bound
#print axioms drain_sound
#print axioms drain_bound
end BB6.Agent10.PrimitiveClock
