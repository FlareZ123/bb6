import ChampionScoreWindow
namespace BB6.Agent10.PrimitiveClock
open BB6Coverage

private theorem square_pow (k : Nat) : 4^k=2^k*2^k := by rw [← Nat.mul_pow]

/-- Exact, division-free sweep sum. -/
theorem sweepClock_exact (k : Nat) : 3*sweepClock k+48*2^k+16=64*4^k+12*k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have ha := A_eq k
    have hs : 4^k=2^k*2^k := square_pow k
    have hw : W k+16*2^k=64*4^k+4 := by
      unfold W
      rw [hs]
      generalize 2^k=p at ha ⊢
      have h := congrArg (fun x : Nat => 4*x*x) ha
      have he : 4*(A k+2)*(A k+2)=4*A k*A k+16*A k+16 := by grind
      have he' : 4*(4*p)*(4*p)=64*p*p := by grind
      rw [he,he'] at h
      simp only [Nat.mul_assoc] at *
      omega
    rw [sweepClock,Nat.pow_succ 2 k,Nat.pow_succ 4 k]
    omega

theorem terminalClock_sharp {H N : Nat} (hf : Fatal H N) : 21*4^N≤terminalClock H N+1 := by
  have hs := sweepClock_exact N
  have ha := A_eq N
  have hp := pow_linear N
  unfold Fatal at hf
  unfold terminalClock
  omega

private theorem sweepClock_ge20 (k : Nat) (hk : 4≤k) : 20*4^k≤sweepClock k := by
  have hs := sweepClock_exact k
  have hp := Nat.pow_le_pow_right (n:=2) (by decide : 0<2) hk
  rw [square_pow] at hs ⊢
  generalize 2^k=p at hp hs ⊢
  have hm := Nat.mul_le_mul_right p (show 16≤p by simpa using hp)
  omega

theorem evalP_lower (k n b : Nat) : 4*(k+1)*n+2*k*k+8*k+7≤(evalP k n b).cost := by
  induction k generalizing n b with
  | zero => rcases b with _|_|b <;> simp [evalP] <;> omega
  | succ k ih =>
    rcases b with _|_|b
    · have h := ih (n+1) 2
      simp only [evalP,Eval.addCost]
      calc
        _≤4*n+10+(4*(k+1)*(n+1)+2*k*k+8*k+7) := by grind
        _≤_ := by omega
    · have h := ih (n+1) 0
      simp only [evalP,Eval.addCost]
      calc
        _≤4*n+6+(4*(k+1)*(n+1)+2*k*k+8*k+7) := by grind
        _≤_ := by omega
    · have h := ih (n+2) b
      simp only [evalP,Eval.addCost]
      calc
        _≤4*n+6+(4*(k+1)*(n+2)+2*k*k+8*k+7) := by grind
        _≤_ := by omega

theorem evalC_lower (a b : Nat) : 2*a*a+10*a+12≤(evalC a b).cost := by
  have h := evalP_lower a 0 (b+2)
  simp only [evalC,Eval.addCost,Nat.mul_zero,Nat.zero_add] at *
  omega

theorem coreClock_sharp (h k : Nat) (hk : 4≤k) : 52*4^k≤coreClock h k := by
  have hs := sweepClock_ge20 k hk
  have hc := evalC_lower (A k) (B h k-3)
  have ha := A_eq k
  have hh : 32*4^k≤(evalC (A k) (B h k-3)).cost := by
    rw [square_pow]
    generalize 2^k=p at ha ⊢
    have he := congrArg (fun x : Nat => 2*x*x) ha
    have he1 : 2*(A k+2)*(A k+2)=2*A k*A k+8*A k+8 := by grind
    have he2 : 2*(4*p)*(4*p)=32*p*p := by grind
    rw [he1,he2] at he
    simp only [Nat.mul_assoc] at *
    omega
  unfold coreClock
  omega

/-- A terminal even edge must come from the immediately lower band. -/
theorem even_fatal_adjacent {h k N : Nat} (hb : Band h k) (hB : Band (exitHeight h k) N)
    (hf : Fatal (exitHeight h k) N) : k+1=N := by
  have hle := band_mono hb hB (Nat.le_of_lt (exit_strict hb))
  have hl := band_low hb
  have hh := hb.2
  have hp := pow_linear k
  by_cases he : k=N
  · subst N
    unfold Fatal exitHeight at hf
    omega
  · by_cases hg : k+1=N
    · exact hg
    · have hguard := hB.1 (k+1) (by omega)
      rw [Nat.pow_succ] at hguard
      unfold exitHeight at hguard
      omega

/-- The last C(.,3) block of an arbitrary odd drain gives a quadratic lower bound. -/
theorem drainClock_lower (t d : Nat) : drainX t d * drainX t d≤3*drainClock t d+4*drainX t d+9 := by
  induction t generalizing d with
  | zero =>
    simp only [drainX,drainClock,Nat.zero_add,Nat.pow_one]
    have he : (3*d)*(3*d)=9*d*d := by grind
    rw [he]
    simp only [Nat.mul_assoc] at *
    omega
  | succ t ih =>
    have h := ih (3*d)
    rw [← drainX_succ] at h
    rw [drainClock]
    omega

private theorem pow_linear_gate (N : Nat) (hN : 5≤N) : 2*N+3≤2^N := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h : 5≤N
    · have h' := ih h
      rw [Nat.pow_succ]
      omega
    · have : N=4 := by omega
      subst N
      decide

theorem odd_fatal_drain {h k t d N : Nat} (hb : Band h k) (hp : (h+k)%2=1)
    (hq : exitHeight h k+3=2^t*d) (hd : d%2=1)
    (hf : Fatal (oddHeight t d) N) (hN : 5≤N) : 14*4^N≤drainClock t d := by
  obtain ⟨hx,_,_,_⟩ := odd_exit_x hb hp hq hd
  have hlin := pow_linear_gate N hN
  have hp32 := Nat.pow_le_pow_right (n:=2) (by decide : 0<2) hN
  have hdr := drainClock_lower t d
  unfold x at hx
  unfold Fatal at hf
  have hmin : 7*2^N≤drainX t d := by omega
  have hmax : drainX t d≤8*2^N := by omega
  have hsq := Nat.mul_le_mul hmin hmin
  have he : (7*2^N)*(7*2^N)=49*4^N := by
    rw [square_pow]
    generalize 2^N=p
    grind
  rw [he] at hsq
  rw [square_pow] at hsq ⊢
  generalize 2^N=p at hp32 hmax hsq ⊢
  have hm := Nat.mul_le_mul_right p (show 32≤p by simpa using hp32)
  omega

theorem last_edge_fatal_cost {h H c N : Nat} (he : Edge h H c) (hb : Band H N) (hf : Fatal H N)
    (hN : 5≤N) : 13*4^N≤c := by
  cases he with
  | even k hB hn hp =>
    have hk := even_fatal_adjacent hB hb hf
    have hc := coreClock_sharp h k (by omega)
    rw [← hk,Nat.pow_succ]
    omega
  | odd k t d hB hn hp hq hd =>
    have hc := odd_fatal_drain hB hp hq hd hf hN
    omega

-- A nonempty reachable path contains a final actual reset edge, not just
-- a prepared predecessor. The prefix clock is nonnegative.
theorem reach_last {h H : Nat} (hr : Reach h H) (hne : h≠H) :
    ∃ u c, Reach h u ∧ Edge u H c := by
  induction hr with
  | refl h => contradiction
  | @cons h u v c he hr ih =>
    by_cases hu : u=v
    · subst v
      exact ⟨h,c,Reach.refl h,he⟩
    · obtain ⟨w,d,hw,hd⟩ := ih hu
      exact ⟨w,d,Reach.cons he hw,hd⟩

theorem reachable_fatal_sharp {H N : Nat} (hr : Reach 2 H) (hb : Band H N) (hf : Fatal H N)
    (hN : 5≤N) : ∃ n, HaltsAfter machine n ∧ 34*4^N≤n+1 := by
  have hne : 2≠H := by
    have hp := pow_linear N
    unfold Fatal at hf
    omega
  obtain ⟨u,c,hr',he⟩ := reach_last hr hne
  obtain ⟨p,hp⟩ := reach_sound hr'
  have hc := last_edge_fatal_cost he hb hf hN
  have ht := terminalClock_sharp hf
  have hrun := join (join (join rootReset hp) (edge_sound he)) (fatalClock_sound hb hf)
  have hh : HaltsAt (PrimitiveClock.hr 0 z z) (19+p+c+terminalClock H N) := by
    constructor
    · rw [hrun]; rfl
    · rw [ticks_add,hrun]; rfl
  exact ⟨_,(halts_iff _).2 hh,by omega⟩

/-- At the final champion scale, one level earlier already beats the score.
    Requires only the generic checked upper bracket and the true fatal reach. -/
theorem preceding_fatal_beats {B C H N : Nat} (hc : C≤8*4^B) (hr : Reach 2 H)
    (hb : Band H N) (hf : Fatal H N) (hN : 5≤N) (hl : B≤N+1) :
    ∃ n, HaltsAfter machine n ∧ C<n+1 := by
  obtain ⟨n,hh,hn⟩ := reachable_fatal_sharp hr hb hf hN
  have hm := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide : 0<4) hl)
  rw [Nat.pow_succ] at hm
  have hp := Nat.one_le_pow N 4 (by decide)
  exact ⟨n,hh,by omega⟩

#print axioms sweepClock_exact
#print axioms reachable_fatal_sharp
#print axioms preceding_fatal_beats
end BB6.Agent10.PrimitiveClock
