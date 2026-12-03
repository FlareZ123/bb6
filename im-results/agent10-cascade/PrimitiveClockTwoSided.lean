import PrimitiveClockThreshold
namespace BB6.Agent10.PrimitiveClock
open BB6Coverage

theorem W_lower (k : Nat) : 48*4^k≤W k := by
  have ha := A_eq k
  have hp := Nat.one_le_pow k 2 (by decide)
  have he : 4^k=2^k*2^k := by rw [← Nat.mul_pow]
  rw [he]
  unfold W
  generalize 2^k=p at ha hp ⊢
  have hA : A k=4*p-2 := by omega
  have hmul := Nat.mul_le_mul_right p hp
  have hh : 4*A k*A k+12*A k+12+16*p=64*p*p+4 := by
    have heq : A k+2=4*p := ha
    have hsq := congrArg (fun x : Nat => 4*x*x) heq
    have h1 : 4*(A k+2)*(A k+2)=4*A k*A k+16*A k+16 := by grind
    have h2 : 4*(4*p)*(4*p)=64*p*p := by grind
    rw [h1,h2] at hsq
    omega
  have hmul' : 16*p≤16*(p*p) := Nat.mul_le_mul_left 16 (by simpa using hmul)
  simp only [Nat.mul_assoc] at *
  omega

theorem sweepClock_lower (k : Nat) : 16*4^k≤sweepClock k+16 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hw := W_lower k
    rw [sweepClock,Nat.pow_succ]
    omega

theorem terminalClock_lower (h k : Nat) : 16*4^k≤terminalClock h k+1 := by
  have hs := sweepClock_lower k
  unfold terminalClock
  omega

theorem reach_sound {h H : Nat} (hr : Reach h H) : ∃ c, ticks c (C h 1)=some (C H 1) := by
  induction hr with
  | refl h => exact ⟨0,rfl⟩
  | @cons h u v c he hr ih =>
    obtain ⟨d,hd⟩ := ih
    exact ⟨c+d,join (edge_sound he) hd⟩

/-- The arithmetic reachability condition is sufficient, not merely
    necessary, for a literal blank-start halt. Its primitive time includes
    the exact successful reset clocks and the final D0 query. -/
theorem reachable_fatal_halts {H N : Nat} (hr : Reach 2 H) (hb : Band H N) (hf : Fatal H N) :
    ∃ n, HaltsAfter machine n ∧ 16*4^N≤n+1 := by
  obtain ⟨c,hc⟩ := reach_sound hr
  have hp := join (join rootReset hc) (fatalClock_sound hb hf)
  have hn : HaltsAt (PrimitiveClock.hr 0 z z) (19+c+terminalClock H N) := by
    constructor
    · rw [hp]; rfl
    · rw [ticks_add,hp]; rfl
  have hl := terminalClock_lower H N
  exact ⟨_,(halts_iff _).2 hn,by omega⟩

theorem blank_fatal_two_sided (n : Nat) (hh : HaltsAfter machine n) :
    ∃ H N, Reach 2 H ∧ Band H N ∧ Fatal H N ∧ 16*4^N≤n+1 ∧ n+2≤scoreEnvelope N := by
  obtain ⟨H,N,hr,hb,hf,hupper⟩ := blank_fatal_bound n hh
  obtain ⟨m,hm,hlower⟩ := reachable_fatal_halts hr hb hf
  have he := halting_time_unique machine n m hh hm
  subst m
  exact ⟨H,N,hr,hb,hf,hlower,hupper⟩

theorem late_fatal_exceeds {H N L B : Nat} (hr : Reach 2 H) (hb : Band H N) (hf : Fatal H N)
    (hle : L≤N) (hB : B<16*4^L) : ∃ n, HaltsAfter machine n ∧ B<n+1 := by
  obtain ⟨n,hh,hl⟩ := reachable_fatal_halts hr hb hf
  have hm := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide : 0<4) hle)
  exact ⟨n,hh,by omega⟩

#print axioms terminalClock_lower
#print axioms reachable_fatal_halts
#print axioms blank_fatal_two_sided
#print axioms late_fatal_exceeds
end BB6.Agent10.PrimitiveClock
