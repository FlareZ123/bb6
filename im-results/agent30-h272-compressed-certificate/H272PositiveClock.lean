import H272DeepBarrier

namespace H272PositiveClock
open H272RankBound H272Affine H272BarrierObstruction H272DeepBarrier

/-- Each legal arithmetic transition consumes at least one primitive step,
    as measured by the telescoping clock equation in the source map. -/
theorem step_clock_lower {a b a' b' r : Int} (hi : H272RankBound.Inv a b)
    (h : aStep a b = some (a',b',r)) : 6 ≤ 2*(a'*a'-a*a)+r := by
  obtain ⟨ha2,ha,hb⟩ := hi
  unfold aStep at h
  repeat' first | split at h | contradiction
  all_goals simp only [Option.some.injEq,Prod.mk.injEq] at h
  all_goals obtain ⟨rfl,rfl,rfl⟩ := h
  have haa : 0 ≤ a*a := Int.mul_nonneg (by omega) (by omega)
  have hbb : 0 ≤ b*b := Int.mul_nonneg (by omega) (by omega)
  all_goals have haa : 0 ≤ a*a := Int.mul_nonneg (by omega) (by omega)
  all_goals have hbb : 0 ≤ b*b := Int.mul_nonneg (by omega) (by omega)
  all_goals simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm a 2 a,Int.mul_left_comm b 2 b,Int.mul_comm b a]
  all_goals omega

theorem reach_clock_lower {a b a' b' n r : Int} (hi : H272RankBound.Inv a b)
    (h : Reach a b a' b' n r) : 6*n ≤ 2*(a'*a'-a*a)+r := by
  induction h with
  | refl => simp
  | step hs ht ih =>
    have hc := step_clock_lower hi hs
    have ht' := ih (step_inv hi hs)
    omega

/-- An unbounded rank certificate forces arbitrarily large primitive clocks;
    source-level nonhalting then follows from the source macro simulation. -/
theorem unbounded_clock {s : State} (hi : H272RankBound.Inv s.1 s.2) (h : Unbounded s)
    (M : Int) : ∃ t : State, ∃ n r : Int,
      Reach s.1 s.2 t.1 t.2 n r ∧ 6*M < 2*(t.1*t.1-s.1*s.1)+r := by
  obtain ⟨t,ht,hr⟩ := h (rank s+20*M)
  obtain ⟨n,r,ht⟩ := ht
  have hu := reach_rank_upper ht
  have hc := reach_clock_lower hi ht
  unfold rank at hr
  exact ⟨t,n,r,ht,by omega⟩

#print axioms step_clock_lower
#print axioms unbounded_clock
end H272PositiveClock
