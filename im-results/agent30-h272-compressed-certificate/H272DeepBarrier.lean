import H272BarrierObstruction

namespace H272DeepBarrier
open H272RankBound H272Affine H272DRun H272EndpointRLE H272BarrierObstruction

/-- Every arithmetic move changes rank by at most twenty. -/
theorem step_rank_upper {a b a' b' r : Int} (h : aStep a b = some (a',b',r)) :
    a'+b' ≤ a+b+20 := by
  unfold aStep at h
  repeat' first | split at h | contradiction
  all_goals simp only [Option.some.injEq,Prod.mk.injEq] at h
  all_goals omega

theorem reach_rank_upper {a b a' b' n r : Int} (h : Reach a b a' b' n r) :
    a'+b' ≤ a+b+20*n := by
  induction h with
  | refl => omega
  | step hs ht ih => have hr := step_rank_upper hs; omega

def preSeed (k : Nat) : State := (22,84*(2:Int)^k-45-6*(k:Int))
def preMid (k : Nat) : State := (56*(2:Int)^k-6,28*(2:Int)^k-14-3*(k:Int))

theorem preSeed_inv (k : Nat) : H272RankBound.Inv (preSeed k).1 (preSeed k).2 := by
  have hp := pow2_ge k
  simp [preSeed,H272RankBound.Inv]
  omega

theorem preMid_eq (k : Nat) : dState (preSeed k) (k+1) = preMid k := by
  simp [dState,preSeed,preMid,Int.pow_succ]
  constructor <;> omega

theorem preSeed_path (k : Nat) : Rch (preSeed k) (preMid k) := by
  have hp := pow2_ge k
  have hb : 1 ≤ (dState (preSeed k) (k+1)).2 := by
    rw [preMid_eq]
    simp [preMid]
    omega
  rw [dState_succ] at hb
  rw [←preMid_eq]
  exact d_path_succ _ (by simp [preSeed]) k (by omega)

theorem preMid_reset (k : Nat) (hk : (k:Int)%4=0) : Rch (preMid k) (seed k) := by
  have hp := pow2_ge k
  have hg : H272EndpointRLE.guard .X (preMid k) = true := by
    simp [H272EndpointRLE.guard,preMid]
    apply decide_eq_true; omega
  have h := one_numeric hg
  have he : applyLetter .X (preMid k) = seed k := by
    simp [applyLetter,preMid,seed]
    omega
  rw [he] at h
  exact h

/-- A seed from the nonhalting X-image family has a deep legal past inside
    the invariant. Thus a fixed-depth predecessor test plus rank and reset
    residue cannot establish universal termination. The past is prepared,
    not claimed reachable from the blank root. -/
theorem arbitrary_depth_obstruction (M : Int) (N : Nat) :
    ∃ s : State, ∃ b n r : Int,
      H272RankBound.Inv s.1 s.2 ∧ b%4=2 ∧ M < 22+b ∧ (N:Int) ≤ n ∧
      Reach s.1 s.2 22 b n r ∧ Unbounded (22,b) := by
  let k := 8*(M.toNat+N+1)
  have hp := pow2_ge k
  have hk : (k:Int)%4=0 := by simp [k]; omega
  have hr := rch_trans (preSeed_path k) (preMid_reset k hk)
  obtain ⟨n,r,hr⟩ := hr
  have hlen := reach_rank_upper hr
  have hlen' : (N:Int) ≤ n := by
    simp [seed,preSeed] at hlen
    dsimp [k] at hlen
    omega
  have hm : (seed k).2%4=2 := by simp [seed,k]; omega
  have hM : M < 22+(seed k).2 := by
    simp [seed]
    dsimp [k] at hp ⊢
    omega
  exact ⟨preSeed k,(seed k).2,n,r,preSeed_inv k,hm,hM,hlen',hr,seed_unbounded k⟩

#print axioms step_rank_upper
#print axioms arbitrary_depth_obstruction
end H272DeepBarrier
