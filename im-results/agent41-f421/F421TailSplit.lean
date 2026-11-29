import F421BulkNSeed

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z E)
open F421DrainPlan (Row)

/-- A full-width power-of-two guard supplies one extra P unit at every row.
    The carry one below that power clears exactly the non-final marks. -/
theorem finishAllButLast (cs : List PC) (hn : cs≠[])
    (hg : F421StrictCarryPlan.good (2^(cs.length-1)) (MergedDrain.rows true cs)) :
    ∃ ys d, F421StrictCarryPlan.finish (2^(cs.length-1)-1) (MergedDrain.rows true cs) =
      MergedDrain.rows false ys++[MergedDrain.toRow true d] ∧
      (∀ x∈ys, 2≤x.p ∧ 2≤x.q) ∧ 2≤d.p ∧ 2≤d.q ∧ ys.length+1=cs.length := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    cases cs with
    | nil =>
      change 1<c.p ∧ 2≤c.q ∧ _ at hg
      refine ⟨[],c,?_,by simp,by omega,hg.2.1,by simp⟩
      simp [F421StrictCarryPlan.finish_zero,MergedDrain.rows]
    | cons d ds =>
      let B := 2^ds.length
      have hB : 1≤B := Nat.pow_pos (by decide)
      have hpow : 2^((c::d::ds).length-1)=2*B := by
        simp only [List.length_cons,Nat.add_sub_cancel,Nat.pow_succ,B,Nat.mul_comm]
      have hpow' : 2^((d::ds).length-1)=B := by simp [B]
      rw [hpow] at hg
      change 2*B<c.p ∧ 2≤c.q ∧ F421StrictCarryPlan.good (2*B-(2*B+1)/2) (MergedDrain.rows true (d::ds)) at hg
      have hg' : F421StrictCarryPlan.good B (MergedDrain.rows true (d::ds)) := by
        simpa only [show 2*B-(2*B+1)/2=B by omega] using hg.2.2
      obtain ⟨ys,z,hf,hv,hp,hq,hl⟩ := ih (by simp) (by simpa only [hpow'] using hg')
      rw [hpow'] at hf
      let x : PC := ⟨c.p-(2*B-1),c.q+B⟩
      refine ⟨x::ys,z,?_,?_,hp,hq,?_⟩
      · rw [hpow]
        change ⟨c.p-(2*B-1),c.q+((2*B-1+1)/2),decide ((2*B-1+1)%2=1)⟩::
            F421StrictCarryPlan.finish (2*B-1-(2*B-1+1)/2) (MergedDrain.rows true (d::ds)) = _
        rw [show (2*B-1+1)/2=B by omega,show (2*B-1+1)%2=0 by omega,show 2*B-1-B=B-1 by omega,hf]
        rfl
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact ⟨by dsimp [x]; omega,by dsimp [x]; omega⟩
        · exact hv y hy
      · simp only [List.length_cons] at hl ⊢; omega

#print axioms finishAllButLast
end BB6Coverage.Agent41F421.EpochWords
