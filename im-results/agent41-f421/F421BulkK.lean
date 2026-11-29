import F421BulkI

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z E)
open F421TertiaryGuard F421BulkProfile

theorem bulkKReach (is : List PC) (t y : Nat) (U : List Bool) (hM : 4≤2^is.length) (ht : 6*2^is.length-1≤t)
    (hy : 2≤y) (hi : bulk 15 7 1 is) :
    let M := 2^is.length
    let cs := is++[⟨2*M-1,t+3*M⟩,⟨20*M,64*M-3⟩]
    ∃ ks, ks.length=is.length ∧ bulk 14 7 1 ks ∧
      reaches (12*M) (rep P (40*M-1)++rep Q (36*M-1)++pw false cs++Z++rep Q (y-1)++U)
        (rep P (16*M-1)++rep Q (16*M-1)++pw false (ks++[⟨M-1,t+3*M⟩,⟨18*M,64*M-3⟩,⟨36*M,36*M-1⟩])++P++rep Q (y-2)++U) := by
  let M := 2^is.length
  let cs := is++[⟨2*M-1,t+3*M⟩,⟨20*M,64*M-3⟩]
  let ks := strictFinish 1 (roundInput 1 is)
  let ds := ks++[⟨M-1,t+3*M⟩,⟨18*M,64*M-3⟩,⟨36*M,36*M-1⟩]
  have hR := bulkRound 15 7 1 is (by decide) (by decide) (by decide) hi
  have hlen : 2^cs.length=4*M := by simp only [cs,List.length_append,List.length_cons,List.length_nil,Nat.pow_add]; change M*2^2=4*M; omega
  have hkl : ks.length=is.length := by simp [ks,finishLength,roundInputLength]
  have hp : pLower 3 cs := by
    intro d hd
    rcases List.mem_append.mp hd with hd|hd
    · have := bulkLower 15 7 1 is (by decide) hi d hd; omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl
      · change 3≤2*M-1; omega
      · change 3≤20*M; omega
  have hq : QBudget 2 1 cs := by
    apply qBudgetAppend 2 1 is
    · exact bulkQ 15 7 1 2 is (by decide) hi
    · rw [Nat.one_mul]
      exact ⟨by change 2+2*M≤t+3*M; omega,by change 2+2*(2*M)≤64*M-3; omega,trivial⟩
  let ws : List PC := [⟨3*M-2,t+2*M⟩,⟨22*M-1,62*M-3⟩,⟨44*M-1,32*M-1⟩]
  have heq : roundInput 1 cs++[⟨40*M-1+2^cs.length,36*M-1-2^cs.length⟩] = roundInput 1 is++ws := by
    rw [hlen,show 40*M-1+4*M=44*M-1 by omega,show 36*M-1-4*M=32*M-1 by omega]
    change roundInput 1 (is++_)++_=_
    rw [roundInputAppend,Nat.one_mul,List.append_assoc]
    congr 1
    simp only [ws,roundInput,List.cons_append,List.nil_append,List.cons.injEq,Cell.mk.injEq,and_true]
    omega
  have hWeak : strictBudget M ws := by
    exact ⟨by change 2*M+2≤3*M-2; omega,by change 2≤t+2*M; omega,
      by change 2*(2*M)+2≤22*M-1; omega,by change 2≤62*M-3; omega,
      by change 2*(2*(2*M))+2≤44*M-1; omega,by change 2≤32*M-1; omega,trivial⟩
  have hW := strictDrain M ws (by omega) hWeak
  have hW' : drain (M-1) 0 ws=([⟨M-1,t+3*M⟩,⟨18*M,64*M-3⟩,⟨36*M,36*M-1⟩],8*M-1,0) := by
    rw [hW.2]
    simp only [ws,strictFinish,List.length_cons,List.length_nil,Nat.pow_succ,Nat.pow_zero,Prod.mk.injEq,List.cons.injEq,Cell.mk.injEq,and_true]
    omega
  have hguard : guarded 0 (roundInput 1 cs++[⟨40*M-1+2^cs.length,36*M-1-2^cs.length⟩]) := by
    rw [heq]
    apply guardPrefix 1 _ _ (by decide) hR.1
    simpa only [roundInputLength,Nat.one_mul] using hW.1
  have hDrain : drain 0 0 (roundInput 1 cs++[⟨40*M-1+2^cs.length,36*M-1-2^cs.length⟩])=(ds,8*M-1,0) := by
    rw [heq]
    have h := strictPrefix 1 (roundInput 1 is) ws (by decide) hR.1
    simp only [Nat.sub_self,Nat.one_mul,roundInputLength] at h
    rw [h,hW']
  refine ⟨ks,hkl,hR.2,?_⟩
  cases hc : cs with
  | nil => simp [cs] at hc
  | cons c ts =>
    have hb : 2^(c::ts).length+2≤36*M-1 := by rw [←hc,hlen]; omega
    rw [hc] at hp hq hguard hDrain
    have hr := roundSource (40*M-1) (36*M-1) y c ts ds (8*M-1) 0 U (by omega) hb hy hp hq hguard hDrain
    simp only [←hc,hlen] at hr
    rw [show 4*M+1+(8*M-1)=12*M by omega,show 1+2*(8*M-1)=16*M-1 by omega,show 2*(4*M)+(8*M-1)+0=16*M-1 by omega] at hr
    change reaches (12*M) (rep P (40*M-1)++rep Q (36*M-1)++pw false cs++Z++rep Q (y-1)++U) _
    simpa only [ds,List.append_assoc] using hr

#print axioms bulkKReach
end BB6Coverage.Agent41F421.EpochWords
