import F421BulkF

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z E)
open F421TertiaryGuard F421BulkProfile

theorem roundSource (a b y : Nat) (c : PC) (cs ds : List PC) (H r : Nat) (U : List Bool)
    (ha : 1≤a) (hb : 2^(c::cs).length+2≤b) (hy : 2≤y)
    (hp : pLower 3 (c::cs)) (hq : QBudget 2 1 (c::cs))
    (hg : guarded 0 (roundInput 1 (c::cs)++[⟨a+2^(c::cs).length,b-2^(c::cs).length⟩]))
    (he : drain 0 0 (roundInput 1 (c::cs)++[⟨a+2^(c::cs).length,b-2^(c::cs).length⟩])=(ds,H,r)) :
    let N := 2^(c::cs).length
    reaches (N+1+H) (rep P a++rep Q b++pw false (c::cs)++Z++rep Q (y-1)++U)
      (rep P (1+2*H)++rep Q (2*N+H+r)++pw false ds++P++rep Q (y-2)++U) := by
  let N := 2^(c::cs).length
  let ps := strictFinish 1 (crossDirect b c.p cs)
  have hpos : 1≤N := Nat.pow_pos (by decide)
  have hb' : 2*2^cs.length+2≤b := by simpa only [List.length_cons,Nat.pow_succ,Nat.mul_comm 2] using hb
  have hd := postCToD a b y c cs U ha hb' hy hp hq
  have hlen : 2^ps.length=N := by dsimp [ps,N]; rw [finishLength,←crossFarEq,crossLength]
  change reaches (1+(2^ps.length-1)) _ (rep P (1+2*(2^ps.length-1))++rep Q (a+1+(2^ps.length-1))++pw false ps++rep P c.q++E++rep Q (y-2)++U) at hd
  rw [hlen,show 1+(N-1)=N by omega,show 1+2*(N-1)=2*N-1 by omega,show a+1+(N-1)=a+N by omega] at hd
  have hdBudget := strictCross b c.p 1 cs (hp c (by simp)) (fun d hd=>hp d (by simp [hd])) hq.2 (by simpa using hb')
  have hv := validOf ps (finishLower 1 _ (by decide) hdBudget) 1 1 (finishQBudget 1 _ hdBudget)
  have hcq : 1≤c.q := by have := hq.1; omega
  have hE := oddECross (2*N-1) (a+N) c.q ps (rep Q (y-2)++U) (by omega) hcq hv
  have hQ1 : QBudget 1 1 (c::cs) := by
    have mono : ∀ B xs, QBudget 2 B xs → QBudget 1 B xs := by
      intro B xs
      induction xs generalizing B with
      | nil => intro; trivial
      | cons d ds ih => intro h; exact ⟨by have := h.1; omega,ih (2*B) h.2⟩
    exact mono 1 _ hq
  have hCross := roundCross b (a+N) 1 c cs (by decide) (fun d hd=>Nat.le_trans (by decide) (hp d hd)) hQ1
  simp only [Nat.sub_add_cancel hcq,Nat.one_mul] at hCross
  rw [crossFarEq] at hE
  change crossDirect (a+N) c.q ps = _ at hCross
  rw [hCross,show 2*N-1+1=2*N by omega] at hE
  have hDr := drainReach 1 (2*N) (roundInput 1 (c::cs)++[⟨a+N,b-N⟩]) ds H r (P++rep Q (y-2)++U) (by omega) hg he
  simp only [show rep P 1=P from rfl,List.append_assoc] at hd hE hDr ⊢
  exact reachesTrans (reachesTrans hd hE) hDr

theorem weakH (M t : Nat) (hM : 4≤M) (ht : 6*M-1≤t) :
    let ts : List PC := roundInput M [⟨5*M-1,t+2*M⟩,⟨2*M,10*M-1⟩,⟨4*M,28*M-1⟩]++[⟨40*M-1,16*M-1⟩]
    guarded (M-1) ts ∧ drain (M-1) 0 ts=([⟨4*M-1,t+2*M⟩,⟨24*M,62*M-3⟩],16*M-1,0) := by
  let ws : List PC := [⟨6*M-2,t+M⟩,⟨4*M-1,8*M-1⟩,⟨8*M-1,24*M-1⟩,⟨40*M-1,16*M-1⟩]
  have he : roundInput M [⟨5*M-1,t+2*M⟩,⟨2*M,10*M-1⟩,⟨4*M,28*M-1⟩]++[⟨40*M-1,16*M-1⟩]=ws := by
    simp only [ws,roundInput,List.cons_append,List.nil_append,List.cons.injEq,Cell.mk.injEq,and_true]
    omega
  rw [he]
  have h1 : min (6*M-2) (2*(M-1)+1)=2*M-1 := by omega
  have h2 : M-1+(2*M-1+1)/2=2*M-1 := by omega
  have h3 : min (4*M-1) (2*(2*M-1)+1)=4*M-1 := by omega
  have h4 : 2*M-1+(4*M-1+1)/2=4*M-1 := by omega
  have h5 : min (8*M-1) (2*(4*M-1)+1)=8*M-1 := by omega
  have h6 : 4*M-1+(8*M-1+1)/2=8*M-1 := by omega
  constructor
  · simp only [ws,MergedDrain.guarded,h1,h2,h3,h4,h5,h6]
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
  · unfold ws
    rw [drain,if_neg (show ¬6*M-2≤2*(M-1)+1 by omega),show 2*(M-1)+1=2*M-1 by omega]
    rw [drain,if_pos (show 4*M-1≤2*(2*M-1)+1 by omega),show (4*M-1+1)/2=2*M by omega]
    dsimp only
    rw [show 2*M-1+2*M=4*M-1 by omega]
    rw [drain,if_pos (show 8*M-1≤2*(4*M-1)+1 by omega),show (8*M-1+1)/2=4*M by omega]
    dsimp only
    rw [show 4*M-1+4*M=8*M-1 by omega]
    rw [drain,if_neg (show ¬40*M-1≤2*(8*M-1)+1 by omega)]
    simp only [drain,Prod.mk.injEq,List.cons.injEq,Cell.mk.injEq,and_true]
    omega

theorem bulkHReach (fs : List PC) (t y : Nat) (U : List Bool) (hM : 4≤2^fs.length) (ht : 6*2^fs.length-1≤t)
    (hy : 2≤y) (hf : bulk 18 6 1 fs) :
    let M := 2^fs.length
    let cs := fs++[⟨5*M-1,t+2*M⟩,⟨2*M,10*M-1⟩,⟨4*M,28*M-1⟩]
    ∃ hs, hs.length=fs.length ∧ bulk 17 6 1 hs ∧
      reaches (24*M) (rep P (32*M-1)++rep Q (24*M-1)++pw false cs++Z++rep Q (y-1)++U)
        (rep P (32*M-1)++rep Q (32*M-1)++pw false (hs++[⟨4*M-1,t+2*M⟩,⟨24*M,62*M-3⟩])++P++rep Q (y-2)++U) := by
  let M := 2^fs.length
  let cs := fs++[⟨5*M-1,t+2*M⟩,⟨2*M,10*M-1⟩,⟨4*M,28*M-1⟩]
  let hs := strictFinish 1 (roundInput 1 fs)
  let ds := hs++[⟨4*M-1,t+2*M⟩,⟨24*M,62*M-3⟩]
  have hR := bulkRound 18 6 1 fs (by decide) (by decide) (by decide) hf
  have hlen : 2^cs.length=8*M := by simp only [cs,List.length_append,List.length_cons,List.length_nil,Nat.pow_add]; change M*2^3=8*M; omega
  have hsl : hs.length=fs.length := by simp [hs,finishLength,roundInputLength]
  have hp : pLower 3 cs := by
    intro d hd
    rcases List.mem_append.mp hd with hd|hd
    · have := bulkLower 18 6 1 fs (by decide) hf d hd; omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl
      · change 3≤5*M-1; omega
      · change 3≤2*M; omega
      · change 3≤4*M; omega
  have hq : QBudget 2 1 cs := by
    apply qBudgetAppend 2 1 fs
    · exact bulkQ 18 6 1 2 fs (by decide) hf
    · rw [Nat.one_mul]
      exact ⟨by change 2+2*M≤t+2*M; omega,by change 2+2*(2*M)≤10*M-1; omega,by change 2+2*(2*(2*M))≤28*M-1; omega,trivial⟩
  have heq : roundInput 1 cs++[⟨32*M-1+2^cs.length,24*M-1-2^cs.length⟩] =
      roundInput 1 fs++(roundInput M [⟨5*M-1,t+2*M⟩,⟨2*M,10*M-1⟩,⟨4*M,28*M-1⟩]++[⟨40*M-1,16*M-1⟩]) := by
    rw [hlen,show 32*M-1+8*M=40*M-1 by omega,show 24*M-1-8*M=16*M-1 by omega]
    change roundInput 1 (fs++_)++_=_
    rw [roundInputAppend,Nat.one_mul,List.append_assoc]
  have hW := weakH M t hM ht
  have hguard : guarded 0 (roundInput 1 cs++[⟨32*M-1+2^cs.length,24*M-1-2^cs.length⟩]) := by
    rw [heq]
    apply guardPrefix 1 _ _ (by decide) hR.1
    simpa only [roundInputLength,Nat.one_mul] using hW.1
  have hDrain : drain 0 0 (roundInput 1 cs++[⟨32*M-1+2^cs.length,24*M-1-2^cs.length⟩])=(ds,16*M-1,0) := by
    rw [heq]
    have h := strictPrefix 1 (roundInput 1 fs) (roundInput M [⟨5*M-1,t+2*M⟩,⟨2*M,10*M-1⟩,⟨4*M,28*M-1⟩]++[⟨40*M-1,16*M-1⟩]) (by decide) hR.1
    simp only [Nat.sub_self,Nat.one_mul,roundInputLength] at h
    rw [h,hW.2]
  refine ⟨hs,hsl,hR.2,?_⟩
  cases hc : cs with
  | nil => simp [cs] at hc
  | cons c ts =>
    have hb : 2^(c::ts).length+2≤24*M-1 := by rw [←hc,hlen]; omega
    rw [hc] at hp hq hguard hDrain
    have hr := roundSource (32*M-1) (24*M-1) y c ts ds (16*M-1) 0 U (by omega) hb hy hp hq hguard hDrain
    simp only [←hc,hlen] at hr
    rw [show 8*M+1+(16*M-1)=24*M by omega,show 1+2*(16*M-1)=32*M-1 by omega,show 2*(8*M)+(16*M-1)+0=32*M-1 by omega] at hr
    change reaches (24*M) (rep P (32*M-1)++rep Q (24*M-1)++pw false cs++Z++rep Q (y-1)++U) _
    simpa only [ds,List.append_assoc] using hr

#print axioms roundSource
#print axioms bulkHReach
end BB6Coverage.Agent41F421.EpochWords
