import F421BoundaryRound

namespace BB6Coverage.Agent41F421.EpochWords
open F421TertiaryGuard F421BulkProfile

def crossPrefix (x : Nat) : List PC → List PC
  | [] => []
  | c::cs => ⟨c.q,x-1⟩::crossPrefix c.p cs

def lastP (x : Nat) : List PC → Nat
  | [] => x
  | c::cs => lastP c.p cs

theorem crossPrefixLength (x : Nat) (cs : List PC) : (crossPrefix x cs).length=cs.length := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih => simp [crossPrefix,ih]

theorem crossDirectAppend (b x : Nat) (xs ys : List PC) :
    crossDirect b x (xs++ys)=crossPrefix x xs++crossDirect b (lastP x xs) ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons c cs ih => simp [crossPrefix,lastP,crossDirect,ih]

theorem crossBulk (B x : Nat) (xs : List PC) (hB : 1≤B) (hx : 5*B≤x) (hx1 : B=1 → 6≤x) (hg : bulk 10 25 B xs) :
    bulk 23 4 B (strictFinish B (crossPrefix x xs)) ∧ 5*(B*2^xs.length)≤lastP x xs := by
  induction xs generalizing B x with
  | nil => simpa [crossPrefix,strictFinish,bulk,lastP] using hx
  | cons c cs ih =>
    obtain ⟨hp,hq,ht⟩ := hg
    obtain ⟨hb,hl⟩ := ih (2*B) c.p (by omega) (by omega) (by omega) ht
    have hx2 : 3*B+3≤x := by
      by_cases h : B=1
      · have := hx1 h
        omega
      · omega
    refine ⟨⟨by change 23*B≤c.q-(2*B-1); omega,by change 4*B+2≤x-1+B; omega,hb⟩,?_⟩
    simpa only [List.length_cons,Nat.pow_succ,lastP,show B*(2^cs.length*2)=2*B*2^cs.length by ac_rfl] using hl

theorem drainWeakA (M : Nat) (hM : 4≤M) :
    drain (M-1) 0 (dec [⟨2*M,3*M-1⟩,⟨8*M,6*M-1⟩])=([⟨4*M,12*M-2⟩],4*M-1,0) := by
  simp only [dec,List.map_cons,List.map_nil,drain]
  simp only [show 2*M-1≤2*(M-1)+1 by omega,ite_true,show (2*M-1+1)/2=M by omega,
    show ¬8*M-1≤2*(M-1+M)+1 by omega,ite_false]
  simp only [List.cons.injEq,Cell.mk.injEq,Prod.mk.injEq,List.nil_append,and_true]
  omega

theorem drainWeakC (M t : Nat) (hM : 4≤M) :
    drain (M-1) 0 (dec [⟨10*M-1,t⟩,⟨12*M,6*M-1⟩])=([⟨8*M-1,t+M⟩,⟨8*M,8*M-1⟩],4*M-1,0) := by
  simp only [dec,List.map_cons,List.map_nil,drain]
  simp only [show ¬10*M-1-1≤2*(M-1)+1 by omega,ite_false,
    show ¬12*M-1≤2*(2*(M-1)+1)+1 by omega,ite_false]
  simp only [List.cons.injEq,Cell.mk.injEq,Prod.mk.injEq,and_true]
  omega

theorem bulkC (xs : List PC) (x : Nat) (hx : 7≤x) (hM : 4≤2^xs.length) (hg : bulk 12 24 1 xs) :
    let M := 2^xs.length
    let cs := xs++[⟨2*M,3*M-1⟩,⟨8*M,6*M-1⟩]
    ∃ zs t, zs.length=xs.length ∧ bulk 21 5 1 zs ∧ 6*M-1≤t ∧
      postCParams (8*M-1) (12*M-1) x cs=(16*M-1,24*M-1,zs++[⟨8*M-1,t+M⟩,⟨8*M,8*M-1⟩]) := by
  let M := 2^xs.length
  let as := strictFinish 1 (dec xs)
  let bs := strictFinish 1 (crossPrefix (x-1) as)
  let zs := strictFinish 1 (dec bs)
  let t := lastP (x-1) as-1+M
  have ha := bulkMark 12 24 1 xs (by decide) (by decide) hg
  have hal : as.length=xs.length := by simp [as,finishLength,decLength]
  have hb := crossBulk 1 (x-1) as (by decide) (by omega) (by omega) ha.2
  have hbl : bs.length=xs.length := by simp [bs,finishLength,crossPrefixLength,hal]
  have hz := bulkMark 23 4 1 bs (by decide) (by decide) hb.1
  have hzl : zs.length=xs.length := by simp [zs,finishLength,decLength,hbl]
  have ht : 6*M-1≤t := by
    have hh := hb.2
    rw [hal,Nat.one_mul] at hh
    dsimp [t,M]; omega
  refine ⟨zs,t,hzl,hz.2,ht,?_⟩
  unfold postCParams postABParams
  rw [decAppend]
  have eA := strictPrefix 1 (dec xs) (dec [⟨2*M,3*M-1⟩,⟨8*M,6*M-1⟩]) (by decide) ha.1
  simp only [Nat.sub_self,Nat.one_mul,decLength] at eA
  rw [drainWeakA M hM] at eA
  rw [eA]
  simp only [Nat.add_zero]
  rw [show 12*M-1+1+(4*M-1)=16*M-1 by omega, crossDirectAppend]
  rw [finishAppend,crossPrefixLength,hal,Nat.one_mul]
  change _ = (16*M-1,24*M-1,zs++[⟨8*M-1,t+M⟩,⟨8*M,8*M-1⟩])
  have eB : strictFinish M (crossDirect (16*M-1) (lastP (x-1) as) [⟨4*M,12*M-2⟩])=
      [⟨10*M-1,t⟩,⟨12*M,6*M-1⟩] := by
    simp only [crossDirect,strictFinish,List.cons.injEq,Cell.mk.injEq,and_true,t]
    omega
  rw [eB]
  change (let (ds,H,r) := drain 0 0 (dec (bs++([⟨10*M-1,t⟩,⟨12*M,6*M-1⟩] : List PC)));
    (1+2*(2^(bs++([⟨10*M-1,t⟩,⟨12*M,6*M-1⟩] : List PC)).length-1)+2+2*H,
    8*M-1+2+2*(4*M-1)+1+(2^(bs++([⟨10*M-1,t⟩,⟨12*M,6*M-1⟩] : List PC)).length-1)+1+H+r,ds))=_
  have hBpow : 2^(bs++([⟨10*M-1,t⟩,⟨12*M,6*M-1⟩] : List PC)).length=4*M := by
    simp only [List.length_append,hbl,List.length_cons,List.length_nil, Nat.pow_add]; change M*2^2=4*M; omega
  rw [hBpow,decAppend]
  have eC := strictPrefix 1 (dec bs) (dec [⟨10*M-1,t⟩,⟨12*M,6*M-1⟩]) (by decide) hz.1
  simp only [Nat.sub_self,Nat.one_mul,decLength,hbl] at eC
  rw [drainWeakC M t hM] at eC
  rw [eC]
  simp only [Prod.mk.injEq, and_true]
  exact ⟨by omega,by omega,rfl⟩

#print axioms bulkC
end BB6Coverage.Agent41F421.EpochWords
