import F421BulkCrossing

namespace BB6Coverage.Agent41F421.EpochWords
open F421TertiaryGuard F421BulkProfile

theorem bulkLower (p q B : Nat) (xs : List PC) (hB : 1≤B) (hg : bulk p q B xs) : pLower p xs := by
  induction xs generalizing B with
  | nil => simp [pLower]
  | cons c cs ih =>
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl|hd
    · have h := Nat.mul_le_mul_left p hB
      simp only [Nat.mul_one] at h
      exact Nat.le_trans h hg.1
    · exact ih (2*B) (by omega) hg.2.2 d hd

theorem bulkQ (p q B k : Nat) (xs : List PC) (hk : k≤q) (hg : bulk p q B xs) : QBudget k B xs := by
  induction xs generalizing B with
  | nil => trivial
  | cons c cs ih =>
    have h := Nat.mul_le_mul_right B hk
    exact ⟨by have := hg.2.1; omega,ih (2*B) hg.2.2⟩

theorem qBudgetAppend (k B : Nat) (xs ys : List PC) (hx : QBudget k B xs)
    (hy : QBudget k (B*2^xs.length) ys) : QBudget k B (xs++ys) := by
  induction xs generalizing B with
  | nil => simpa using hy
  | cons c cs ih =>
    exact ⟨hx.1,ih (2*B) hx.2 (by simpa only [List.length_cons,Nat.pow_succ,show B*(2^cs.length*2)=2*B*2^cs.length by ac_rfl] using hy)⟩

theorem qBudgetAppendInv (k B : Nat) (xs ys : List PC) (h : QBudget k B (xs++ys)) : QBudget k B xs ∧ QBudget k (B*2^xs.length) ys := by
  induction xs generalizing B with
  | nil => exact ⟨trivial,by simpa using h⟩
  | cons c cs ih =>
    obtain ⟨hx,hy⟩ := ih (2*B) h.2
    exact ⟨⟨h.1,hx⟩,by simpa only [List.length_cons,Nat.pow_succ,show B*(2^cs.length*2)=2*B*2^cs.length by ac_rfl] using hy⟩

theorem bulkRoundTail (zs : List PC) (t : Nat) (hM : 4≤2^zs.length) (ht : 6*2^zs.length-1≤t)
    (hg : bulk 21 5 1 zs) :
    let M := 2^zs.length
    let cs := zs++[⟨8*M-1,t+M⟩,⟨8*M,8*M-1⟩]
    ∃ es, es.length=zs.length ∧ bulk 20 5 1 es ∧
    (∀ c ts, cs=c::ts → strictFinish 1 (crossDirect (20*M-1) c.q (strictFinish 1 (crossDirect (24*M-1) c.p ts)))=
       es++[⟨7*M-1,t+M⟩,⟨6*M,8*M-1⟩,⟨12*M,24*M-1⟩]) := by
  let M := 2^zs.length
  let cs := zs++[⟨8*M-1,t+M⟩,⟨8*M,8*M-1⟩]
  let es := strictFinish 1 (roundInput 1 zs)
  have he := bulkRound 21 5 1 zs (by decide) (by decide) (by decide) hg
  have hel : es.length=zs.length := by simp [es,finishLength,roundInputLength]
  refine ⟨es,hel,he.2,?_⟩
  intro c ts hc
  have hP : pLower 1 cs := by
    intro d hd
    have hd' : d ∈ zs ∨ d ∈ ([⟨8*M-1,t+M⟩,⟨8*M,8*M-1⟩] : List PC) := List.mem_append.mp hd
    rcases hd' with hd'|hd'
    · have := bulkLower 21 5 1 zs (by decide) hg d hd'; omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hd'
      rcases hd' with rfl|rfl
      · change 1≤8*M-1; omega
      · change 1≤8*M; omega
  have hQ : QBudget 1 1 cs := by
    apply qBudgetAppend 1 1 zs
    · exact bulkQ 21 5 1 1 zs (by decide) hg
    · rw [Nat.one_mul]
      change QBudget 1 M _
      exact ⟨by change 2+1*M≤t+M; omega,by change 2+1*(2*M)≤8*M-1; omega,trivial⟩
  change cs=c::ts at hc
  rw [hc] at hP hQ
  have heq := roundCross (24*M-1) (20*M-1) 1 c ts (by decide) hP hQ
  simp only [Nat.sub_add_cancel (show 1≤c.q by have := hQ.1; omega),Nat.one_mul] at heq
  rw [heq,←hc]
  have hlen : 2^cs.length=4*M := by simp only [cs,List.length_append,List.length_cons,List.length_nil,Nat.pow_add]; change M*2^2=4*M; omega
  rw [hlen]
  change strictFinish 1 (roundInput 1 (zs++_)++_) = _
  rw [roundInputAppend,List.append_assoc,finishAppend,roundInputLength,Nat.one_mul]
  change es++strictFinish M (roundInput M [⟨8*M-1,t+M⟩,⟨8*M,8*M-1⟩]++[⟨20*M-1,24*M-1-4*M⟩])=_
  congr 1
  simp only [roundInput,List.cons_append,List.nil_append,strictFinish,List.cons.injEq,Cell.mk.injEq,and_true]
  omega

theorem bulkF (xs : List PC) (x : Nat) (hx : 7≤x) (hM : 4≤2^xs.length) (hg : bulk 12 24 1 xs) :
    let M := 2^xs.length
    let cs := xs++[⟨2*M,3*M-1⟩,⟨8*M,6*M-1⟩]
    ∃ fs t, fs.length=xs.length ∧ bulk 18 6 1 fs ∧ 6*M-1≤t ∧
      postFParams (8*M-1) (12*M-1) x cs=(32*M-1,24*M-1,
        fs++[⟨5*M-1,t+2*M⟩,⟨2*M,10*M-1⟩,⟨4*M,28*M-1⟩]) := by
  let M := 2^xs.length
  let cs := xs++[⟨2*M,3*M-1⟩,⟨8*M,6*M-1⟩]
  obtain ⟨zs,t,hzl,hz,ht,hC⟩ := bulkC xs x hx hM hg
  have hMz : 2^zs.length=M := by rw [hzl]
  have hM' : 4≤2^zs.length := by omega
  have ht' : 6*2^zs.length-1≤t := by omega
  obtain ⟨es,hel,he,hR⟩ := bulkRoundTail zs t hM' ht' hz
  rw [hMz] at hR
  let fs := strictFinish 1 (dec es)
  have hfl : fs.length=xs.length := by simp [fs,finishLength,decLength,hel,hzl]
  have hf := bulkMark 20 5 1 es (by decide) (by decide) he
  refine ⟨fs,t,hfl,hf.2,ht,?_⟩
  unfold postFParams postEParams postDParams
  rw [hC]
  let ds := zs++[⟨8*M-1,t+M⟩,⟨8*M,8*M-1⟩]
  have hdl : 2^ds.length=4*M := by simp only [ds,List.length_append,List.length_cons,List.length_nil,Nat.pow_add,hMz]; omega
  cases hh : ds with
  | nil => simp [ds] at hh
  | cons c ts =>
    have hpowD : 2^(strictFinish 1 (crossDirect (24*M-1) c.p ts)).length=4*M := by
      rw [finishLength,←crossFarEq,crossLength,←List.length_cons,←hh,hdl]
    change _ = (32*M-1,24*M-1,fs++[⟨5*M-1,t+2*M⟩,⟨2*M,10*M-1⟩,⟨4*M,28*M-1⟩])
    rw [show zs++([⟨8*M-1,t+M⟩,⟨8*M,8*M-1⟩] : List PC)=c::ts from hh]
    dsimp [M] at hpowD
    simp only [hpowD]
    change _ = (32*M-1,24*M-1,fs++[⟨5*M-1,t+2*M⟩,⟨2*M,10*M-1⟩,⟨4*M,28*M-1⟩])
    rw [show 16*2^xs.length-1+1+(4*M-1)=20*M-1 by dsimp [M]; omega,hR c ts hh]
    have hpowE : 2^(es++([⟨7*M-1,t+M⟩,⟨6*M,8*M-1⟩,⟨12*M,24*M-1⟩] : List PC)).length=8*M := by
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.pow_add,hel,hMz]; omega
    rw [hpowE,decAppend,finishAppend,decLength,hel,hMz,Nat.one_mul]
    have htE : strictFinish M (dec [⟨7*M-1,t+M⟩,⟨6*M,8*M-1⟩,⟨12*M,24*M-1⟩])=
      [⟨5*M-1,t+2*M⟩,⟨2*M,10*M-1⟩,⟨4*M,28*M-1⟩] := by
      simp only [dec,List.map_cons,List.map_nil,strictFinish,List.cons.injEq,Cell.mk.injEq,and_true]
      omega
    rw [htE]
    have hpowF : 2^(fs++([⟨5*M-1,t+2*M⟩,⟨2*M,10*M-1⟩,⟨4*M,28*M-1⟩] : List PC)).length=8*M := by
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.pow_add,hfl]; change M*2^3=8*M; omega
    change (1+2*(8*M-1)+2+2*(2^(fs++([⟨5*M-1,t+2*M⟩,⟨2*M,10*M-1⟩,⟨4*M,28*M-1⟩] : List PC)).length-1),
      1+2*(4*M-1)+1+(8*M-1)+1+(2^(fs++([⟨5*M-1,t+2*M⟩,⟨2*M,10*M-1⟩,⟨4*M,28*M-1⟩] : List PC)).length-1),_)=_
    rw [hpowF]
    simp only [Prod.mk.injEq]
    exact ⟨by omega,by omega,rfl⟩

#print axioms bulkF
end BB6Coverage.Agent41F421.EpochWords
