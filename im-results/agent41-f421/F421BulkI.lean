import F421BulkHSeed

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z E)
open F421TertiaryGuard F421BulkProfile

theorem carrySecondMarked (a b y z r w s : Nat) (cs : List PC) (U : List Bool)
    (hb : 2≤b) (hy : 2≤y) (hz : 1≤z) (hr : 2≤r) (hw : 1≤w) (hv : valid cs) :
    reaches 1 (rep P a++rep Q b++pw false cs++P++rep Q y++rep P z++rep Q r++rep P w++Z++rep Q s++U)
      (rep P (a+2)++rep Q (b+1)++pw true (dec cs)++Z++rep Q y++rep P (z-1)++Z++rep Q r++rep P (w-1)++rep Q (s+1)++U) := by
  let ts := cs.reverse++[⟨1,y⟩,⟨z,r⟩]
  have ht : valid ts := by
    intro c hc
    simp only [ts,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with hc|rfl|rfl
    · exact hv c (List.mem_reverse.mp hc)
    · exact ⟨Nat.le_refl 1,hy⟩
    · exact ⟨hz,hr⟩
  have h := carryNear a b w ts (rep Q s++U) hb hw ht
  have hi : near false ts=pw false cs++P++rep Q y++rep P z++rep Q r := by
    rw [show ts=cs.reverse++[⟨1,y⟩,⟨z,r⟩] from rfl,nearAppend,nearRev]
    rw [show ([⟨1,y⟩,⟨z,r⟩] : List PC)=[⟨1,y⟩]++[⟨z,r⟩] from rfl,nearAppend,nearSingleton,nearSingleton]
    simp [rep,List.append_assoc]
  have ho : near true (dec ts)=pw true (dec cs)++Z++rep Q y++rep P (z-1)++Z++rep Q r := by
    rw [show ts=cs.reverse++[⟨1,y⟩,⟨z,r⟩] from rfl]
    simp only [dec,List.map_append,List.map_cons,List.map_nil]
    change near true (dec cs.reverse++[⟨0,y⟩,⟨z-1,r⟩])=_
    rw [nearAppend,decRev,nearRev]
    rw [show ([⟨0,y⟩,⟨z-1,r⟩] : List PC)=[⟨0,y⟩]++[⟨z-1,r⟩] from rfl,nearAppend,nearSingleton,nearSingleton]
    simp [rep,List.append_assoc,dec]
  rw [hi,ho] at h
  have hqr : Q++rep Q s=rep Q (s+1) := by
    change rep Q 1++rep Q s=_
    rw [←Regular.repAdd,Nat.add_comm]
  simpa only [List.append_assoc,←List.append_assoc Q,hqr] using h

theorem bulkIReach (hs : List PC) (t y z r w s : Nat) (U : List Bool)
    (hM : 4≤2^hs.length) (ht : 6*2^hs.length-1≤t)
    (hy : 2≤y) (hz : 1≤z) (hr : 2≤r) (hw : 1≤w) (hh : bulk 17 6 1 hs) :
    let M := 2^hs.length
    let cs := hs++[⟨4*M-1,t+2*M⟩,⟨24*M,62*M-3⟩]
    ∃ is, is.length=hs.length ∧ bulk 15 7 1 is ∧
      reaches (4*M) (rep P (32*M-1)++rep Q (32*M-1)++pw false cs++P++rep Q y++rep P z++rep Q r++rep P w++Z++rep Q s++U)
        (rep P (40*M-1)++rep Q (36*M-1)++pw false (is++[⟨2*M-1,t+3*M⟩,⟨20*M,64*M-3⟩])++Z++rep Q y++rep P (z-1)++Z++rep Q r++rep P (w-1)++rep Q (s+1)++U) := by
  let M := 2^hs.length
  let cs := hs++[⟨4*M-1,t+2*M⟩,⟨24*M,62*M-3⟩]
  let is := strictFinish 1 (dec hs)
  let ds := is++[⟨2*M-1,t+3*M⟩,⟨20*M,64*M-3⟩]
  have hI := bulkMark 17 6 1 hs (by decide) (by decide) hh
  have hil : is.length=hs.length := by simp [is,finishLength,decLength]
  have hv : valid cs := by
    intro d hd
    rcases List.mem_append.mp hd with hd|hd
    · exact validOf hs (fun d hd=>Nat.le_trans (by decide) (bulkLower 17 6 1 hs (by decide) hh d hd)) 6 1 (bulkQ 17 6 1 6 hs (by decide) hh) d hd
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl
      · exact ⟨by change 1≤4*M-1; omega,by change 2≤t+2*M; omega⟩
      · exact ⟨by change 1≤24*M; omega,by change 2≤62*M-3; omega⟩
  have hgTail : strictBudget M (dec [⟨4*M-1,t+2*M⟩,⟨24*M,62*M-3⟩]) := by
    exact ⟨by change 2*M+2≤4*M-1-1; omega,by change 2≤t+2*M; omega,
      by change 2*(2*M)+2≤24*M-1; omega,by change 2≤62*M-3; omega,trivial⟩
  have hTail := strictDrain M _ (by omega) hgTail
  have heTail : drain (M-1) 0 (dec [⟨4*M-1,t+2*M⟩,⟨24*M,62*M-3⟩])=([⟨2*M-1,t+3*M⟩,⟨20*M,64*M-3⟩],4*M-1,0) := by
    rw [hTail.2]
    simp only [dec,List.map_cons,List.map_nil,strictFinish,List.length_cons,List.length_nil,Nat.pow_succ,Nat.pow_zero,Prod.mk.injEq,List.cons.injEq,Cell.mk.injEq,and_true]
    omega
  have hguard : guarded 0 (dec cs) := by
    change guarded 0 (dec (hs++_))
    rw [decAppend]
    apply guardPrefix 1 _ _ (by decide) hI.1
    simpa only [decLength,Nat.one_mul] using hTail.1
  have hDrain : drain 0 0 (dec cs)=(ds,4*M-1,0) := by
    change drain 0 0 (dec (hs++_))=_
    rw [decAppend]
    have h := strictPrefix 1 (dec hs) (dec [⟨4*M-1,t+2*M⟩,⟨24*M,62*M-3⟩]) (by decide) hI.1
    simp only [Nat.sub_self,Nat.one_mul,decLength] at h
    rw [h,heTail]
  have h1 := carrySecondMarked (32*M-1) (32*M-1) y z r w s cs U (by omega) hy hz hr hw hv
  have h2 := drainReach (32*M-1+2) (32*M-1+1) (dec cs) ds (4*M-1) 0
    (Z++rep Q y++rep P (z-1)++Z++rep Q r++rep P (w-1)++rep Q (s+1)++U) (by omega) hguard hDrain
  simp only [List.append_assoc] at h1 h2
  have h := reachesTrans h1 h2
  rw [show 1+(4*M-1)=4*M by omega,show 32*M-1+2+2*(4*M-1)=40*M-1 by omega,show 32*M-1+1+(4*M-1)+0=36*M-1 by omega] at h
  exact ⟨is,hil,hI.2,by simpa only [cs,ds,List.append_assoc] using h⟩

#print axioms carrySecondMarked
#print axioms bulkIReach
end BB6Coverage.Agent41F421.EpochWords
