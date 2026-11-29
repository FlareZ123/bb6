import F421PostSecondaryCFinish

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z E)
open F421TertiaryGuard

/-- C output has positive P length despite arbitrary exact-budget deletions. -/
theorem markedCrossLower (B carry : Nat) (cs : List PC) (hB : 1≤B) (hp : crossPGap B cs) :
    pLower 3 (drain (B-1) carry (dec cs)).1 := by
  induction cs generalizing B carry with
  | nil => simp [dec,drain,pLower]
  | cons c cs ih =>
    obtain ⟨hp,hq,ht⟩ := hp
    let d : PC := ⟨c.p-1,c.q⟩
    rw [show dec (c::cs)=d::dec cs from rfl]
    have hcap : 2*(B-1)+1=2*B-1 := by omega
    by_cases hz : c.p=2*B
    · have hd : d.p≤2*B-1 := by dsimp [d]; omega
      have hd' : (d.p+1)/2=B := by dsimp [d]; omega
      simpa only [drain,hcap,if_pos hd,hd',show B-1+B=2*B-1 by omega] using
        ih (2*B) (carry+c.q+B) (by omega) ht
    · have hs := hp.resolve_left hz
      have hd : ¬d.p≤2*B-1 := by dsimp [d]; omega
      have hi := ih (2*B) 0 (by omega) ht
      simp only [drain,hcap,if_neg hd]
      rcases he : drain (2*B-1) 0 (dec cs) with ⟨ds,H,r⟩
      rw [he] at hi
      exact pLowerCons 3 _ ds (by change 3≤d.p-(2*B-1); dsimp [d]; omega) hi

/-- B output carries one positional Q-budget unit, independently of the
    gap theorem used to guard C. -/
theorem postABQBudget (a b x : Nat) (cs : List PC)
    (hg : sPrimary 1 a b cs) (hx : 4≤x) : QBudget 1 1 (postABParams a b x cs).2.2 := by
  obtain ⟨ha,hb,hp,hq,hlen⟩ := hg
  have hA := sDrainA 0 1 1 0 cs (by decide) (by decide) (by decide) (by decide) (by simp) hp hq
  unfold postABParams
  rcases eA : drain 0 0 (dec cs) with ⟨as,A,rA⟩
  simp only [Nat.sub_self,Nat.one_mul,eA] at hA
  obtain ⟨_,hH,hpA,hqA,hlenA⟩ := hA
  have hpAlow := sPgoodLower 0 1 as (by decide) hpA
  have hpow := Nat.pow_le_pow_right (n:=2) (by decide) hlenA
  apply finishQBudget
  apply strictCrossOne
  · omega
  · exact hpAlow
  · exact qBudgetDouble 1 as hqA
  · change 2*2^as.length+2≤b+1+A+rA
    have hM : 2≤2^cs.length := Nat.pow_le_pow_right (n:=2) (by decide) hlen
    omega

/-- The first surviving C row and the rest of the C drain can be exposed
    without unfolding the large physical endpoint. -/
theorem markedCrossFirst (B : Nat) (c : PC) (cs : List PC) (hB : 1≤B) (hp : 2*B+3≤c.p) :
    drain (B-1) 0 (dec (c::cs)) =
      let (ds,H,r) := drain (2*B-1) 0 (dec cs)
      (⟨c.p-2*B,c.q+B⟩::ds,H,r) := by
  have hcap : 2*(B-1)+1=2*B-1 := by omega
  have hd : ¬ c.p-1≤2*B-1 := by omega
  change drain (B-1) 0 (⟨c.p-1,c.q⟩::dec cs)=_
  simp only [drain,hcap,if_neg hd]
  rcases he : drain (2*B-1) 0 (dec cs) with ⟨ds,H,r⟩
  simp only [Nat.add_zero]
  rw [show c.p-1-(2*B-1)=c.p-2*B by omega,show c.q+(B-1)+1=c.q+B by omega]

/-- Symbolic next odd-D crossing: the C separator is parsed as the final
    zero bit of a bridge, then a D turn, leaving the tail untouched. -/
theorem postCOdd (a b y : Nat) (c : PC) (cs : List PC) (U : List Bool)
    (hb : 2≤b) (hy : 2≤y) (hv : valid (c::cs)) :
    reaches 1 (rep P a++rep Q b++pw false (c::cs)++Z++rep Q (y-1)++U)
      (P++rep Q (a+1)++pw true (crossFar b c.p cs)++rep P c.q++E++rep Q (y-2)++U) := by
  have hc := hv c (by simp)
  have ht : valid cs := fun t ht => hv t (by simp [ht])
  have h := oddDCross a b c.p c.q cs [] ([true]++rep Q (y-2)++U) hb hc.1 (by omega) ht
  rw [wordCons]
  simp only [Bool.false_eq_true,ite_false,List.append_nil]
  have e : Z++rep Q (y-1)=[false]++Z++[true]++rep Q (y-2) := by
    rw [show y-1=1+(y-2) by omega,Regular.repAdd]
    rfl
  have eU := congrArg (· ++ U) e
  simp only [List.append_assoc] at eU h ⊢
  rw [eU]
  simpa [Regular.twistInputs,Regular.outputs,Q,E,List.append_assoc] using h

/-- The D crossing and full drain preserve an ordinary primary word with
    a new P tail separator; no giant numerical evaluation is involved. -/
theorem postCToD (a b y : Nat) (c : PC) (cs : List PC) (U : List Bool)
    (ha : 1≤a) (hb : 2*2^cs.length+2≤b) (hy : 2≤y) (hp : pLower 3 (c::cs))
    (hq : QBudget 2 1 (c::cs)) :
    let ds := strictFinish 1 (crossDirect b c.p cs)
    let H := 2^ds.length-1
    reaches (1+H)
      (rep P a++rep Q b++pw false (c::cs)++Z++rep Q (y-1)++U)
      (rep P (1+2*H)++rep Q (a+1+H)++pw false ds++rep P c.q++E++rep Q (y-2)++U) := by
  have hc := hp c (by simp)
  have ht : pLower 3 cs := fun t ht => hp t (by simp [ht])
  have hv := validOf _ hp 2 1 hq
  have h1 := postCOdd a b y c cs U (by omega) hy hv
  have hbudget : strictBudget 1 (crossDirect b c.p cs) := by
    apply strictCross
    · exact hc
    · exact ht
    · exact hq.2
    · simpa using hb
  have hd := strictDrain 1 (crossDirect b c.p cs) (by decide) hbudget
  let ds := strictFinish 1 (crossDirect b c.p cs)
  let H := 2^ds.length-1
  have eD : drain 0 0 (crossFar b c.p cs)=(ds,H,0) := by
    rw [crossFarEq]
    simpa [ds,H,finishLength] using hd.2
  have gD : guarded 0 (crossFar b c.p cs) := by rw [crossFarEq]; exact hd.1
  have h2 := drainReach 1 (a+1) _ ds H 0
    (rep P c.q++E++rep Q (y-2)++U) (by omega) gD eD
  simp only [show rep P 1=P from rfl,List.append_assoc,Nat.add_zero] at h2 h1
  have h := reachesTrans h1 h2
  simpa only [ds,H,List.append_assoc,Nat.add_assoc] using h

#print axioms markedCrossLower
#print axioms postABQBudget
#print axioms markedCrossFirst
#print axioms postCToD
end BB6Coverage.Agent41F421.EpochWords

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z E)
open F421TertiaryGuard

def postCParams (a b x : Nat) (cs : List PC) : Nat × Nat × List PC :=
  let (a',b',bs) := postABParams a b x cs
  let (ds,H,r) := drain 0 0 (dec bs)
  (a'+2+2*H,b'+1+H+r,ds)

theorem postCWord (a b x y : Nat) (cs : List PC) (xs : List TC) (U : List Bool) :
    postSecondaryCFinished a b x y cs xs U =
    let (a',b',ds) := postCParams a b x cs
    rep P a'++rep Q b'++pw false ds++Z++rep Q (y-1)++Regular.oddOutputs (sSegs xs)++P++U := by
  unfold postSecondaryCFinished postCParams
  rcases postABParams a b x cs with ⟨a',b',bs⟩
  rcases drain 0 0 (dec bs) with ⟨ds,H,r⟩
  rfl

/-- B's farthest row is determined by the original farthest row alone. -/
theorem postABFirst (a b x : Nat) (c : PC) (cs : List PC) (hp : 5≤c.p) (hx : 2≤x) :
    ∃ bs, (postABParams a b x (c::cs)).2.2=⟨c.q,x-1⟩::bs := by
  have h := markedCrossFirst 1 c cs (by decide) (by simpa using hp)
  simp only [Nat.sub_self,Nat.mul_one,show 2*1=2 by decide,show 2-1=1 by decide] at h
  rcases e : drain 1 0 (dec cs) with ⟨as,A,r⟩
  rw [e] at h
  unfold postABParams
  rw [h]
  simp only [crossDirect,strictFinish,Prod.snd,show 2*1-1=1 by decide]
  exact ⟨strictFinish 2 (crossDirect (b+1+A+r) (c.p-2) as), by
    rw [show c.q+1-1=c.q by omega,show x-1-1+1=x-1 by omega]⟩

/-- Expose the C survivor and its budgets using only the first B row,
    the global gap, and the one-unit B Q-budget. -/
theorem cDrainProps (a b : Nat) (c : PC) (bs : List PC)
    (hb : 2≤b) (hc : 5≤c.p) (hg : crossPGap 1 (c::bs)) (hq : QBudget 1 1 (c::bs)) :
    let (ds,H,r) := drain 0 0 (dec (c::bs))
    ∃ ts, ds=⟨c.p-2,c.q+1⟩::ts ∧ 1≤a+2+2*H ∧
      2*2^ts.length+2≤b+1+H+r ∧ pLower 3 ds ∧ QBudget 2 1 ds := by
  have hfirst := markedCrossFirst 1 c bs (by decide) (by simpa using hc)
  simp only [Nat.sub_self,show 2*1=2 by decide,show 2-1=1 by decide] at hfirst
  have hlow := markedCrossLower 1 0 (c::bs) (by decide) hg
  simp only [Nat.sub_self] at hlow
  have hq' := drainQ (dec (c::bs)) 1 1 1 0 0 (by decide) (by decide) (decQBudget 1 1 _ hq)
  rw [hfirst] at hlow hq' ⊢
  rcases e : drain 1 0 (dec bs) with ⟨ts,H,r⟩
  rw [e] at hlow hq'
  simp only [Prod.fst,Prod.snd,Nat.one_mul,List.length_cons,Nat.pow_succ] at hlow hq' ⊢
  refine ⟨ts,rfl,by omega,?_,hlow,hq'.1⟩
  have hh := hq'.2.2
  omega

/-- A source-independent interface to the fourth boundary drain. -/
theorem postCProps (a b x : Nat) (c : PC) (cs : List PC)
    (hp : 5≤c.p) (hc : 5≤c.q) (hx : 4≤x) (hg : sPrimary 1 a b (c::cs))
    (hb : b=3*2^(c::cs).length-1) (hq : crossQGap 3 1 (c::cs)) :
    let (a',b',ds) := postCParams a b x (c::cs)
    ∃ ts, ds=⟨c.q-2,x⟩::ts ∧ 1≤a' ∧
      2*2^ts.length+2≤b' ∧ pLower 3 ds ∧ QBudget 2 1 ds := by
  have hB := F421PostSecondarySeed.postABGap a b x (c::cs) hg hb hx hq
  have hQ := postABQBudget a b x (c::cs) hg hx
  have hlead : 2≤(postABParams a b x (c::cs)).2.1 := by
    unfold postABParams
    rcases drain 0 0 (dec (c::cs)) with ⟨as,A,r⟩
    simp only [Prod.snd,Prod.fst]
    omega
  obtain ⟨bs,hfirst⟩ := postABFirst a b x c cs hp (by omega)
  unfold postCParams
  rcases e : postABParams a b x (c::cs) with ⟨a',b',as⟩
  rw [e] at hB hQ hlead hfirst
  simp only [Prod.snd,Prod.fst] at hB hQ hlead hfirst
  subst as
  have h := cDrainProps a' b' ⟨c.q,x-1⟩ bs hlead hc hB hQ
  simp only at h
  rcases drain 0 0 (dec (⟨c.q,x-1⟩::bs)) with ⟨ds,H,r⟩
  simpa only [show x-1+1=x by omega] using h

#print axioms postCProps
end BB6Coverage.Agent41F421.EpochWords

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z E)
open F421TertiaryGuard

def postDCount (a b x : Nat) (cs : List PC) : Nat := 2^(postCParams a b x cs).2.2.length

def postDParams (a b x : Nat) (cs : List PC) : Nat × Nat × List PC × Nat :=
  let (a',b',ds) := postCParams a b x cs
  match ds with
  | [] => (0,0,[],0)
  | c::ts =>
    let es := strictFinish 1 (crossDirect b' c.p ts)
    let H := 2^es.length-1
    (1+2*H,a'+1+H,es,c.q)

def postSecondaryD (a b x y : Nat) (cs : List PC) (xs : List TC) (U : List Bool) : List Bool :=
  let (a',b',ds,x') := postDParams a b x cs
  rep P a'++rep Q b'++pw false ds++rep P x'++E++rep Q (y-2)++Regular.oddOutputs (sSegs xs)++P++U

theorem postDReach (a b x y : Nat) (cs : List PC) (xs : List TC) (U : List Bool)
    (hy : 2≤y)
    (hprops : let (a',b',ds) := postCParams a b x cs
      ∃ c ts, ds=c::ts ∧ 1≤a' ∧ 2*2^ts.length+2≤b' ∧ pLower 3 ds ∧ QBudget 2 1 ds) :
    reaches (postDCount a b x cs) (postSecondaryCFinished a b x y cs xs U) (postSecondaryD a b x y cs xs U) := by
  rw [postCWord]
  unfold postSecondaryD postDParams postDCount
  rcases e : postCParams a b x cs with ⟨a',b',ds⟩
  rw [e] at hprops
  obtain ⟨c,ts,he,ha,hb,hp,hq⟩ := hprops
  subst ds
  have h := postCToD a' b' y c ts (Regular.oddOutputs (sSegs xs)++P++U) ha hb hy hp hq
  have hlen : (strictFinish 1 (crossDirect b' c.p ts)).length=(c::ts).length := by
    rw [finishLength,←crossFarEq,crossLength]
    rfl
  have hpos : 0<2^(c::ts).length := Nat.pow_pos (by decide)
  simp only at h ⊢
  rw [hlen,show 1+(2^(c::ts).length-1)=2^(c::ts).length by omega] at h
  rw [hlen]
  simpa only [List.append_assoc] using h

#print axioms postDReach
end BB6Coverage.Agent41F421.EpochWords

namespace BB6Coverage.Agent41F421.EpochWords
open F421TertiaryGuard

theorem postCPropsExist (a b x : Nat) (c : PC) (cs : List PC)
    (hp : 5≤c.p) (hc : 5≤c.q) (hx : 4≤x) (hg : sPrimary 1 a b (c::cs))
    (hb : b=3*2^(c::cs).length-1) (hq : crossQGap 3 1 (c::cs)) :
    let (a',b',ds) := postCParams a b x (c::cs)
    ∃ c ts, ds=c::ts ∧ 1≤a' ∧ 2*2^ts.length+2≤b' ∧ pLower 3 ds ∧ QBudget 2 1 ds := by
  have h := postCProps a b x c cs hp hc hx hg hb hq
  rcases e : postCParams a b x (c::cs) with ⟨a',b',ds⟩
  rw [e] at h
  obtain ⟨ts,he,ha,hb,hp,hq⟩ := h
  exact ⟨_,ts,he,ha,hb,hp,hq⟩

theorem postCPropsAny (a b x : Nat) (cs : List PC)
    (hx : 4≤x) (hg : sPrimary 1 a b cs) (hb : b=3*2^cs.length-1) (hq : crossQGap 3 1 cs)
    (hfirst : ∃ c, cs.head?=some c ∧ 5≤c.p ∧ 5≤c.q) :
    let (a',b',ds) := postCParams a b x cs
    ∃ c ts, ds=c::ts ∧ 1≤a' ∧ 2*2^ts.length+2≤b' ∧ pLower 3 ds ∧ QBudget 2 1 ds := by
  obtain ⟨c,he,hp,hc⟩ := hfirst
  cases cs with
  | nil => simp at he
  | cons d ds =>
    simp only [List.head?_cons,Option.some.injEq] at he
    subst d
    exact postCPropsExist a b x c ds hp hc hx hg hb hq

end BB6Coverage.Agent41F421.EpochWords

namespace BB6Coverage.Agent41F421.Compressed
open BB6Coverage Agent31Pump Agent50Zipper EpochWords F421PostSecondarySeed
open F421TertiaryGuard

attribute [local irreducible] crossPGap crossQGap postABParams postSecondaryC postSecondaryCFinished postCCount postCParams postDCount postDParams postSecondaryD

theorem blankPostSecondaryD (m : Machine) (hm : compatible table m) :
    ∃ n pos, 24+seedBound+32750+2^8217+2+postCCount a b 1671166 cells+postDCount a b 1671166 cells≤n ∧ run m n blank = some
      (embed ⟨3,pos,postSecondaryD a b 1671166 229374 cells (sTailFinal firstTail) postSuffix,[true]⟩) := by
  obtain ⟨n,pos,hn,hr⟩ := blankPostSecondaryCFinished m hm
  have hb : b=3*2^cells.length-1 := by rw [cells_length]
  have hfirst : ∃ c, cells.head?=some c ∧ 5≤c.p ∧ 5≤c.q := ⟨⟨2818045,131073⟩,rfl,by decide,by decide⟩
  have hprops := postCPropsAny a b 1671166 cells (by decide) seedGuard hb seedQGap hfirst
  have hD := postDReach a b 1671166 229374 cells (sTailFinal firstTail) postSuffix (by decide) hprops
  obtain ⟨k,p,hk,hk'⟩ := followFrontier m hm n (postDCount a b 1671166 cells) pos _ _ hr hD
  exact ⟨k,p,Nat.le_trans (Nat.add_le_add_right hn _) hk,hk'⟩

#print axioms blankPostSecondaryD
end BB6Coverage.Agent41F421.Compressed
