import F421WideGap

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q E)
open F421TertiaryGuard

theorem qFromWide (b x B : Nat) (cs : List PC) (hB : 1≤B) (hx : B+3≤x)
    (hp : pWideLower (2*B) cs) : QBudget 2 B (strictFinish B (crossDirect b x cs)) := by
  induction cs generalizing x B with
  | nil => exact ⟨by change 2+2*B≤x-1+B; omega,trivial⟩
  | cons c cs ih =>
    have h := hp.1
    refine ⟨by change 2+2*B≤x-1+B; omega,?_⟩
    exact ih c.p (2*B) (by omega) (by omega) hp.2

theorem postABLeading (a b x : Nat) (cs : List PC) :
    (postABParams a b x cs).1=1+2*(2^(postABParams a b x cs).2.2.length-1) := by
  unfold postABParams
  rcases drain 0 0 (dec cs) with ⟨as,A,r⟩
  rfl

/-- C's exact horizon implies a leading P budget, and the wide birth-gap
    invariant implies a positional P budget for every survivor. -/
theorem postCStrong (a b x : Nat) (cs : List PC) (hg : sPrimary 1 a b cs)
    (hb : b=3*2^cs.length-1) (hx : 4≤x) (hw : wideQ 3 1 cs) (hg' : crossQGap 3 1 cs) :
    let (a',b',ds) := postCParams a b x cs
    3*2^ds.length≤a' ∧ pWideLower 1 ds := by
  have hW := postABWide a b x cs hg hb hx hw
  have hG := F421PostSecondarySeed.postABGap a b x cs hg hb hx hg'
  have hQ := postABQBudget a b x cs hg hx
  have hL := postABLeading a b x cs
  unfold postCParams
  rcases e : postABParams a b x cs with ⟨a',b',bs⟩
  rw [e] at hW hG hQ hL
  have hP := markedWideLower 1 1 0 bs (by decide) (by decide) hW
  have hC := F421PostSecondarySeed.genericCGuard bs hG
  have hLen := drainQ (dec bs) 1 1 1 0 0 (by decide) (by decide) (decQBudget 1 1 bs hQ)
  simp only [Nat.sub_self] at hP
  rcases ed : drain 0 0 (dec bs) with ⟨ds,H,r⟩
  simp only
  rw [ed] at hP hC hLen ⊢
  simp only
  have hH := hC.2
  have hN := hLen.2.2
  simp only [Prod.fst,Prod.snd,Nat.one_mul] at hH hN hL hP
  have hpos : 0<2^bs.length := Nat.pow_pos (by decide)
  exact ⟨by omega,hP⟩

/-- D's exact crossed output has the stronger Q-budget required to cross
    the next E boundary while growing the primary by one row. -/
theorem dOutputStrong (a b : Nat) (c : PC) (cs : List PC) (ha : 3*2^(c::cs).length≤a)
    (hb : 2*2^cs.length+2≤b) (hp : pLower 3 (c::cs)) (hq : QBudget 2 1 (c::cs))
    (hw : pWideLower 1 (c::cs)) (hc : 4≤c.p) (hcq : 3≤c.q) :
    let ds := strictFinish 1 (crossDirect b c.p cs)
    let H := 2^ds.length-1
    1≤1+2*H ∧ 2*2^ds.length+2≤a+1+H ∧ pLower 3 ds ∧ QBudget 2 1 ds ∧ 3≤c.q := by
  have hpc := hp c (by simp)
  have hpt : pLower 3 cs := fun t ht => hp t (by simp [ht])
  have hbudget : strictBudget 1 (crossDirect b c.p cs) := strictCross b c.p 1 cs hpc hpt hq.2 (by simpa using hb)
  have hlen : (strictFinish 1 (crossDirect b c.p cs)).length=(c::cs).length := by
    rw [finishLength,←crossFarEq,crossLength]
    rfl
  have hpos : 0<2^(c::cs).length := Nat.pow_pos (by decide)
  exact ⟨by omega,by rw [hlen]; omega,finishLower 1 _ (by decide) hbudget,qFromWide b c.p 1 cs (by decide) (by omega) hw.2,hcq⟩

theorem postDStrong (a b x : Nat) (cs : List PC) (hg : sPrimary 1 a b cs)
    (hb : b=3*2^cs.length-1) (hx : 4≤x) (hw : wideQ 3 1 cs) (hg' : crossQGap 3 1 cs)
    (hfirst : ∃ c, cs.head?=some c ∧ 5≤c.p ∧ 6≤c.q) :
    let (a',b',ds,x') := postDParams a b x cs
    1≤a' ∧ 2*2^ds.length+2≤b' ∧ pLower 3 ds ∧ QBudget 2 1 ds ∧ 3≤x' := by
  have hstrong := postCStrong a b x cs hg hb hx hw hg'
  obtain ⟨c,he,hp,hq⟩ := hfirst
  cases cs with
  | nil => simp at he
  | cons d cs =>
    simp only [List.head?_cons,Option.some.injEq] at he
    subst d
    have hprops := postCProps a b x c cs hp (by omega) hx hg hb hg'
    unfold postDParams
    rcases e : postCParams a b x (c::cs) with ⟨a',b',ds⟩
    rw [e] at hstrong hprops
    obtain ⟨ts,he,ha,hb',hp',hq'⟩ := hprops
    subst ds
    exact dOutputStrong a' b' ⟨c.q-2,x⟩ ts hstrong.1 hb' hp' hq' hstrong.2 (by change 4≤c.q-2; omega) (by change 3≤x; omega)

/-- A full E return and strict drain across an arbitrary primary satisfying
    the strengthened D output invariant. -/
theorem postDToE (a b x : Nat) (cs : List PC) (U : List Bool)
    (ha : 1≤a) (hb : 2*2^cs.length+2≤b) (hx : 3≤x) (hp : pLower 3 cs) (hq : QBudget 2 1 cs) :
    let ds := strictFinish 1 (crossDirect b x cs)
    let H := 2^ds.length-1
    reaches (1+H) (rep P a++rep Q b++pw false cs++rep P x++E++U)
      (rep P (1+2*H)++rep Q (a+1+H)++pw false ds++P++U) := by
  have hv := validOf _ hp 2 1 hq
  have h1 := oddECross a b x cs U (by omega) (by omega) hv
  have hbudget := strictCrossOne b x 1 cs hx hp (qBudgetDouble 1 cs hq) (by simpa using hb)
  have hd := strictDrain 1 (crossDirect b x cs) (by decide) hbudget
  let ds := strictFinish 1 (crossDirect b x cs)
  let H := 2^ds.length-1
  have eD : drain 0 0 (crossFar b x cs)=(ds,H,0) := by
    rw [crossFarEq]
    simpa [ds,H,finishLength] using hd.2
  have gD : guarded 0 (crossFar b x cs) := by rw [crossFarEq]; exact hd.1
  have h2 := drainReach 1 (a+1) _ ds H 0 (P++U) (by omega) gD eD
  simp only [show rep P 1=P from rfl,List.append_assoc,Nat.add_zero] at h2 h1 ⊢
  exact reachesTrans h1 h2

def postECount (a b x : Nat) (cs : List PC) : Nat :=
  let (_,_,ds,_) := postDParams a b x cs
  2^(ds.length+1)

def postEParams (a b x : Nat) (cs : List PC) : Nat × Nat × List PC :=
  let (a',b',ds,x') := postDParams a b x cs
  let es := strictFinish 1 (crossDirect b' x' ds)
  let H := 2^es.length-1
  (1+2*H,a'+1+H,es)

def postSecondaryE (a b x y : Nat) (cs : List PC) (xs : List TC) (U : List Bool) : List Bool :=
  let (a',b',ds) := postEParams a b x cs
  rep P a'++rep Q b'++pw false ds++P++rep Q (y-2)++Regular.oddOutputs (sSegs xs)++P++U

theorem postEReach (a b x y : Nat) (cs : List PC) (xs : List TC) (U : List Bool)
    (hprops : let (a',b',ds,x') := postDParams a b x cs
      1≤a' ∧ 2*2^ds.length+2≤b' ∧ pLower 3 ds ∧ QBudget 2 1 ds ∧ 3≤x') :
    reaches (postECount a b x cs) (postSecondaryD a b x y cs xs U) (postSecondaryE a b x y cs xs U) := by
  unfold postECount postSecondaryD postSecondaryE postEParams
  rcases e : postDParams a b x cs with ⟨a',b',ds,x'⟩
  rw [e] at hprops
  obtain ⟨ha,hb,hp,hq,hx⟩ := hprops
  have h := postDToE a' b' x' ds (rep Q (y-2)++Regular.oddOutputs (sSegs xs)++P++U) ha hb hx hp hq
  have hlen : (strictFinish 1 (crossDirect b' x' ds)).length=ds.length+1 := by rw [finishLength,←crossFarEq,crossLength]
  have hpos : 0<2^(ds.length+1) := Nat.pow_pos (by decide)
  simp only at h ⊢
  rw [show 1+(2^(strictFinish 1 (crossDirect b' x' ds)).length-1)=2^(ds.length+1) by rw [hlen]; omega] at h
  simpa only [List.append_assoc] using h

#print axioms postCStrong
#print axioms postDStrong
#print axioms postDToE
#print axioms postEReach
end BB6Coverage.Agent41F421.EpochWords

namespace BB6Coverage.Agent41F421.Compressed
open BB6Coverage Agent31Pump Agent50Zipper EpochWords F421PostSecondarySeed
open F421TertiaryGuard

attribute [local irreducible] crossPGap crossQGap wideQ postABParams postSecondaryCFinished postCCount postCParams postDCount postDParams postSecondaryD postECount postEParams postSecondaryE

theorem blankPostSecondaryE (m : Machine) (hm : compatible table m) :
    ∃ n pos, 24+seedBound+32750+2^8217+2+postCCount a b 1671166 cells+postDCount a b 1671166 cells+postECount a b 1671166 cells≤n ∧ run m n blank = some
      (embed ⟨3,pos,postSecondaryE a b 1671166 229374 cells (sTailFinal firstTail) postSuffix,[true]⟩) := by
  obtain ⟨n,pos,hn,hr⟩ := blankPostSecondaryD m hm
  have hb : b=3*2^cells.length-1 := by rw [cells_length]
  have hfirst : ∃ c, cells.head?=some c ∧ 5≤c.p ∧ 6≤c.q := ⟨⟨2818045,131073⟩,rfl,by decide,by decide⟩
  have hprops := postDStrong a b 1671166 cells seedGuard hb (by decide) seedWide seedQGap hfirst
  have hE := postEReach a b 1671166 229374 cells (sTailFinal firstTail) postSuffix hprops
  obtain ⟨k,p,hk,hk'⟩ := followFrontier m hm n (postECount a b 1671166 cells) pos _ _ hr hE
  exact ⟨k,p,Nat.le_trans (Nat.add_le_add_right hn _) hk,hk'⟩

#print axioms blankPostSecondaryE
end BB6Coverage.Agent41F421.Compressed
