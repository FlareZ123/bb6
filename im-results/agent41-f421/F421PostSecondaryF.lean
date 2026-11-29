import F421PostSecondaryE

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z E)
open F421TertiaryGuard

/-- The first two protected rows are retained by A, B and C, with exact coordinates. -/
theorem postCFirstTwo (a b x : Nat) (c d : PC) (cs : List PC)
    (hc : 5≤c.p) (hd : 7≤d.p) (hq : 5≤c.q) (hr : 9≤d.q) (hx : 2≤x) :
    ∃ ts, (postCParams a b x (c::d::cs)).2.2 =
      ⟨c.q-2,x⟩::⟨d.q-5,c.p+1⟩::ts := by
  have hA1 := markedCrossFirst 1 c (d::cs) (by decide) (by omega)
  have hA2 := markedCrossFirst 2 d cs (by decide) (by omega)
  simp only [Nat.sub_self,show 2*1=2 by decide,show 2-1=1 by decide,show 2*2=4 by decide,show 4-1=3 by decide] at hA1 hA2
  rcases e : drain 3 0 (dec cs) with ⟨as,A,r⟩
  rw [hA2,e] at hA1
  unfold postCParams postABParams
  rw [hA1]
  simp only [crossDirect,strictFinish,show 2*1-1=1 by decide,show 2*1=2 by decide,show 2*2-1=3 by decide,show 2*2=4 by decide]
  let bs := strictFinish 4 (crossDirect (b+1+A+r) (d.p-4) as)
  have h1 : c.q+1-1=c.q := by omega
  have h2 : x-1-1+1=x-1 := by omega
  have h3 : d.q+2-3=d.q-1 := by omega
  have h4 : c.p-2-1+2=c.p-1 := by omega
  rw [h1,h2,h3,h4]
  change ∃ ts, (drain 0 0 (dec (⟨c.q,x-1⟩::⟨d.q-1,c.p-1⟩::bs))).1 = _
  have hC1 := markedCrossFirst 1 ⟨c.q,x-1⟩ (⟨d.q-1,c.p-1⟩::bs) (by decide) (by simpa using hq)
  have hC2 := markedCrossFirst 2 ⟨d.q-1,c.p-1⟩ bs (by decide) (by change 7≤d.q-1; omega)
  simp only [Nat.sub_self,show 2*1=2 by decide,show 2-1=1 by decide,show 2*2=4 by decide,show 4-1=3 by decide] at hC1 hC2
  rw [hC1,hC2]
  rcases drain 3 0 (dec bs) with ⟨ts,H,r'⟩
  refine ⟨ts,?_⟩
  simp only [List.cons.injEq, Cell.mk.injEq]
  exact ⟨⟨trivial,Nat.sub_add_cancel (by omega)⟩,⟨by omega,by omega⟩,trivial⟩

def pThree (B : Nat) : List PC → Prop
  | [] => True
  | c::cs => 3*B+3≤c.p ∧ pThree (2*B) cs

theorem wideToThree (B : Nat) (cs : List PC) (hb : 4≤B) (hw : pWideLower B cs) : pThree B cs := by
  induction cs generalizing B with
  | nil => trivial
  | cons c cs ih => exact ⟨by have := hw.1; omega,ih (2*B) (by omega) hw.2⟩

theorem qFourFromThree (b x B : Nat) (cs : List PC) (hB : 1≤B) (hx : 3*B+3≤x)
    (hp : pThree (2*B) cs) : QBudget 4 B (strictFinish B (crossDirect b x cs)) := by
  induction cs generalizing x B with
  | nil => exact ⟨by change 2+4*B≤x-1+B; omega,trivial⟩
  | cons c cs ih => exact ⟨by change 2+4*B≤x-1+B; omega,ih c.p (2*B) (by omega) hp.1 hp.2⟩

theorem postDLeadingWide (a b x : Nat) (cs : List PC) (hg : sPrimary 1 a b cs)
    (hb : b=3*2^cs.length-1) (hx : 4≤x) (hw : wideQ 3 1 cs) (hg' : crossQGap 3 1 cs) :
    let (a',b',ds) := postCParams a b x cs
    4*2^ds.length-1≤a' := by
  have hG := F421PostSecondarySeed.postABGap a b x cs hg hb hx hg'
  have hQ := postABQBudget a b x cs hg hx
  have hL := postABLeading a b x cs
  unfold postCParams
  rcases e : postABParams a b x cs with ⟨a',b',bs⟩
  rw [e] at hG hQ hL
  have hC := F421PostSecondarySeed.genericCGuard bs hG
  have hLen := drainQ (dec bs) 1 1 1 0 0 (by decide) (by decide) (decQBudget 1 1 bs hQ)
  rcases ed : drain 0 0 (dec bs) with ⟨ds,H,r⟩
  simp only
  rw [ed] at hC hLen ⊢
  simp only
  have hH := hC.2
  have hN := hLen.2.2
  simp only [Prod.fst,Prod.snd,Nat.one_mul] at hH hN hL
  have hpos : 0<2^bs.length := Nat.pow_pos (by decide)
  omega

theorem postDStrongFour (a b x : Nat) (c d : PC) (cs : List PC)
    (hc : 5≤c.p) (hd : 7≤d.p) (hq : 8≤c.q) (hr : 14≤d.q) (hx : 4≤x)
    (hg : sPrimary 1 a b (c::d::cs)) (hb : b=3*2^(c::d::cs).length-1)
    (hw : wideQ 3 1 (c::d::cs)) (hg' : crossQGap 3 1 (c::d::cs)) :
    let (a',b',ds,x') := postDParams a b x (c::d::cs)
    4*2^ds.length+2≤b' ∧ QBudget 4 1 ds := by
  have hstrong := postCStrong a b x (c::d::cs) hg hb hx hw hg'
  have hlead := postDLeadingWide a b x (c::d::cs) hg hb hx hw hg'
  obtain ⟨ts,hfirst⟩ := postCFirstTwo a b x c d cs hc hd (by omega) (by omega) (by omega)
  unfold postDParams
  rcases e : postCParams a b x (c::d::cs) with ⟨a',b',ds⟩
  rw [e] at hstrong hlead hfirst
  simp only [Prod.snd,Prod.fst] at hfirst
  subst ds
  let u : PC := ⟨c.q-2,x⟩
  let v : PC := ⟨d.q-5,c.p+1⟩
  let es := strictFinish 1 (crossDirect b' u.p (v::ts))
  have hlen : es.length=(u::v::ts).length := by
    dsimp [es]; rw [finishLength,←crossFarEq,crossLength]; rfl
  have hp : pThree 2 (v::ts) := ⟨by dsimp [v]; omega,wideToThree 4 ts (by decide) hstrong.2.2.2⟩
  have hq4 := qFourFromThree b' u.p 1 (v::ts) (by decide) (by dsimp [u]; omega) hp
  have hn : 4≤2^es.length := Nat.pow_le_pow_right (n:=2) (by decide) (show 2≤es.length by rw [hlen]; simp)
  change 4*2^es.length+2≤a'+1+(2^es.length-1) ∧ QBudget 4 1 es
  change 4*2^(u::v::ts).length-1≤a' at hlead
  rw [←hlen] at hlead
  exact ⟨by omega,hq4⟩

/-- A stronger input Q budget gives a full positional P budget in the E output. -/
theorem finishPStrict (b x B : Nat) (cs : List PC) (hB : 1≤B) (hx : 3≤x) (hp : pLower 3 cs)
    (hq : QBudget 4 B cs) (hb : 4*(B*2^cs.length)+2≤b) :
    strictBudget B (dec (strictFinish B (crossDirect b x cs))) := by
  induction cs generalizing B x with
  | nil =>
    simp only [List.length_nil,Nat.pow_zero,Nat.mul_one] at hb
    exact ⟨(by change 2*B+2≤b-(2*B-1)-1; omega),by change 2≤x-1+B; omega,trivial⟩
  | cons c cs ih =>
    have hc := hp c (by simp)
    have ht : pLower 3 cs := fun t ht => hp t (by simp [ht])
    have hb' : 4*(2*B*2^cs.length)+2≤b := by
      simpa only [List.length_cons,Nat.pow_succ,show B*(2^cs.length*2)=2*B*2^cs.length by ac_rfl] using hb
    exact ⟨(by change 2*B+2≤c.q-(2*B-1)-1; have h := hq.1; change 2+4*B≤c.q at h; omega),
      by change 2≤x-1+B; omega,ih c.p (2*B) (by omega) hc ht hq.2 hb'⟩

end BB6Coverage.Agent41F421.EpochWords

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z E)
open F421TertiaryGuard

theorem postEStrict (a b x : Nat) (cs : List PC)
    (hD : let (a',b',ds,x') := postDParams a b x cs
      1≤a' ∧ 2*2^ds.length+2≤b' ∧ pLower 3 ds ∧ QBudget 2 1 ds ∧ 3≤x')
    (hW : let (_,b',ds,_) := postDParams a b x cs
      4*2^ds.length+2≤b' ∧ QBudget 4 1 ds) :
    let (a',b',ds) := postEParams a b x cs
    2≤b' ∧ valid ds ∧ strictBudget 1 (dec ds) := by
  unfold postEParams
  rcases e : postDParams a b x cs with ⟨a',b',ds,x'⟩
  rw [e] at hD hW
  obtain ⟨ha,hb,hp,hq,hx⟩ := hD
  obtain ⟨hb4,hq4⟩ := hW
  have hbudget := strictCrossOne b' x' 1 ds hx hp (qBudgetDouble 1 ds hq) (by simpa using hb)
  let es := strictFinish 1 (crossDirect b' x' ds)
  have hpos : 0<2^es.length := Nat.pow_pos (by decide)
  exact ⟨by omega,validOf es (finishLower 1 _ (by decide) hbudget) 1 1 (finishQBudget 1 _ hbudget),
    finishPStrict b' x' 1 ds (by decide) hx hp hq4 (by simpa using hb4)⟩

/-- Carry through the P^1 separator and first marked tail row. -/
theorem carryFirstMarked (a b y z r : Nat) (cs : List PC) (U : List Bool)
    (hb : 2≤b) (hy : 2≤y) (hz : 1≤z) (hv : valid cs) :
    reaches 1 (rep P a++rep Q b++pw false cs++P++rep Q y++rep P z++Z++rep Q r++U)
      (rep P (a+2)++rep Q (b+1)++pw true (dec cs)++Z++rep Q y++rep P (z-1)++rep Q (r+1)++U) := by
  let ts := cs.reverse++[⟨1,y⟩]
  have ht : valid ts := by
    intro c hc
    simp only [ts,List.mem_append,List.mem_singleton] at hc
    rcases hc with hc|rfl
    · exact hv c (List.mem_reverse.mp hc)
    · exact ⟨Nat.le_refl 1,hy⟩
  have h := carryNear a b z ts (rep Q r++U) hb hz ht
  have hi : near false ts=pw false cs++P++rep Q y := by
    rw [show ts=cs.reverse++[⟨1,y⟩] from rfl,nearAppend,nearRev,nearSingleton]
    simp [rep,List.append_assoc]
  have ho : near true (dec ts)=pw true (dec cs)++Z++rep Q y := by
    rw [show ts=cs.reverse++[⟨1,y⟩] from rfl]
    simp only [dec,List.map_append,List.map_cons,List.map_nil]
    change near true (dec cs.reverse++[⟨0,y⟩])=_
    rw [nearAppend,decRev,nearRev,nearSingleton]
    simp [rep,List.append_assoc,dec]
  rw [hi,ho] at h
  have hqr : Q++rep Q r=rep Q (r+1) := by
    change rep Q 1++rep Q r=_
    rw [←Regular.repAdd,Nat.add_comm]
  simpa only [List.append_assoc,←List.append_assoc Q,hqr] using h

/-- The sixth boundary drain, after consuming the first marked tail row. -/
theorem postEToF (a b y z r : Nat) (cs : List PC) (U : List Bool)
    (hb : 2≤b) (hy : 2≤y) (hz : 1≤z) (hv : valid cs) (hp : strictBudget 1 (dec cs)) :
    let ds := strictFinish 1 (dec cs)
    let H := 2^ds.length-1
    reaches (1+H) (rep P a++rep Q b++pw false cs++P++rep Q y++rep P z++Z++rep Q r++U)
      (rep P (a+2+2*H)++rep Q (b+1+H)++pw false ds++Z++rep Q y++rep P (z-1)++rep Q (r+1)++U) := by
  have h1 := carryFirstMarked a b y z r cs U hb hy hz hv
  have hD := strictDrain 1 (dec cs) (by decide) hp
  have hlen : (dec cs).length=cs.length := by simp [dec]
  let ds := strictFinish 1 (dec cs)
  let H := 2^ds.length-1
  have eD : drain 0 0 (dec cs)=(ds,H,0) := by
    simpa [ds,H,finishLength] using hD.2
  have h2 := drainReach (a+2) (b+1) (dec cs) ds H 0
    (Z++rep Q y++rep P (z-1)++rep Q (r+1)++U) (by omega) hD.1 eD
  simp only [List.append_assoc,Nat.add_zero] at h1 h2 ⊢
  exact reachesTrans h1 h2

def postFCount (a b x : Nat) (cs : List PC) : Nat := 2^(postEParams a b x cs).2.2.length

def postFParams (a b x : Nat) (cs : List PC) : Nat × Nat × List PC :=
  let (a',b',ds) := postEParams a b x cs
  let es := strictFinish 1 (dec ds)
  let H := 2^es.length-1
  (a'+2+2*H,b'+1+H,es)

def postSecondaryF (a b x y z r : Nat) (cs : List PC) (ts : List Regular.Seg) (U : List Bool) : List Bool :=
  let (a',b',ds) := postFParams a b x cs
  rep P a'++rep Q b'++pw false ds++Z++rep Q (y-2)++rep P (z-1)++rep Q r++Regular.oddOutputs ts++P++U

theorem postFReach (a b x y : Nat) (cs : List PC) (c : TC) (xs : List TC) (U : List Bool)
    (hy : 4≤y) (hz : 2≤c.z) (hr : 1≤c.r)
    (hE : let (a',b',ds) := postEParams a b x cs
      2≤b' ∧ valid ds ∧ strictBudget 1 (dec ds)) :
    reaches (postFCount a b x cs) (postSecondaryE a b x y cs (c::xs) U)
      (postSecondaryF a b x y c.z c.r cs (sSegs xs) U) := by
  unfold postFCount postSecondaryE postSecondaryF postFParams
  rcases e : postEParams a b x cs with ⟨a',b',ds⟩
  rw [e] at hE
  obtain ⟨hb,hv,hp⟩ := hE
  have h := postEToF a' b' (y-2) c.z (c.r-1) ds (Regular.oddOutputs (sSegs xs)++P++U) hb (by omega) (by omega) hv hp
  have hlen : (strictFinish 1 (dec ds)).length=ds.length := by rw [finishLength]; simp [dec]
  have hpos : 0<2^ds.length := Nat.pow_pos (by decide)
  simp only [sSegs,List.map_cons,Regular.oddOutputs,List.flatMap_cons,Regular.oddOutputOne,show c.z-2+2=c.z by omega] at *
  rw [show 1+(2^(strictFinish 1 (dec ds)).length-1)=2^ds.length by rw [hlen]; omega,
    show c.r-1+1=c.r by omega] at h
  simpa only [List.append_assoc] using h

#print axioms postCFirstTwo
#print axioms postDStrongFour
#print axioms postFReach
end BB6Coverage.Agent41F421.EpochWords

namespace BB6Coverage.Agent41F421.EpochWords
open F421TertiaryGuard

theorem postEStrictTwo (a b x : Nat) (c d : PC) (cs : List PC)
    (hc : 5≤c.p) (hd : 7≤d.p) (hq : 8≤c.q) (hr : 14≤d.q) (hx : 4≤x)
    (hg : sPrimary 1 a b (c::d::cs)) (hb : b=3*2^(c::d::cs).length-1)
    (hw : wideQ 3 1 (c::d::cs)) (hg' : crossQGap 3 1 (c::d::cs)) :
    let (_,b',ds) := postEParams a b x (c::d::cs)
    2≤b' ∧ valid ds ∧ strictBudget 1 (dec ds) := by
  exact postEStrict a b x (c::d::cs)
    (postDStrong a b x (c::d::cs) hg hb hx hw hg' ⟨c,rfl,hc,by omega⟩)
    (postDStrongFour a b x c d cs hc hd hq hr hx hg hb hw hg')

theorem postEStrictTwoAt (a b x : Nat) (cs : List PC) (c d : PC) (ts : List PC)
    (he : cs=c::d::ts) (hc : 5≤c.p) (hd : 7≤d.p) (hq : 8≤c.q) (hr : 14≤d.q) (hx : 4≤x)
    (hg : sPrimary 1 a b cs) (hb : b=3*2^cs.length-1)
    (hw : wideQ 3 1 cs) (hg' : crossQGap 3 1 cs) :
    let (_,b',ds) := postEParams a b x cs
    2≤b' ∧ valid ds ∧ strictBudget 1 (dec ds) := by
  subst cs
  exact postEStrictTwo a b x c d ts hc hd hq hr hx hg hb hw hg'

end BB6Coverage.Agent41F421.EpochWords

namespace BB6Coverage.Agent41F421.Compressed
open BB6Coverage Agent31Pump Agent50Zipper EpochWords F421PostSecondarySeed
open F421TertiaryGuard F421PendingData

attribute [local irreducible] crossPGap crossQGap wideQ postABParams postSecondaryCFinished postCCount postCParams postDCount postDParams postSecondaryD postECount postEParams postSecondaryE postFParams postFCount postSecondaryF

def remainingTail : List TC := sTailFinal firstTail.tail

theorem tailSplitF : sTailFinal firstTail=⟨49151,835584,false⟩::remainingTail := by rfl

theorem authenticEStrict : let (_,b',ds) := postEParams a b 1671166 cells
    2≤b' ∧ valid ds ∧ strictBudget 1 (dec ds) := by
  have hb : b=3*2^cells.length-1 := by rw [cells_length]
  exact postEStrictTwoAt a b 1671166 cells ⟨2818045,131073⟩ ⟨6946811,2883586⟩
    (F421PhysicalSource.decode 4 0 factoredEndpoint) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    seedGuard hb seedWide seedQGap

theorem blankPostSecondaryF (m : Machine) (hm : compatible table m) :
    ∃ n pos, 24+seedBound+32750+2^8217+2+postCCount a b 1671166 cells+postDCount a b 1671166 cells+postECount a b 1671166 cells+postFCount a b 1671166 cells≤n ∧ run m n blank = some
      (embed ⟨3,pos,postSecondaryF a b 1671166 229374 49151 835584 cells (sSegs remainingTail) postSuffix,[true]⟩) := by
  obtain ⟨n,pos,hn,hr⟩ := blankPostSecondaryE m hm
  rw [tailSplitF] at hr
  have hF := postFReach a b 1671166 229374 cells ⟨49151,835584,false⟩ remainingTail postSuffix
    (by decide) (by decide) (by decide) authenticEStrict
  obtain ⟨k,p,hk,hk'⟩ := followFrontier m hm n (postFCount a b 1671166 cells) pos _ _ hr hF
  exact ⟨k,p,Nat.le_trans (Nat.add_le_add_right hn _) hk,hk'⟩

#print axioms blankPostSecondaryF
end BB6Coverage.Agent41F421.Compressed
