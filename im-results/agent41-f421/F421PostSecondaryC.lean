import F421MixedEvenE
import F421PostSecondarySeed

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z E Seg)
open F421TertiaryGuard

/-- The cleared secondary tail enters the mixed even-E return. Its primary
    part is the same marked decrement as an ordinary even carry. -/
theorem mixedEvenCross (a b y : Nat) (cs : List PC) (ts : List Seg) (U : List Bool)
    (hb : 2≤b) (hy : 2≤y) (hv : valid cs) :
    reaches 2 (rep P a++rep Q b++pw false cs++P++rep Q (y-1)++[false]++Regular.twistInputs ts++E++U)
      (rep P (a+2)++rep Q (b+1)++pw true (dec cs)++Z++rep Q (y-1)++Regular.oddOutputs ts++P++U) := by
  let ss := Regular.segs b (regs cs.reverse) 1
  have hi := Regular.inputSegs b (regs cs.reverse) 1 hb (by decide) (validRegs _ (validRev cs hv))
  rw [nearEq,nearRev] at hi
  have ho := Regular.outputSegs b (regs cs.reverse) 1 hb (validRegs _ (validRev cs hv))
  have hd : Regular.dec (regs cs.reverse)=regs (dec cs.reverse) := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [Regular.dec,regs,reg,dec,List.map_map]
  rw [hd,nearEq,decRev,nearRev] at ho
  have h1 := Regular.mixedEvenE a (y-2) ss ts U
  change Regular.inputs ss=_ at hi
  change Regular.outputs ss=_ at ho
  rw [hi,ho,show y-2+1=y-1 by omega] at h1
  simp only [show rep P 1=P from rfl,show rep P (1-1)=[] from rfl,List.append_nil] at h1
  let V:=rep Q b++pw true (dec cs)++Z++rep Q (y-1)++Regular.oddOutputs ts++P++U
  have h1' : reaches 1
      (rep P a++rep Q b++pw false cs++P++rep Q (y-1)++[false]++Regular.twistInputs ts++E++U)
      (rep P (a+1)++Z++V) := by simpa only [reaches,V,List.append_assoc] using h1
  have h2 := Regular.evenReturn (a+1) [] V
  have h2' : reaches 1 (rep P (a+1)++Z++V)
      (rep P (a+2)++rep Q (b+1)++pw true (dec cs)++Z++rep Q (y-1)++Regular.oddOutputs ts++P++U) := by
    refine ⟨4*(a+1)+6,by omega,?_⟩
    simpa [V,Regular.inputs,Regular.outputs,Regular.costs,rep,List.append_assoc,Nat.add_assoc] using h2
  exact reachesTrans h1' h2'

def postSecondaryC (a b x y : Nat) (cs : List PC) (xs : List TC) (U : List Bool) : List Bool :=
  let (a',b',bs):=postABParams a b x cs
  rep P (a'+2)++rep Q (b'+1)++pw true (dec bs)++Z++rep Q (y-1)++Regular.oddOutputs (sSegs xs)++P++U

theorem postSecondaryCReach (a b x y : Nat) (cs : List PC) (xs : List TC) (U : List Bool)
    (hg : sPrimary 1 a b cs) (hx : 4≤x) (hy : 2≤y) (hxs : svalid xs)
    (hclear : clear xs) (hz : ∀ c∈xs,2≤c.z) :
    reaches (2^cs.length+2) (sbody a b x y cs xs (E++U)) (postSecondaryC a b x y cs xs U) := by
  obtain ⟨hb,hv,h⟩ := postSecondaryABReachAndValid a b x y cs xs (E++U) hg hx (by omega) hxs
  rcases he : postABParams a b x cs with ⟨a',b',bs⟩
  rw [he] at hb hv
  have hc := mixedEvenCross a' b' y bs (sSegs xs) U hb hy hv
  unfold postSecondaryAB at h
  rw [he] at h
  have hshift := twistSec xs hclear hz
  simp only [List.append_assoc] at h hc hshift
  have hin : rep P a'++rep Q b'++pw false bs++P++rep Q (y-1)++sshift xs++[false]++(E++U) =
      rep P a'++rep Q b'++pw false bs++P++rep Q (y-1)++[false]++Regular.twistInputs (sSegs xs)++E++U := by
    simp only [List.append_assoc]
    rw [←List.append_assoc (sshift xs),hshift]
    simp only [List.append_assoc]
  simp only [List.append_assoc] at hin
  rw [hin] at h
  unfold postSecondaryC
  rw [he]
  simpa only [List.append_assoc] using reachesTrans h hc

#print axioms postSecondaryCReach
end BB6Coverage.Agent41F421.EpochWords

namespace BB6Coverage.Agent41F421.Compressed
open BB6Coverage Agent31Pump Agent50Zipper EpochWords F421PostSecondarySeed
open Regular (P Q E)

def postSuffix : List Bool := [false]++rep P 158++spell firstSuffix.tail.tail

theorem suffixSplit : spell firstSuffix=E++postSuffix := by rfl

theorem blankPostSecondaryC (m : Machine) (hm : compatible table m) :
    ∃ n pos, 24+seedBound+32750+2^8217+2≤n ∧ run m n blank = some
      (embed ⟨3,pos,postSecondaryC a b 1671166 229374 cells (sTailFinal firstTail) postSuffix,[true]⟩) := by
  obtain ⟨n,pos,hn,hr⟩ := blankFirstInterval m hm
  rw [suffixSplit] at hr
  have h := postSecondaryCReach a b 1671166 229374 cells (sTailFinal firstTail) postSuffix
    seedGuard (by decide) (by decide) (by simp [svalid,sTailFinal,firstTail,counter,bit])
    (by simp [clear,sTailFinal,firstTail]) (by simp [sTailFinal,firstTail,counter,bit])
  rw [cells_length] at h
  obtain ⟨k,p,hk,hk'⟩ := followFrontier m hm n (2^8217+2) pos _ _ hr h
  exact ⟨k,p,by omega,hk'⟩

#print axioms blankPostSecondaryC
end BB6Coverage.Agent41F421.Compressed
