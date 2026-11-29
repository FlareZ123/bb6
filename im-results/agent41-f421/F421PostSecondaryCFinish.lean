import F421PostSecondaryC
import F421PostSecondaryCSeedGuard

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z E)
open F421TertiaryGuard F421PostSecondarySeed

def postCCount (a b x : Nat) (cs : List PC) : Nat := 2^(postABParams a b x cs).2.2.length-1

def postSecondaryCFinished (a b x y : Nat) (cs : List PC) (xs : List TC) (U : List Bool) : List Bool :=
  let (a',b',bs):=postABParams a b x cs
  let (ds,H,r):=drain 0 0 (dec bs)
  rep P (a'+2+2*H)++rep Q (b'+1+H+r)++pw false ds++Z++rep Q (y-1)++Regular.oddOutputs (sSegs xs)++P++U

theorem postSecondaryCFinishReach (a b x y : Nat) (cs : List PC) (xs : List TC) (U : List Bool)
    (hB : 2≤(postABParams a b x cs).2.1) (hgap : crossPGap 1 (postABParams a b x cs).2.2) :
    reaches (postCCount a b x cs) (postSecondaryC a b x y cs xs U) (postSecondaryCFinished a b x y cs xs U) := by
  have hg := genericCGuard _ hgap
  unfold postCCount postSecondaryC postSecondaryCFinished
  rcases h : postABParams a b x cs with ⟨a',b',bs⟩
  rw [h] at hB hg
  rcases hd : drain 0 0 (dec bs) with ⟨ds,H,r⟩
  simp only [Prod.fst,Prod.snd] at hB hg
  rw [hd] at hg
  have hr := drainReach (a'+2) (b'+1) (dec bs) ds H r
    (Z++rep Q (y-1)++Regular.oddOutputs (sSegs xs)++P++U) (by omega) hg.1 hd
  simp only [Prod.snd,hd]
  rw [show H=2^bs.length-1 from hg.2] at hr ⊢
  simpa only [List.append_assoc] using hr

#print axioms postSecondaryCFinishReach
end BB6Coverage.Agent41F421.EpochWords

namespace BB6Coverage.Agent41F421.Compressed
open BB6Coverage Agent31Pump Agent50Zipper EpochWords F421PostSecondarySeed

attribute [local irreducible] crossPGap postABParams postSecondaryC postSecondaryCFinished postCCount

theorem blankPostSecondaryCFinished (m : Machine) (hm : compatible table m) :
    ∃ n pos, 24+seedBound+32750+2^8217+2+postCCount a b 1671166 cells≤n ∧ run m n blank = some
      (embed ⟨3,pos,postSecondaryCFinished a b 1671166 229374 cells (sTailFinal firstTail) postSuffix,[true]⟩) := by
  obtain ⟨n,pos,hn,hr⟩ := blankPostSecondaryC m hm
  have hb := (postSecondaryABReachAndValid a b 1671166 229374 cells (sTailFinal firstTail) (Regular.E++postSuffix)
    seedGuard (by decide) (by decide) (by simp [svalid,sTailFinal,firstTail,counter,bit])).1
  have h := postSecondaryCFinishReach a b 1671166 229374 cells (sTailFinal firstTail) postSuffix hb postABCGap
  obtain ⟨k,p,hk,hk'⟩ := followFrontier m hm n (postCCount a b 1671166 cells) pos _ _ hr h
  exact ⟨k,p,by omega,hk'⟩

#print axioms blankPostSecondaryCFinished
end BB6Coverage.Agent41F421.Compressed
