import F421PostSecondarySeed
import F421CreditGapSource
import F421PostSecondaryCGuard

namespace F421PostSecondarySeed
open F421CreditLedger F421PendingData F421TertiaryGuard F421SecondaryLifetimes
open BB6Coverage.Agent41F421.EpochWords

theorem QGap_crossQGap (B : Nat) (cs : List PC) (h : QGap B cs) : crossQGap 3 B cs := by
  induction cs generalizing B with
  | nil => trivial
  | cons c cs ih => exact ⟨h.1,ih _ h.2⟩

theorem iterQGap (k : Nat) (ts : List Tag) (ds : List PC)
    (hg : CreditGap 4 0 ts) (hq : F421SecondaryLifetimes.augQ 4 ds=creditDiff 0 (tagIter k ts)) : crossQGap 3 4 ds := by
  exact QGap_crossQGap 4 ds (creditGapToQ 4 0 (tagIter k ts) ds (by decide) (tagIterGap k ts hg) hq)

theorem endpointQGap (k : Nat) (ts : List Tag) (s : Nat × Nat × List PC)
    (cs : List PC) (hg : CreditGap 4 0 ts)
    (he : s.2.2.drop 2=cs)
    (h : ∃ a' b' ds, s=(a',b',⟨2818045,131073⟩::⟨6946811,2883586⟩::ds) ∧
        pProjection ds=physicalP 4 ((tagIter k ts).map Prod.fst) ∧
        F421SecondaryLifetimes.augQ 4 ds=creditDiff 0 (tagIter k ts) ∧
        a'=2*2^(ds.length+2)-1 ∧ b'=3*2^(ds.length+2)-1) :
    crossQGap 3 1 (⟨2818045,131073⟩::⟨6946811,2883586⟩::cs) := by
  obtain ⟨a',b',ds,hs,hp,hq,ha,hb⟩ := h
  rw [hs] at he
  change ds=cs at he
  subst cs
  exact ⟨Or.inr (by decide),Or.inr (by decide),iterQGap k ts ds hg hq⟩

attribute [local irreducible] tagIter crossQGap crossPGap postABParams

theorem seedQGap : crossQGap 3 1 cells := by
  have he : (sIter 32750 (2047,3071,firstPrimary)).2.2.drop 2=F421PhysicalSource.decode 4 0 factoredEndpoint := by
    rw [source_endpoint]
    rfl
  exact endpointQGap 32750 firstTags _ _ firstTagsGap he firstCreditEndpoint

theorem postABGap (a b x : Nat) (cs : List PC) (hg : sPrimary 1 a b cs)
    (hb : b=3*2^cs.length-1) (hx : 4≤x) (hq : crossQGap 3 1 cs) :
    crossPGap 1 (postABParams a b x cs).2.2 := by
  have h := postAB_crossPGap a b x cs hg hb hx hq
  unfold postABParams
  rcases he : drain 0 0 (dec cs) with ⟨as,A,r⟩
  rw [he] at h
  exact h

theorem postABCGap : crossPGap 1 (postABParams a b 1671166 cells).2.2 := by
  have hb : b=3*2^cells.length-1 := by rw [cells_length]
  exact postABGap a b 1671166 cells seedGuard hb (by decide) seedQGap


theorem genericCGuard (bs : List PC) (hg : crossPGap 1 bs) :
    guarded 0 (dec bs) ∧ (drain 0 0 (dec bs)).2.1=2^bs.length-1 := by
  simpa only [Nat.one_mul] using markedCrossPGap 1 0 bs (by decide) hg

theorem authenticCGuard : guarded 0 (dec (postABParams a b 1671166 cells).2.2) ∧
    (drain 0 0 (dec (postABParams a b 1671166 cells).2.2)).2.1=2^(postABParams a b 1671166 cells).2.2.length-1 := by
  exact genericCGuard (postABParams a b 1671166 cells).2.2 postABCGap

#print axioms seedQGap
#print axioms authenticCGuard
end F421PostSecondarySeed
