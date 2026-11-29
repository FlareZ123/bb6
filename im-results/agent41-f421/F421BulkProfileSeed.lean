import F421BulkProfile

namespace F421BulkProfile
open F421PendingData F421PendingCore F421PendingReplay
open BB6Coverage.Agent41F421.EpochWords F421PostSecondarySeed
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def seedScan : Scan := ⟨1,8,0,0,3166182⟩
def finalScan : Scan := ⟨8215,32751,0,0,0⟩

theorem seedScanOK : scan seedScan suffixEvents0 = some finalScan := by decide +kernel

theorem seedBulkTail : profile 8 1 (F421PhysicalSource.decode 8 3145739 (output 4 6311921 suffixEvents0)) :=
  scanSound seedScan finalScan suffixEvents0 8 3145739 6311921 (by decide) (by decide) (by decide) seedScanOK (by decide)

#print axioms seedBulkTail
end F421BulkProfile

namespace F421BulkProfile
open F421PendingData F421PendingCore F421PendingReplay F421TertiaryGuard
open BB6Coverage.Agent41F421.EpochWords F421PostSecondarySeed

def bulk (p q B : Nat) : List PC → Prop
  | [] => True
  | c::cs => p*B≤c.p ∧ q*B+2≤c.q ∧ bulk p q (2*B) cs

theorem profileSplit (B rank : Nat) (cs : List PC) (hr : rank≤8213) (hg : profile B rank cs) :
    ∃ xs, xs.length=8213-rank ∧ bulk 12 24 B xs ∧
      cs=xs++[⟨2*(B*2^xs.length),3*(B*2^xs.length)-1⟩,⟨8*(B*2^xs.length),6*(B*2^xs.length)-1⟩] := by
  induction cs generalizing B rank with
  | nil => simp [profile] at hg; omega
  | cons c cs ih =>
    by_cases h : rank=8213
    · subst rank
      simp only [profile,show ¬8213<8213 by decide,ite_false,ite_true] at hg
      obtain ⟨hc,ht⟩ := hg
      cases cs with
      | nil => simp [profile] at ht
      | cons d ds =>
        change (if 8214<8213 then _ else if 8214=8213 then _ else _) ∧ profile (2*(2*B)) 8215 ds at ht
        simp only [show ¬8214<8213 by decide,show ¬8214=8213 by decide,ite_false, true_and] at ht
        cases ds with
        | cons e es => simp [profile] at ht
        | nil =>
          refine ⟨[],rfl,trivial,?_⟩
          simp only [List.length_nil,Nat.pow_zero,Nat.mul_one,List.nil_append,List.cons.injEq,and_true]
          exact ⟨by cases c; simp_all only [Cell.mk.injEq],by cases d; simp_all only [Cell.mk.injEq]; omega⟩
    · have hlt : rank<8213 := by omega
      simp only [profile,if_pos hlt] at hg
      obtain ⟨xs,hxs,hbulk,he⟩ := ih (2*B) (rank+1) (by omega) hg.2
      refine ⟨c::xs,by simp only [List.length_cons]; omega,⟨hg.1.1,hg.1.2,hbulk⟩,?_⟩
      simp only [List.cons_append,List.length_cons,Nat.pow_succ]
      rw [show B*(2^xs.length*2)=2*B*2^xs.length by ac_rfl,he]

attribute [local irreducible] suffixEvents0
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem sourceBulkSplit : ∃ xs, xs.length=8215 ∧ bulk 12 24 1 xs ∧
    cells=xs++[⟨2*2^xs.length,3*2^xs.length-1⟩,⟨8*2^xs.length,6*2^xs.length-1⟩] := by
  obtain ⟨xs,hlen,hbulk,he⟩ := profileSplit 8 1 _ (by decide) seedBulkTail
  let ys : List PC := ⟨2818045,131073⟩::⟨6946811,2883586⟩::⟨2359288,3145735⟩::xs
  have hlenY : ys.length=8215 := by simp [ys,hlen]
  refine ⟨ys,hlenY,⟨by decide,by decide,by decide,by decide,by decide,by decide,hbulk⟩,?_⟩
  have hm : 2^ys.length=8*2^xs.length := by rw [hlenY,hlen,show 8215=3+8212 by decide,Nat.pow_add]
  rw [hm]
  unfold cells factoredEndpoint
  change ⟨2818045,131073⟩::⟨6946811,2883586⟩::⟨2359288,3145735⟩::F421PhysicalSource.decode 8 3145739 (output 4 6311921 suffixEvents0)=_
  rw [he]
  rfl

#print axioms sourceBulkSplit
end F421BulkProfile
