import F421PendingSource

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z R)
open F421TertiaryGuard (drain QBudget)

/-- The first two crossings at a secondary zero need no set tail bit.
    The same guarded A and B drains apply as for a positive cycle. -/
def postABParams (a b x : Nat) (cs : List PC) : Nat × Nat × List PC :=
  let (as,A,rA) := drain 0 0 (dec cs)
  let bs := strictFinish 1 (crossDirect (b+1+A+rA) (x-1) as)
  let B := 2^bs.length-1
  (1+2*B,a+2+2*A+1+B,bs)

def postSecondaryAB (a b x y : Nat) (cs : List PC) (xs : List TC) (U : List Bool) : List Bool :=
  let (a',b',bs) := postABParams a b x cs
  rep P a'++rep Q b'++pw false bs++P++rep Q (y-1)++sshift xs++[false]++U

theorem postSecondaryABReachAndValid (a b x y : Nat) (cs : List PC) (xs : List TC) (U : List Bool)
    (hg : sPrimary 1 a b cs) (hx : 4≤x) (hy : 1≤y) (hxs : svalid xs) :
    2≤(postABParams a b x cs).2.1 ∧ valid (postABParams a b x cs).2.2 ∧
      reaches (2^cs.length) (sbody a b x y cs xs U) (postSecondaryAB a b x y cs xs U) := by
  rcases hg with ⟨ha,hb,hp,hq,hlen⟩
  let M := 2^cs.length
  have hM : 2≤M := Nat.pow_le_pow_right (n:=2) (by decide) hlen
  have hpp := sPgoodLower 1 1 cs (by decide) hp
  have hv := validOf _ hpp 1 1 hq
  have hA := sDrainA 0 1 1 0 cs (by decide) (by decide) (by decide) (by decide) (by simp) hp hq
  rcases eA : drain 0 0 (dec cs) with ⟨as,A,rA⟩
  simp only [Nat.sub_self,Nat.one_mul,eA] at hA
  rcases hA with ⟨gA,hAc,hpA,hqA,hlenA⟩
  let D := 2^as.length
  have hDM : D≤M := Nat.pow_le_pow_right (n:=2) (by decide) hlenA
  have hpAlow := sPgoodLower 0 1 as (by decide) hpA
  have vA := validOf _ hpAlow 2 1 hqA
  let aA := a+2+2*A
  let bA := b+1+A+rA
  let inputB := crossDirect bA (x-1) as
  have hcrossB : crossFar bA (x-1) as=inputB := crossFarEq _ _ _
  have hbudgetB : strictBudget 1 inputB := by
    dsimp [inputB]
    apply strictCrossOne
    · omega
    · exact hpAlow
    · exact qBudgetDouble 1 as hqA
    · change 2*D+2≤bA
      dsimp [bA,M] at *; omega
  have hDrainB := strictDrain 1 inputB (by decide) hbudgetB
  let bs := strictFinish 1 inputB
  have hlenB : bs.length=inputB.length := finishLength 1 inputB
  let B := 2^bs.length-1
  have eB : drain 0 0 (crossFar bA (x-1) as)=(bs,B,0) := by
    rw [hcrossB]; simpa [bs,B,hlenB] using hDrainB.2
  have gB : guarded 0 (crossFar bA (x-1) as) := by rw [hcrossB]; exact hDrainB.1
  have hb0 : 2≤b := by change 3*M-1≤b at hb; omega
  have h1 := sFirst a b x y cs xs U hb0 (by omega) hv
  have h2 := drainReach (a+2) (b+1) (dec cs) as A rA
    (rep P (x-1)++Q++rep P y++stail xs U) (by omega) gA eA
  have h3 := sSecond aA bA x y as xs U (by dsimp [bA]; omega) (by omega) hy vA hxs
  have h4 := drainReach 1 (aA+1) _ bs B 0
    (P++rep Q (y-1)++sshift xs++[false]++U) (by dsimp [aA]; omega) gB eB
  simp only [rep,List.append_nil,List.append_assoc,Nat.add_zero] at h1 h2 h3 h4
  have h12 := reachesTrans h1 h2
  have h123 := reachesTrans h12 h3
  have h := reachesTrans h123 h4
  have hbound : M≤1+A+1+B := by change A=M-1 at hAc; omega
  have h' := reachesWeak hbound h
  unfold postSecondaryAB postABParams
  rw [eA]
  refine ⟨by simp; omega,validOf bs (finishLower 1 inputB (by decide) hbudgetB) 1 1 (finishQBudget 1 inputB hbudgetB),?_⟩
  simpa only [aA,bA,inputB,bs,B,List.append_assoc] using h'

theorem postSecondaryABReach (a b x y : Nat) (cs : List PC) (xs : List TC) (U : List Bool)
    (hg : sPrimary 1 a b cs) (hx : 4≤x) (hy : 1≤y) (hxs : svalid xs) :
    reaches (2^cs.length) (sbody a b x y cs xs U) (postSecondaryAB a b x y cs xs U) :=
  (postSecondaryABReachAndValid a b x y cs xs U hg hx hy hxs).2.2

#print axioms postSecondaryABReach
end BB6Coverage.Agent41F421.EpochWords
