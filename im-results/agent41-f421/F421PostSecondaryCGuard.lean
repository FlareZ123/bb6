import F421SecondaryGuard

namespace BB6Coverage.Agent41F421.EpochWords
open F421TertiaryGuard (drain QBudget)

/-- Positional Q gap, allowing the exact minimal value or at least three units of slack. -/
def crossQGap (k B : Nat) : List PC → Prop
  | [] => True
  | c::cs => (c.q=k*B-1 ∨ k*B+2≤c.q) ∧ crossQGap k (2*B) cs

def crossPGap (B : Nat) : List PC → Prop
  | [] => True
  | c::cs => (c.p=2*B ∨ 2*B+3≤c.p) ∧ 2≤c.q ∧ crossPGap (2*B) cs

/-- A deleted row consumes its full horizon. Rank compression provides enough
    slack to absorb arbitrary merged Q carry, while an unchanged rank has zero carry. -/
theorem drainA_crossGap (k B C carry : Nat) (cs : List PC)
    (hB : 1≤B) (hC : 1≤C) (hCB : C≤B) (hc : C=B → carry=0)
    (hp : sPGood (k+1) B cs) (hq : crossQGap 3 B cs) :
    let (ds,H,r) := drain (B-1) carry (dec cs)
    crossQGap 4 C ds ∧ ds.length≤cs.length ∧ (C=B → ds.length=cs.length → r=0) := by
  induction cs generalizing B C carry with
  | nil => simpa [drain,dec,crossQGap] using hc
  | cons c cs ih =>
    obtain ⟨hp,ht⟩ := hp
    obtain ⟨hq,hqt⟩ := hq
    have hready := sPgoodStep k B c hB hp
    let d : PC := ⟨c.p-1,c.q⟩
    rw [show dec (c::cs)=d::dec cs from rfl]
    have hcap : 2*(B-1)+1=2*B-1 := by omega
    by_cases hz : c.p=2*B
    · have hd : d.p≤2*B-1 := by dsimp [d]; omega
      have hd' : (d.p+1)/2=B := by dsimp [d]; omega
      have hi := ih (2*B) C (carry+c.q+B) (by omega) hC (by omega) (by omega) ht hqt
      simp only [drain,hcap,if_pos hd,hd',show B-1+B=2*B-1 by omega]
      rcases he : drain (2*B-1) (carry+c.q+B) (dec cs) with ⟨ds,H,r⟩
      rw [he] at hi
      exact ⟨hi.1,by simp; omega,by simp; omega⟩
    · have hs := hready.2.resolve_left hz
      have hd : ¬d.p≤2*B-1 := by dsimp [d]; omega
      have hi := ih (2*B) (2*C) 0 (by omega) (by omega) (by omega) (by simp) ht hqt
      simp only [drain,hcap,if_neg hd]
      rcases he : drain (2*B-1) 0 (dec cs) with ⟨ds,H,r⟩
      rw [he] at hi
      refine ⟨⟨?_,hi.1⟩,by simp; exact hi.2.1,?_⟩
      · change d.q+(B-1)+1+carry=4*C-1 ∨ 4*C+2≤d.q+(B-1)+1+carry
        dsimp [d]
        by_cases h : C=B
        · have hc' := hc h
          rcases hq with hq|hq
          · left; omega
          · right; omega
        · right; rcases hq with hq|hq <;> omega
      · intro h hlen
        exact hi.2.2 (by omega) (by simpa using hlen)

/-- The B drain transposes A's Q gaps into the exact P deletion dichotomy.
    The appended row needs the same gap at the final positional scale. -/
theorem finishCrossPGap (b x C : Nat) (cs : List PC)
    (hC : 1≤C) (hx : 3≤x) (hp : pLower 3 cs)
    (hq : crossQGap 4 C cs)
    (hb : b=4*(C*2^cs.length)-1 ∨ 4*(C*2^cs.length)+2≤b) :
    crossPGap C (strictFinish C (crossDirect b x cs)) := by
  induction cs generalizing x C with
  | nil =>
    simp only [List.length_nil,Nat.pow_zero,Nat.mul_one] at hb
    change (b-(2*C-1)=2*C ∨ 2*C+3≤b-(2*C-1)) ∧ 2≤x-1+C ∧ True
    refine ⟨?_,by omega,trivial⟩
    rcases hb with hb|hb
    · left; omega
    · right; omega
  | cons c cs ih =>
    obtain ⟨hq,hqt⟩ := hq
    have hpc := hp c (by simp)
    have hb' : b=4*(2*C*2^cs.length)-1 ∨ 4*(2*C*2^cs.length)+2≤b := by
      simpa only [List.length_cons,Nat.pow_succ,show C*(2^cs.length*2)=2*C*2^cs.length by ac_rfl] using hb
    change (c.q-(2*C-1)=2*C ∨ 2*C+3≤c.q-(2*C-1)) ∧ 2≤x-1+C ∧ _
    refine ⟨?_,by omega,ih c.p (2*C) (by omega) hpc (fun z hz => hp z (by simp [hz])) hqt hb'⟩
    rcases hq with hq|hq
    · left; omega
    · right; omega

/-- The marked C drain is legal even with deletions and has the full
    original-row positional horizon. -/
theorem markedCrossPGap (B carry : Nat) (cs : List PC) (hB : 1≤B) (hp : crossPGap B cs) :
    guarded (B-1) (dec cs) ∧ (drain (B-1) carry (dec cs)).2.1=B*2^cs.length-1 := by
  induction cs generalizing B carry with
  | nil => simp [dec, MergedDrain.guarded,drain]
  | cons c cs ih =>
    obtain ⟨hp,hq,ht⟩ := hp
    have hlow : 2*B≤c.p := by rcases hp with hp|hp <;> omega
    let d : PC := ⟨c.p-1,c.q⟩
    rw [show dec (c::cs)=d::dec cs from rfl]
    have hcap : 2*(B-1)+1=2*B-1 := by omega
    have hmin : min d.p (2*(B-1)+1)=2*B-1 := by dsimp [d]; omega
    have hn : B-1+(2*B-1+1)/2=2*B-1 := by omega
    have hh : 2*B*2^cs.length=B*2^(cs.length+1) := by rw [Nat.pow_succ]; ac_rfl
    by_cases hz : c.p=2*B
    · have hd : d.p≤2*B-1 := by dsimp [d]; omega
      have hd' : (d.p+1)/2=B := by dsimp [d]; omega
      have hi := ih (2*B) (carry+c.q+B) (by omega) ht
      constructor
      · simp only [MergedDrain.guarded,hmin,hn]
        exact ⟨hq,by dsimp [d]; omega,by dsimp [d]; omega,hi.1⟩
      · simp only [drain,hcap,if_pos hd,hd',show B-1+B=2*B-1 by omega,List.length_cons]
        rw [hi.2,hh]
    · have hs := hp.resolve_left hz
      have hd : ¬d.p≤2*B-1 := by dsimp [d]; omega
      have hi := ih (2*B) 0 (by omega) ht
      constructor
      · simp only [MergedDrain.guarded,hmin,hn]
        exact ⟨hq,by dsimp [d]; omega,by dsimp [d]; omega,hi.1⟩
      · simp only [drain,hcap,if_neg hd,List.length_cons]
        rcases he : drain (2*B-1) 0 (dec cs) with ⟨ds,H,r⟩
        rw [he] at hi
        simp only [Prod.snd,Prod.fst] at hi ⊢
        rw [hi.2,hh]

/-- Complete algebraic C guard for the post-secondary A/B endpoint. -/
theorem postAB_crossPGap (a b x : Nat) (cs : List PC)
    (hg : sPrimary 1 a b cs) (hb : b=3*2^cs.length-1)
    (hx : 4≤x) (hq : crossQGap 3 1 cs) :
    let (as,A,r) := drain 0 0 (dec cs)
    crossPGap 1 (strictFinish 1 (crossDirect (b+1+A+r) (x-1) as)) := by
  have hA := sDrainA 0 1 1 0 cs (by decide) (by decide) (by decide) (by decide) (by simp) hg.2.2.1 hg.2.2.2.1
  have hG := drainA_crossGap 0 1 1 0 cs (by decide) (by decide) (by decide) (by simp) hg.2.2.1 hq
  rcases he : drain 0 0 (dec cs) with ⟨as,A,r⟩
  simp only [Nat.sub_self,Nat.one_mul,he] at hA hG
  obtain ⟨_,hH,hpA,_,hlen⟩ := hA
  obtain ⟨hQ,_,hr⟩ := hG
  have hM : 0<2^cs.length := Nat.pow_pos (by decide)
  have hD : 0<2^as.length := Nat.pow_pos (by decide)
  have hpow := Nat.pow_le_pow_right (n:=2) (by decide) hlen
  apply finishCrossPGap _ _ _ _ (by decide) (by omega) (sPgoodLower 0 1 as (by decide) hpA) hQ
  simp only [Nat.one_mul]
  by_cases h : as.length=cs.length
  · left
    have hr' := hr trivial h
    rw [h]
    omega
  · right
    have hp := Nat.pow_lt_pow_right (a:=2) (by decide) (show as.length<cs.length by omega)
    omega

#print axioms drainA_crossGap
#print axioms finishCrossPGap
#print axioms markedCrossPGap
#print axioms postAB_crossPGap
end BB6Coverage.Agent41F421.EpochWords
