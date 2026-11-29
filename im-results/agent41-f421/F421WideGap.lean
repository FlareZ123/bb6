import F421PostSecondaryD

namespace F421CreditLedger
open F421SecondaryLifetimes

def WideCreditGap (B prev : Nat) : List Tag → Prop
  | [] => True
  | (_,q)::ts => (q=prev+4*B-1 ∨ prev+8*B-2≤q) ∧ WideCreditGap (2*B) q ts

theorem wideGapOrdered (B p : Nat) (ts : List Tag) (hB : 1≤B) (h : WideCreditGap B p ts) : Ordered p ts := by
  induction ts generalizing B p with
  | nil => trivial
  | cons t ts ih =>
    rcases t with ⟨l,q⟩
    rcases h with ⟨hg,ht⟩
    exact ⟨by rcases hg with hg|hg <;> omega,ih _ _ (by omega) ht⟩

/-- All nonminimal birth gaps are separated from the minimal gap by almost
    a second full positional unit. Deleting earlier rows halves the scale
    or more, so a compressed rank can never create a new narrow gap. -/
theorem tagAuxWide (B C p q d : Nat) (ts : List Tag)
    (hC : 1≤C) (hCB : C=B ∨ 2*C≤B) (hpq : p≤q) (heq : C=B → p=q)
    (h : WideCreditGap B q ts) : WideCreditGap C p (tagAux d ts).1 := by
  induction ts generalizing B C p q d with
  | nil => trivial
  | cons t ts ih =>
    rcases t with ⟨l,v⟩
    rcases h with ⟨hg,ht⟩
    have hBC : C≤B := by rcases hCB with hCB|hCB <;> omega
    have hv : q+4*B-1≤v := by rcases hg with hg|hg <;> omega
    by_cases hl : l=1
    · simp only [tagAux,if_pos hl]
      exact ih (2*B) C p v (d+1) hC (Or.inr (by omega)) (by omega) (by omega) ht
    · rcases hx : tagAux d ts with ⟨ys,D⟩
      simp only [tagAux,if_neg hl,hx,Prod.fst,WideCreditGap]
      constructor
      · rcases hCB with he|he
        · have hp := heq he
          subst C; subst p; exact hg
        · right; omega
      · have hh := ih (2*B) (2*C) v v d (by omega) (by rcases hCB with hCB|hCB; left; omega; right; omega) (by omega) (by omega) ht
        simpa only [hx,Prod.fst] using hh

theorem wideGapSnoc (B p : Nat) (ts : List Tag) (t : Tag) (h : WideCreditGap B p ts)
    (ht : t.2=creditLast p ts+4*(B*2^ts.length)-1 ∨ creditLast p ts+8*(B*2^ts.length)-2≤t.2) :
    WideCreditGap B p (ts++[t]) := by
  induction ts generalizing B p with
  | nil => simpa [WideCreditGap,creditLast] using ht
  | cons v ts ih =>
    rcases v with ⟨l,q⟩
    refine ⟨h.1,ih (2*B) q h.2 ?_⟩
    simp only [creditLast,List.length_cons,Nat.pow_succ] at ht
    simpa only [show B*(2^ts.length*2)=2*B*2^ts.length by ac_rfl] using ht

theorem tagNextWide (ts : List Tag) (h : WideCreditGap 4 0 ts) : WideCreditGap 4 0 (tagNext ts) := by
  have H:=tagAuxWide 4 4 0 0 0 ts (by decide) (Or.inl rfl) (by decide) (by simp) h
  have HO:=tagAuxOrdered 0 0 ts (wideGapOrdered 4 0 ts (by decide) h)
  have HL:=tagAuxLength 0 ts
  rcases he : tagAux 0 ts with ⟨ys,D⟩
  rw [he] at H HO HL
  simp only [Prod.fst,Prod.snd,Nat.add_zero] at H HO HL
  simp only [tagNext,he]
  apply wideGapSnoc 4 0 ys _ H
  simp only [Prod.snd]
  by_cases hd : D=0
  · have hlen : ys.length=ts.length := by omega
    have hlast := tagAuxLastNoDrop 0 0 ts (by simpa only [he,Prod.snd] using hd)
    rw [he] at hlast
    simp only [Prod.fst] at hlast
    left
    rw [hlast,hlen]
    have hpos : 0<2^ts.length := Nat.pow_pos (by decide)
    omega
  · right
    have hlt : ys.length<ts.length := by omega
    have hpow := Nat.pow_le_pow_right (n:=2) (by decide) (show ys.length+1≤ts.length by omega)
    rw [Nat.pow_succ] at hpow
    have hpos : 0<2^ys.length := Nat.pow_pos (by decide)
    omega

theorem tagIterWide (k : Nat) (ts : List Tag) (h : WideCreditGap 4 0 ts) : WideCreditGap 4 0 (tagIter k ts) := by
  induction k generalizing ts with
  | zero => exact h
  | succ k ih => exact ih _ (tagNextWide ts h)

theorem firstTagsWide : WideCreditGap 4 0 firstTags := by simp [WideCreditGap,firstTags]

#print axioms tagIterWide
#print axioms firstTagsWide
end F421CreditLedger

namespace BB6Coverage.Agent41F421.EpochWords
open F421TertiaryGuard
open F421CreditLedger F421SecondaryLifetimes

/-- Wider gap: a single exact-budget row, or at least two original birth
    increments after normalization. -/
def wideQ (k B : Nat) : List PC → Prop
  | [] => True
  | c::cs => (c.q=k*B-1 ∨ (k+4)*B-2≤c.q) ∧ wideQ k (2*B) cs

theorem wideCreditToQ (B p : Nat) (ts : List Tag) (cs : List PC)
    (hB : 1≤B) (hg : WideCreditGap B p ts) (he : augQ B cs=creditDiff p ts) : wideQ 3 B cs := by
  induction cs generalizing B p ts with
  | nil => trivial
  | cons c cs ih =>
    cases ts with
    | nil => simp [augQ,creditDiff] at he
    | cons t ts =>
      rcases t with ⟨l,q⟩
      simp only [augQ,creditDiff,List.cons.injEq] at he
      refine ⟨?_,ih (2*B) q ts (by omega) hg.2 he.2⟩
      rcases hg.1 with h|h
      · left; omega
      · right; omega

/-- Rank compression through A preserves the wide dichotomy. -/
theorem drainAWide (k B C carry : Nat) (cs : List PC)
    (hB : 1≤B) (hC : 1≤C) (hCB : C=B ∨ 2*C≤B) (hc : C=B → carry=0)
    (hp : sPGood (k+1) B cs) (hq : wideQ 3 B cs) :
    let (ds,H,r) := drain (B-1) carry (dec cs)
    wideQ 4 C ds ∧ ds.length≤cs.length ∧ (C=B → ds.length=cs.length → r=0) := by
  induction cs generalizing B C carry with
  | nil => simpa [drain,dec,wideQ] using hc
  | cons c cs ih =>
    obtain ⟨hp,ht⟩ := hp
    obtain ⟨hq,hqt⟩ := hq
    have hready := sPgoodStep k B c hB hp
    have hBC : C≤B := by rcases hCB with hCB|hCB <;> omega
    let d : PC := ⟨c.p-1,c.q⟩
    rw [show dec (c::cs)=d::dec cs from rfl]
    have hcap : 2*(B-1)+1=2*B-1 := by omega
    by_cases hz : c.p=2*B
    · have hd : d.p≤2*B-1 := by dsimp [d]; omega
      have hd' : (d.p+1)/2=B := by dsimp [d]; omega
      have hi := ih (2*B) C (carry+c.q+B) (by omega) hC (Or.inr (by omega)) (by omega) ht hqt
      simp only [drain,hcap,if_pos hd,hd',show B-1+B=2*B-1 by omega]
      rcases he : drain (2*B-1) (carry+c.q+B) (dec cs) with ⟨ds,H,r⟩
      rw [he] at hi
      exact ⟨hi.1,by simp; omega,by simp; omega⟩
    · have hs := hready.2.resolve_left hz
      have hd : ¬d.p≤2*B-1 := by dsimp [d]; omega
      have hi := ih (2*B) (2*C) 0 (by omega) (by omega)
        (by rcases hCB with hCB|hCB; left; omega; right; omega) (by simp) ht hqt
      simp only [drain,hcap,if_neg hd]
      rcases he : drain (2*B-1) 0 (dec cs) with ⟨ds,H,r⟩
      rw [he] at hi
      refine ⟨⟨?_,hi.1⟩,by simp; exact hi.2.1,?_⟩
      · change d.q+(B-1)+1+carry=4*C-1 ∨ 8*C-2≤d.q+(B-1)+1+carry
        dsimp [d]
        rcases hCB with he|he
        · have hc' := hc he
          rcases hq with hq|hq
          · left; omega
          · right; omega
        · right; rcases hq with hq|hq <;> omega
      · intro h hlen
        exact hi.2.2 (by omega) (by simpa using hlen)

def wideP (B : Nat) : List PC → Prop
  | [] => True
  | c::cs => (c.p=2*B ∨ 6*B-1≤c.p) ∧ 2≤c.q ∧ wideP (2*B) cs

theorem finishCrossWide (b x C : Nat) (cs : List PC)
    (hC : 1≤C) (hx : 3≤x) (hp : pLower 3 cs)
    (hq : wideQ 4 C cs)
    (hb : b=4*(C*2^cs.length)-1 ∨ 8*(C*2^cs.length)-2≤b) :
    wideP C (strictFinish C (crossDirect b x cs)) := by
  induction cs generalizing x C with
  | nil =>
    simp only [List.length_nil,Nat.pow_zero,Nat.mul_one] at hb
    change (b-(2*C-1)=2*C ∨ 6*C-1≤b-(2*C-1)) ∧ 2≤x-1+C ∧ True
    refine ⟨?_,by omega,trivial⟩
    rcases hb with hb|hb
    · left; omega
    · right; omega
  | cons c cs ih =>
    obtain ⟨hq,hqt⟩ := hq
    have hpc := hp c (by simp)
    have hb' : b=4*(2*C*2^cs.length)-1 ∨ 8*(2*C*2^cs.length)-2≤b := by
      simpa only [List.length_cons,Nat.pow_succ,show C*(2^cs.length*2)=2*C*2^cs.length by ac_rfl] using hb
    change (c.q-(2*C-1)=2*C ∨ 6*C-1≤c.q-(2*C-1)) ∧ 2≤x-1+C ∧ _
    refine ⟨?_,by omega,ih c.p (2*C) (by omega) hpc (fun z hz => hp z (by simp [hz])) hqt hb'⟩
    rcases hq with hq|hq
    · left; omega
    · right; omega

theorem postABWide (a b x : Nat) (cs : List PC)
    (hg : sPrimary 1 a b cs) (hb : b=3*2^cs.length-1)
    (hx : 4≤x) (hq : wideQ 3 1 cs) :
    wideP 1 (postABParams a b x cs).2.2 := by
  have hA := sDrainA 0 1 1 0 cs (by decide) (by decide) (by decide) (by decide) (by simp) hg.2.2.1 hg.2.2.2.1
  have hG := drainAWide 0 1 1 0 cs (by decide) (by decide) (Or.inl rfl) (by simp) hg.2.2.1 hq
  unfold postABParams
  rcases he : drain 0 0 (dec cs) with ⟨as,A,r⟩
  simp only [Nat.sub_self,Nat.one_mul,he] at hA hG
  obtain ⟨_,hH,hpA,_,hlen⟩ := hA
  obtain ⟨hQ,_,hr⟩ := hG
  have hM : 0<2^cs.length := Nat.pow_pos (by decide)
  have hD : 0<2^as.length := Nat.pow_pos (by decide)
  apply finishCrossWide _ _ _ _ (by decide) (by omega) (sPgoodLower 0 1 as (by decide) hpA) hQ
  simp only [Nat.one_mul]
  by_cases h : as.length=cs.length
  · left
    have hr' := hr trivial h
    rw [h]
    omega
  · right
    have hp := Nat.pow_le_pow_right (n:=2) (by decide) (show as.length+1≤cs.length by omega)
    rw [Nat.pow_succ] at hp
    omega

/-- C survivors have at least 4B-1 P at their new ranks. -/
def pWideLower (B : Nat) : List PC → Prop
  | [] => True
  | c::cs => 4*B-1≤c.p ∧ pWideLower (2*B) cs

theorem markedWideLower (B C carry : Nat) (cs : List PC) (hB : 1≤B) (hCB : C≤B) (hp : wideP B cs) :
    pWideLower C (drain (B-1) carry (dec cs)).1 := by
  induction cs generalizing B C carry with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨hp,hq,ht⟩ := hp
    let d : PC := ⟨c.p-1,c.q⟩
    rw [show dec (c::cs)=d::dec cs from rfl]
    have hcap : 2*(B-1)+1=2*B-1 := by omega
    by_cases hz : c.p=2*B
    · have hd : d.p≤2*B-1 := by dsimp [d]; omega
      have hd' : (d.p+1)/2=B := by dsimp [d]; omega
      simpa only [drain,hcap,if_pos hd,hd',show B-1+B=2*B-1 by omega] using
        ih (2*B) C (carry+c.q+B) (by omega) (by omega) ht
    · have hs := hp.resolve_left hz
      have hd : ¬d.p≤2*B-1 := by dsimp [d]; omega
      have hi := ih (2*B) (2*C) 0 (by omega) (by omega) ht
      simp only [drain,hcap,if_neg hd]
      rcases he : drain (2*B-1) 0 (dec cs) with ⟨ds,H,r⟩
      rw [he] at hi
      refine ⟨?_,hi⟩
      change 4*C-1≤d.p-(2*B-1)
      dsimp [d]; omega

#print axioms wideCreditToQ
#print axioms postABWide
#print axioms markedWideLower
end BB6Coverage.Agent41F421.EpochWords

namespace F421PostSecondarySeed
open F421CreditLedger F421PendingData F421TertiaryGuard F421SecondaryLifetimes
open BB6Coverage.Agent41F421.EpochWords

attribute [local irreducible] tagIter wideQ

theorem endpointWide (k : Nat) (ts : List Tag) (s : Nat × Nat × List PC)
    (cs : List PC) (hg : WideCreditGap 4 0 ts)
    (he : s.2.2.drop 2=cs)
    (h : ∃ a' b' ds, s=(a',b',⟨2818045,131073⟩::⟨6946811,2883586⟩::ds) ∧
        pProjection ds=physicalP 4 ((tagIter k ts).map Prod.fst) ∧
        F421SecondaryLifetimes.augQ 4 ds=creditDiff 0 (tagIter k ts) ∧
        a'=2*2^(ds.length+2)-1 ∧ b'=3*2^(ds.length+2)-1) :
    wideQ 3 1 (⟨2818045,131073⟩::⟨6946811,2883586⟩::cs) := by
  obtain ⟨a',b',ds,hs,hp,hq,ha,hb⟩ := h
  rw [hs] at he
  change ds=cs at he
  subst cs
  simp only [wideQ]
  exact ⟨Or.inr (by decide),Or.inr (by decide),wideCreditToQ 4 0 (tagIter k ts) ds (by decide) (tagIterWide k ts hg) hq⟩

theorem seedWide : wideQ 3 1 cells := by
  have he : (sIter 32750 (2047,3071,firstPrimary)).2.2.drop 2=F421PhysicalSource.decode 4 0 factoredEndpoint := by
    rw [source_endpoint]
    rfl
  exact endpointWide 32750 firstTags _ _ firstTagsWide he firstCreditEndpoint

#print axioms seedWide
end F421PostSecondarySeed
