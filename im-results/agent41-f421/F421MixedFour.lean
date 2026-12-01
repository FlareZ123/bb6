import F421SecondaryFlexible

namespace BB6Coverage.Agent41F421.EpochWords
open F421TertiaryGuard (Cell QBudget)

/-- The original P run either has a protected horizon or is a positive
multiple of four. The latter class permits arbitrary even terminal deletion,
not just full positional lifetime deletion. -/
def mixedFour (k B : Nat) : List Nat → Prop
  | [] => True
  | p::ps => (2*B*k+3≤p ∨ (4≤p ∧ p%4=0)) ∧ mixedFour k (2*B) ps

def mixedFourFrame (k : Nat) (ps : List Nat) : Prop :=
  ∃ x y zs, ps=x::y::zs ∧ 2*k+3≤x ∧ 4*k+3≤y ∧ mixedFour k 4 zs

theorem mixedFour_append (k B p : Nat) (ps : List Nat)
    (hg : mixedFour k B ps) (hp : 4≤p) (he : p%4=0) :
    mixedFour k B (ps++[p]) := by
  induction ps generalizing B with
  | nil => exact ⟨Or.inr ⟨hp,he⟩,trivial⟩
  | cons x xs ih => exact ⟨hg.1,ih _ hg.2⟩

/-- A drain on a mixed suffix preserves the invariant with one less unit.
B is the input positional scale, D the output scale, and h+1 is the
half-threshold. They need not be equal, which allows underfull deletions. -/
theorem mixedFourDrain (k B D h : Nat) (ps : List Nat)
    (hDB : D≤B) (hC : h+1≤B) (hEven : (h+1)%2=0)
    (hg : mixedFour (k+1) B ps) :
    pOnlyDrainSafe h (ps.map (·-1)) ∧
    mixedFour k D (pOnlyDrain h (ps.map (·-1))).1 ∧
    ((pOnlyDrain h (ps.map (·-1))).2+1)%2=0 := by
  induction ps generalizing B D h with
  | nil => exact ⟨trivial,trivial,hEven⟩
  | cons p ps ih =>
    have hp : 4≤p := by
      rcases hg.1 with hb|hd
      · have hb' : 1≤B := by omega
        have hmul : 2*B ≤ 2*B*(k+1) := by rw [Nat.mul_succ]; omega
        omega
      · exact hd.1
    by_cases hd : p-1≤2*h+1
    · have hnot : ¬2*B*(k+1)+3≤p := by rw [Nat.mul_succ]; omega
      have hfour := hg.1.resolve_left hnot
      let h' := h+(p-1+1)/2
      have hC' : h'+1≤2*B := by dsimp [h']; omega
      have hEven' : (h'+1)%2=0 := by dsimp [h']; omega
      have hrec := ih (2*B) D h' (by omega) hC' hEven' hg.2
      have htail : pOnlyDrainSafe (h+(min (p-1) (2*h+1)+1)/2) (ps.map (·-1)) := by
        simpa [Nat.min_eq_left hd,h'] using hrec.1
      refine ⟨?_,?_⟩
      · change 1≤p-1 ∧ ((p-1≤2*h+1) → (p-1)%2=1) ∧
          ((2*h+1<p-1) → 3≤p-1-(2*h+1)) ∧ _ 
        exact ⟨by omega,fun _ => by omega,fun _ => by omega,htail⟩
      · simpa [pOnlyDrain,hd,h'] using hrec.2
    · have hrec := ih (2*B) (2*D) (2*h+1) (by omega) (by omega) (by omega) hg.2
      have hrow : 2*D*k+3≤p-1-(2*h+1) ∨
          (4≤p-1-(2*h+1) ∧ (p-1-(2*h+1))%4=0) := by
        rcases hg.1 with hb|hf
        · left
          rw [Nat.mul_succ] at hb
          have hm : (2*D)*k≤(2*B)*k := Nat.mul_le_mul_right k (by omega)
          omega
        · right
          omega
      have hlow : 3≤p-1-(2*h+1) := by
        rcases hrow with h|h <;> omega
      have hnext : h+(min (p-1) (2*h+1)+1)/2=2*h+1 := by
        rw [Nat.min_eq_right (by omega : 2*h+1≤p-1)]
        omega
      rcases he : pOnlyDrain (2*h+1) (ps.map (·-1)) with ⟨ys,H⟩
      rw [he] at hrec
      refine ⟨?_,?_⟩
      · change 1≤p-1 ∧ ((p-1≤2*h+1) → (p-1)%2=1) ∧
          ((2*h+1<p-1) → 3≤p-1-(2*h+1)) ∧ _
        rw [hnext]
        exact ⟨by omega,fun _ => by omega,fun _ => hlow,hrec.1⟩
      · simp only [List.map_cons,pOnlyDrain,ite_eq_right hd,he,Prod.fst,Prod.snd]
        exact ⟨⟨hrow,hrec.2.1⟩,hrec.2.2⟩

/-- The two far rows are never deleted within the protected horizon.
They initialize the suffix clock to 4, and all later births stay divisible
by four even if the terminal clock has a defect from an underfull deletion. -/
theorem mixedFourFrameStep (k : Nat) (ps : List Nat)
    (hg : mixedFourFrame (k+1) ps) :
    pOnlyDrainSafe 0 (ps.map (·-1)) ∧
    mixedFourFrame k (pOnlyFlexStep (2*2^ps.length-1) ps).2 := by
  obtain ⟨x,y,zs,rfl,hx,hy,hz⟩ := hg
  have h := mixedFourDrain k 4 4 3 zs (by decide) (by decide) (by decide) hz
  rcases he : pOnlyDrain 3 (zs.map (·-1)) with ⟨ys,H⟩
  rw [he] at h
  have hxd : ¬x-1≤2*0+1 := by omega
  have hyd : ¬y-1≤2*1+1 := by omega
  have e : pOnlyDrain 0 ((x::y::zs).map (·-1)) =
      ((x-2)::(y-4)::ys,H) := by
    simp only [List.map_cons,pOnlyDrain,ite_eq_right hxd,Nat.mul_zero,Nat.zero_add]
    simp only [show 2*1+1=3 by decide,ite_eq_right (show ¬y-1≤3 by omega),he]
    congr 2 <;> omega
  refine ⟨?_,?_⟩
  · simp only [List.map_cons,pOnlyDrainSafe]
    rw [Nat.min_eq_right (by omega : 2*0+1≤x-1)]
    change (1≤x-1) ∧ ((x-1≤1) → (x-1)%2=1) ∧ ((1<x-1) → 3≤x-1-1) ∧
      pOnlyDrainSafe 1 ((y::zs).map (·-1))
    refine ⟨by omega,fun _ => by omega,fun _ => by omega,?_⟩
    simp only [List.map_cons,pOnlyDrainSafe]
    rw [Nat.min_eq_right (by omega : 2*1+1≤y-1)]
    change (1≤y-1) ∧ ((y-1≤3) → (y-1)%2=1) ∧ ((3<y-1) → 3≤y-1-3) ∧
      pOnlyDrainSafe 3 (zs.map (·-1))
    exact ⟨by omega,fun _ => by omega,fun _ => by omega,h.1⟩
  · let birth := (2*2^(x::y::zs).length-1)+3+2*H
    have hpow : 2^(zs.length+1+1)=4*2^zs.length := by
      simp only [List.length_cons,Nat.pow_succ]
      omega
    have hpos : 1≤2^zs.length := Nat.pow_pos (by decide)
    have hbirth : 4≤birth := by dsimp [birth]; rw [hpow]; omega
    have heven : birth%4=0 := by
      have hh := h.2.2
      change (H+1)%2=0 at hh
      dsimp [birth]
      rw [hpow]
      omega
    refine ⟨x-2,y-4,ys++[birth],?_,by omega,by omega,mixedFour_append _ _ _ _ h.2.1 hbirth heven⟩
    simp only [pOnlyFlexStep,e,Prod.snd,List.cons_append,birth]

theorem mixedFourSafeIter (k : Nat) (ps : List Nat) (hg : mixedFourFrame k ps) :
    pOnlyFlexSafeIter k ps := by
  induction k generalizing ps with
  | zero => trivial
  | succ k ih =>
    have h := mixedFourFrameStep k ps hg
    exact ⟨h.1,ih _ h.2⟩

/-- Any finite P-only safety horizon can be transported through the full
source flexible cycle, without requiring the whole marker countdown. -/
theorem secondaryFlexiblePrefix (k a b x y : Nat) (cs : List PC) (xs : List TC) (U : List Bool)
    (hf : sFrame a b cs)
    (hp : pOnlyFlexSafeIter k (flexPValues cs))
    (hx : k+3≤x) (hy : k+2≤y) (hc : k≤counter xs) (hg : stailGood xs) :
    ∃ a' b' ds ys, sFrame a' b' ds ∧ counter ys+k=counter xs ∧ stailGood ys ∧
      reaches k (sbody a b x y cs xs U) (sbody a' b' (x-k) (y-k) ds ys U) := by
  induction k generalizing a b x y cs xs with
  | zero =>
    refine ⟨a,b,cs,xs,hf,by omega,hg,?_⟩
    simp only [Nat.sub_zero]
    exact ⟨0,by decide,rfl⟩
  | succ k ih =>
    obtain ⟨lo,c,hi,he,hclear,hmarked,hgood,hcount⟩ := sDecrement xs hg (by omega)
    rw [he] at hc hg hcount ⊢
    have hsafe : sDrainSafe cs :=
      (sDrainSafe_iff_pOnlyDrainSafe cs hf.2.2.2.1).mpr hp.1
    have hstep := secondaryFlexibleCycle a b x y cs lo hi c U hf hsafe
      (by omega) (by omega) hg hclear hmarked
    rcases hn : sFlexNext a b cs with ⟨a1,b1,cs1⟩
    rw [hn] at hstep
    have hproj := sFlexNext_pOnlyProjection a b cs
    rw [hn] at hproj
    have hP : (pOnlyFlexStep a (flexPValues cs)).2=flexPValues cs1 := congrArg Prod.snd hproj
    have hnext : pOnlyFlexSafeIter k (flexPValues cs1) := by
      rw [←hP,hf.1]
      simpa only [flexPValues,List.length_map] using hp.2
    obtain ⟨a2,b2,ds,ys,hframe,hc2,hgood2,hreach⟩ :=
      ih a1 b1 (x-1) (y-1) cs1 (sTouch lo++sTarget c::hi)
        hstep.1 hnext (by omega) (by omega) (by omega) hgood
    refine ⟨a2,b2,ds,ys,hframe,by omega,hgood2,?_⟩
    have ht := reachesTrans hstep.2 hreach
    simpa only [show 1+k=k+1 by omega,show x-1-k=x-(k+1) by omega,
      show y-1-k=y-(k+1) by omega] using ht

#print axioms mixedFourDrain
#print axioms mixedFourSafeIter
#print axioms secondaryFlexiblePrefix
end BB6Coverage.Agent41F421.EpochWords
