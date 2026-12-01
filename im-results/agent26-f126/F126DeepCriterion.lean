import F126ShallowClosure

namespace BB6.Agent26F126DeepCriterion
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent26F126GapDrain
open BB6.Agent26F126LeftPass BB6.Agent26F126RunModel
open BB6.Agent26F126RunOrbit BB6.Agent26F126RunTotal
open BB6.Agent26F126ShallowClosure
open BB6.Agent26F126ShallowSafety (Post marked)

/-- The exact left scan reaches an F1 turn after k completed crossings.
This relation does not inspect head magnitude or guess reset parity. -/
inductive HitAt : Bool → Runs → Nat → Nat → Runs → Prop where
  | here (x : Nat) (tail : Runs) :
      HitAt true ((1,x)::tail) 0 x tail
  | cross (m : Bool) (g aLen : Nat) (rs : Runs) (a : Gap)
      (k x : Nat) (tail : Runs)
      (hg : ¬4≤g) (hf : ¬(m && g==1)=true)
      (ha : pick m g=some a) (hx : need a≤aLen)
      (h : HitAt (!((aLen-need a)%2==1)) rs k x tail) :
      HitAt m ((g,aLen)::rs) (k+1) x tail

def NoDeep (w : Word) : Prop :=
  ¬∃ k x tail, 2≤k ∧ HitAt w.mode w.rs k x tail

def Classified (m : Bool) (rs : Runs) : Prop :=
  CleanStop m rs ∨ ∃ k x tail, 6≤x ∧ Long tail ∧ HitAt m rs k x tail

theorem classify_cross (m : Bool) (g aLen : Nat) (rs : Runs) (a : Gap)
    (hg : ¬4≤g) (hf : ¬(m && g==1)=true)
    (ha : pick m g=some a) (hx : need a≤aLen)
    (h : Classified (!((aLen-need a)%2==1)) rs) :
    Classified m ((g,aLen)::rs) := by
  rcases h with hc|⟨k,x,tail,hx',hl,hh⟩
  · exact Or.inl (.cross m g aLen rs a hg hf ha hx hc)
  · exact Or.inr ⟨k+1,x,tail,hx',hl,.cross m g aLen rs a k x tail hg hf ha hx hh⟩

/-- A long suffix can only stop cleanly or hit a fresh long F1 target. -/
theorem classify_long (m : Bool) (rs : Runs) (hl : Long rs) :
    Classified m rs := by
  induction rs generalizing m with
  | nil => exact Or.inl (.blank m)
  | cons gx rs ih =>
    rcases gx with ⟨g,x⟩
    have hgx := hl (g,x) (by simp)
    have hg : 0<g := hgx.1
    have hx : 6≤x := hgx.2
    have ht : Long rs := by intro a ha; exact hl a (by simp [ha])
    by_cases hw : 4≤g
    · exact Or.inl (.wide m g x rs hw hx ht)
    · have hcases : g=1 ∨ g=2 ∨ g=3 := by omega
      rcases hcases with rfl|rfl|rfl <;> cases m
      · exact classify_cross false 1 x rs .a1 (by decide) (by decide) rfl (by change 3≤x; omega) (ih _ ht)
      · exact Or.inr ⟨0,x,rs,hx,ht,.here x rs⟩
      · exact classify_cross false 2 x rs .a2 (by decide) (by decide) rfl (by change 4≤x; omega) (ih _ ht)
      · exact classify_cross true 2 x rs .f2 (by decide) (by decide) rfl (by change 4≤x; omega) (ih _ ht)
      · exact classify_cross false 3 x rs .a3 (by decide) (by decide) rfl (by change 2≤x; omega) (ih _ ht)
      · exact classify_cross true 3 x rs .f3 (by decide) (by decide) rfl (by change 2≤x; omega) (ih _ ht)

/-- When a protected marker has rank zero, it and its optional prefix
are crossed; any next F1 target must lie in the fresh long suffix. -/
theorem classify_consumed (p : Post) (x : Nat) (rs : Runs)
    (hp : p.good) (hr : p.rank=0) (hx : 3≤x) (hl : Long rs) :
    Classified p.mode (p.runs x rs) := by
  have hc := classify_cross false 1 x rs .a1 (by decide) (by decide) rfl
    (by change 3≤x; omega) (classify_long _ rs hl)
  cases p with
  | tip m =>
    cases m
    · exact hc
    · simp [Post.rank] at hr
  | one1 a =>
    have ha : 6≤a := hp
    have he : a%2=0 := by
      change (if a%2=1 then 2 else 0)=0 at hr
      by_cases h : a%2=1 <;> simp [h] at hr <;> omega
    have hpar : (a-3)%2=1 := by omega
    exact classify_cross false 1 a ((1,x)::rs) .a1 (by decide) (by decide) rfl
      (by change 3≤a; omega) (by simpa [need,hpar] using hc)
  | one3 a =>
    have ha : 6≤a := hp
    have ho : a%2=1 := by
      change (if a%2=0 then 1 else 0)=0 at hr
      by_cases h : a%2=0 <;> simp [h] at hr <;> omega
    have hpar : (a-2)%2=1 := by omega
    exact classify_cross false 3 a ((1,x)::rs) .a3 (by decide) (by decide) rfl
      (by change 2≤a; omega) (by simpa [need,hpar] using hc)

private theorem hit_zero {m : Bool} {rs : Runs} {x : Nat} {tail : Runs}
    (h : HitAt m rs 0 x tail) : m=true ∧ rs=(1,x)::tail := by
  cases h
  exact ⟨rfl,rfl⟩

theorem shallow_fresh {m : Bool} {rs : Runs} {k x : Nat} {tail : Runs}
    (u : Nat) (h : HitAt m rs k x tail) (hk : k≤1)
    (hx : 6≤x) (hl : Long tail) : FreshHit ⟨u,m,rs⟩ := by
  cases h with
  | here x tail => exact .tip u x tail hx hl
  | cross m g aLen rs a k x tail hg hf ha hn h =>
    have hk0 : k=0 := by omega
    subst k
    obtain ⟨hm,hrs⟩ := hit_zero h
    subst rs
    have hg0 : g≠0 := by intro hh; subst g; cases m <;> simp [pick] at ha
    have hgcases : g=1 ∨ g=2 ∨ g=3 := by omega
    rcases hgcases with rfl|rfl|rfl <;> cases m
    · simp [pick] at ha
      subst a
      simp [need] at hn hm
      exact .a1 u aLen x tail hn (by omega) hx hl
    · simp at hf
    · simp [pick] at ha
      subst a
      simp [need] at hn hm
      exact .a2 u aLen x tail hn (by omega) hx hl
    · simp [pick] at ha
      subst a
      simp [need] at hn hm
      exact .f2 u aLen x tail hn (by omega) hx hl
    · simp [pick] at ha
      subst a
      simp [need] at hn hm
      exact .a3 u aLen x tail hn (by omega) hx hl
    · simp [pick] at ha
      subst a
      simp [need] at hn hm
      exact .f3 u aLen x tail hn (by omega) hx hl

theorem safe_nodeep_allowed (w : Word) (hs : Safe w) (hd : NoDeep w) :
    Allowed w := by
  have hclass : Classified w.mode w.rs ∨
      ∃ p x rs, w=marked w.u p x rs ∧ p.good ∧ 0<p.rank ∧ 3+p.rank≤x ∧ Long rs := by
    rcases hs with hl|⟨p,x,rs,he,hp,hx,hl⟩
    · exact Or.inl (classify_long w.mode w.rs hl)
    · by_cases hr : p.rank=0
      · left
        rw [he]
        exact classify_consumed p x rs hp hr (by omega) hl
      · exact Or.inr ⟨p,x,rs,he,hp,by omega,hx,hl⟩
  rcases hclass with hc|hp
  · rcases hc with hstop|⟨k,x,tail,hx,hl,hh⟩
    · exact Or.inl hstop
    · right; left
      have hk : k≤1 := by
        by_cases h : k≤1
        · exact h
        · exact False.elim (hd ⟨k,x,tail,by omega,hh⟩)
      cases w with
      | mk u mode rs => exact shallow_fresh u hh hk hx hl
  · exact Or.inr (Or.inr hp)

/-- Explicit sufficient condition for the unresolved genuine blank orbit:
no F1 turn after two or more prior crossings. All shallower interactions,
including repeated shortening, are discharged by the protected invariant. -/
theorem never_if_no_deep
    (hc : ∀ i w, CompactReach i w → Safe w → NoDeep w)
    (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_if_allowed (fun i w hr hs => safe_nodeep_allowed w hs (hc i w hr hs)) m hm

#print axioms classify_long
#print axioms classify_consumed
#print axioms shallow_fresh
#print axioms safe_nodeep_allowed
#print axioms never_if_no_deep
end BB6.Agent26F126DeepCriterion
