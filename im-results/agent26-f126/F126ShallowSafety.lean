import F126RunOrbit
import F126ShallowF1

namespace BB6.Agent26F126ShallowSafety
open BB6.Agent26F126LeftPass BB6.Agent26F126RunModel
open BB6.Agent26F126HeadArithmetic BB6.Agent26F126RunOrbit

/-- All untouched complete runs are long enough for every scan rule. -/
def Long (rs : Runs) : Prop := ∀ gx ∈ rs, 0<gx.1 ∧ 6≤gx.2

theorem scan_long (rs : Runs) (h : Long rs) (m : Bool) (n : Nat) (ns : List Nat) :
    ∃ t, scan m n ns rs=some t := by
  induction rs generalizing m n ns with
  | nil => exact ⟨_,rfl⟩
  | cons gx rs ih =>
    rcases gx with ⟨g,x⟩
    have hgx := h (g,x) (by simp)
    have hg : 0<g := hgx.1
    have hx : 6≤x := hgx.2
    have hl : Long rs := by intro a ha; exact h a (by simp [ha])
    by_cases hw : 4≤g
    · exact ⟨wideTurn m n ns g x rs,by simp [scan,hw]⟩
    · have hcases : g=1 ∨ g=2 ∨ g=3 := by omega
      rcases hcases with rfl|rfl|rfl <;> cases m
      all_goals
        simp [scan,pick,need,show 2≤x by omega,show 3≤x by omega,show 4≤x by omega]
        try exact ih hl _ _ _

/-- A surviving marker after a shallow hit is either at the tip, or has
one preceding complete run with gap one or three and even head mode. -/
inductive Post where
  | tip (m : Bool)
  | one1 (a : Nat)
  | one3 (a : Nat)
  deriving Repr

def Post.mode : Post → Bool
  | .tip m => m
  | _ => false

def Post.runs : Post → Nat → Runs → Runs
  | .tip _,x,rs => (1,x)::rs
  | .one1 a,x,rs => (1,a)::(1,x)::rs
  | .one3 a,x,rs => (3,a)::(1,x)::rs

def Post.good : Post → Prop
  | .tip _ => True
  | .one1 a | .one3 a => 6≤a

def Post.rank : Post → Nat
  | .tip false => 0
  | .tip true => 1
  | .one1 a => if a%2=1 then 2 else 0
  | .one3 a => if a%2=0 then 1 else 0

def marked (u : Nat) (p : Post) (x : Nat) (rs : Runs) : Word :=
  ⟨u,p.mode,p.runs x rs⟩

/-- At rank zero a marked surviving run is crossed immediately, not
postponed behind a wide turn. The entire original suffix is untouched
until this crossing. The resulting mode and buffer may depend on parity. -/
theorem rank_zero_cross (p : Post) (x n : Nat) (rs : Runs)
    (hp : p.good) (hr : p.rank=0) (hx : 3≤x) :
    ∃ m b bs, scan p.mode n [] (p.runs x rs)=scan m b bs rs := by
  cases p with
  | tip m =>
    cases m
    · exact ⟨!((x-3)%2==1),2*((x-3)/2)+Gap.a1.base,Gap.a1.extra++[n],by simp [Post.mode,Post.runs,scan,pick,need,hx]⟩
    · simp [Post.rank] at hr
  | one1 a =>
    have ha : 6≤a := hp
    have he : a%2=0 := by
      change (if a%2=1 then 2 else 0)=0 at hr
      by_cases hh : a%2=1 <;> simp [hh] at hr <;> omega
    have hpar : (a-3)%2=1 := by omega
    exact ⟨!((x-3)%2==1),2*((x-3)/2)+Gap.a1.base,Gap.a1.extra++(2*((a-3)/2)+Gap.a1.base)::(Gap.a1.extra++[n]),by simp [Post.mode,Post.runs,scan,pick,need,hx,show 3≤a by omega,hpar]⟩
  | one3 a =>
    have ha : 6≤a := hp
    have ho : a%2=1 := by
      change (if a%2=0 then 1 else 0)=0 at hr
      by_cases hh : a%2=0 <;> simp [hh] at hr <;> omega
    have hpar : (a-2)%2=1 := by omega
    exact ⟨!((x-3)%2==1),2*((x-3)/2)+Gap.a1.base,Gap.a1.extra++(2*((a-2)/2)+Gap.a3.base)::(Gap.a3.extra++[n]),by simp [Post.mode,Post.runs,scan,pick,need,hx,show 2≤a by omega,hpar]⟩

/-- Consequently the rank-zero marker can never cause a missing scan if
the unprocessed tail consists of long blocks. -/
theorem rank_zero_available (p : Post) (x n : Nat) (rs : Runs)
    (hp : p.good) (hr : p.rank=0) (hx : 3≤x) (hl : Long rs) :
    ∃ t, scan p.mode n [] (p.runs x rs)=some t := by
  obtain ⟨m,b,bs,h⟩ := rank_zero_cross p x n rs hp hr hx
  rw [h]
  exact scan_long rs hl m b bs

theorem hit_tip (u x : Nat) (rs : Runs) (hu : 12≤u) (hx : 4≤x) :
    next (marked u (.tip true) x rs)=some (marked (u+1) (.tip false) (x-1) rs) := by
  have hn : 2*u-5+3=2*u-2 := by omega
  have hy : 2*u-2≠3 := by omega
  have hg : 2*u-5+2≤2*u-2 := by omega
  have hc : (2*u-2+5)/2=u+1 := by omega
  have hm : (2*u-2)%2=0 := by omega
  simp [next,ordinary,marked,Post.mode,Post.runs,proper,scan,right,tip,coordinate,
    hu,show 0<x by omega,show 2≤x by omega,show 0<x-1 by omega,hn,hy,hg,hc,hm]

theorem hit_one1 (u a x : Nat) (rs : Runs) (hu : 12≤u) (ha : 3≤a)
    (hodd : a%2=1) (hx : 4≤x) :
    next (marked u (.one1 a) x rs)=
      some ⟨3*(u/2),false,(1+2*(u%2),a+5)::(1,x-1)::rs⟩ := by
  have hp : (a-3)%2=0 := by omega
  have hb : 2*((a-3)/2)+4=a+1 := by omega
  have hn : 2*u-5≠2 := by omega
  have hg : 2*u-5-2=2*u-7 := by omega
  have hs : a+1+3+1=a+5 := by omega
  simp [next,ordinary,marked,Post.mode,Post.runs,proper,scan,pick,need,Gap.base,Gap.extra,
    right,hu,show 0<a by omega,show 3≤a by omega,show 2≤x by omega,hp,hb,hn,hg,hs]

theorem hit_one3 (u a x : Nat) (rs : Runs) (hu : 12≤u) (ha : 2≤a)
    (heven : a%2=0) (hx : 4≤x) :
    next (marked u (.one3 a) x rs)=
      some (marked (u+a/2+3) (.tip false) (x-1) rs) := by
  have hp : (a-2)%2=0 := by omega
  have hb : 2*((a-2)/2)+2=a := by omega
  have hy : 2*u-5+(a+3+4)=2*u+a+2 := by omega
  have hy3 : 2*u+a+2≠3 := by omega
  have hg : 2*u-4+2≤2*u+a+2 := by omega
  have hc : (2*u+a+2+5)/2=u+a/2+3 := by omega
  have hm : (2*u+a+2)%2=0 := by omega
  simp [next,ordinary,marked,Post.mode,Post.runs,proper,scan,pick,need,Gap.base,Gap.extra,
    right,tip,coordinate,hu,show 0<a by omega,show 2≤a by omega,show 2≤x by omega,
    show 0<x-1 by omega,hp,hb,hy,hy3,hg,hc,hm]

/-- Once a shallow hit has created a protected marker, the very next
section either crosses that marker, or executes another strictly
rank-decreasing hit. Thus there are no intervening postponement sections
before the marker is crossed. -/
theorem next_hit_decreases (u x : Nat) (p : Post) (rs : Runs)
    (hu : 12≤u) (hp : p.good) (hr : 0<p.rank) (hx : 4≤x) :
    ∃ u' p', next (marked u p x rs)=some (marked u' p' (x-1) rs) ∧
      12≤u' ∧ p'.good ∧ p'.rank<p.rank := by
  cases p with
  | tip m =>
    cases m
    · simp [Post.rank] at hr
    · exact ⟨u+1,.tip false,hit_tip u x rs hu hx,by omega,trivial,by decide⟩
  | one1 a =>
    have ha : 6≤a := hp
    have ho : a%2=1 := by
      change 0<(if a%2=1 then 2 else 0) at hr
      by_cases hh : a%2=1 <;> simp [hh] at hr <;> omega
    have hn := hit_one1 u a x rs hu (by omega) ho hx
    by_cases h : u%2=0
    · refine ⟨3*(u/2),.one1 (a+5),?_,by omega,?_,?_⟩
      · simpa [marked,Post.mode,Post.runs,h] using hn
      · change 6≤a+5; omega
      · have he : (a+5)%2=0 := by omega
        simp [Post.rank,ho,he]
    · have h' : u%2=1 := by omega
      refine ⟨3*(u/2),.one3 (a+5),?_,by omega,?_,?_⟩
      · simpa [marked,Post.mode,Post.runs,h'] using hn
      · change 6≤a+5; omega
      · have he : (a+5)%2=0 := by omega
        simp [Post.rank,ho,he]
  | one3 a =>
    have ha : 6≤a := hp
    have he : a%2=0 := by
      change 0<(if a%2=0 then 1 else 0) at hr
      by_cases hh : a%2=0 <;> simp [hh] at hr <;> omega
    exact ⟨u+a/2+3,.tip false,hit_one3 u a x rs hu (by omega) he hx,by omega,trivial,by simp [Post.rank,he]⟩

/-- The debt budget x≥3+rank is inductive through every further hit, so
the marker still has at least three ones when eventually crossed. -/
theorem protected_hit (u x : Nat) (p : Post) (rs : Runs)
    (hu : 12≤u) (hp : p.good) (hr : 0<p.rank) (hx : 3+p.rank≤x) :
    ∃ u' p', next (marked u p x rs)=some (marked u' p' (x-1) rs) ∧
      12≤u' ∧ p'.good ∧ 3+p'.rank≤x-1 ∧ p'.rank<p.rank := by
  obtain ⟨u',p',hn,hu',hp',hr'⟩ := next_hit_decreases u x p rs hu hp hr (by omega)
  exact ⟨u',p',hn,hu',hp',by omega,hr'⟩

#print axioms scan_long
#print axioms rank_zero_cross
#print axioms rank_zero_available
#print axioms hit_tip
#print axioms hit_one1
#print axioms hit_one3
#print axioms next_hit_decreases
#print axioms protected_hit
end BB6.Agent26F126ShallowSafety
