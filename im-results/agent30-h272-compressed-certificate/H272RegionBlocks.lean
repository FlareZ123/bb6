import H272Region

namespace H272Region
open H272RankBound

inductive Cong where
  | eq4 (f : Lin) (r : Int)
  | ne4 (f : Lin) (r : Int)
  | eq2 (f : Lin) (r : Int)
  deriving Repr

def Cong.Holds (g : Cong) (p : Point) : Prop :=
  match g with
  | .eq4 f r => f.val p % 4 = r
  | .ne4 f r => f.val p % 4 ≠ r
  | .eq2 f r => f.val p % 2 = r

def Cong.check (g : Cong) (p : Point) : Bool :=
  match g with
  | .eq4 f r => decide (f.val p % 4 = r)
  | .ne4 f r => decide (f.val p % 4 ≠ r)
  | .eq2 f r => decide (f.val p % 2 = r)

theorem congruence_sound {r : Region} {p : Point} {g : Cong}
    (h : g.check r.residue = true) (hp : r.Holds p) : g.Holds p := by
  obtain ⟨hs,hb⟩ := residue_mod hp
  cases g with
  | eq4 f k =>
    simp only [Cong.check,decide_eq_true_eq] at h
    simpa [Cong.Holds,lin_mod4 f p r.residue hs hb] using h
  | ne4 f k =>
    simp only [Cong.check,decide_eq_true_eq] at h
    simpa [Cong.Holds,lin_mod4 f p r.residue hs hb] using h
  | eq2 f k =>
    have hm := lin_mod4 f p r.residue hs hb
    have hm2 : f.val p % 2 = f.val r.residue % 2 := by
      rw [←Int.emod_emod_of_dvd (f.val p) (show (2:Int) ∣ 4 by decide),
          ←Int.emod_emod_of_dvd (f.val r.residue) (show (2:Int) ∣ 4 by decide),hm]
    simp only [Cong.check,decide_eq_true_eq] at h
    simpa [Cong.Holds,hm2] using h

/-- Source letters use rank S=a+b and b, not a normalized floating ratio. -/
inductive Letter where
  | D | A | B | C | E | F | U | V | W | X
  deriving Repr, DecidableEq

def Letter.map : Letter → Tr
  | .D => ⟨3,-1,2,-3⟩
  | .A => ⟨12,1,0,6⟩
  | .B => ⟨19,1,0,-3⟩
  | .C => ⟨16,1,0,10⟩
  | .E => ⟨7,0,0,2⟩
  | .F => ⟨8,1,0,2⟩
  | .U => ⟨7,0,2,-4⟩
  | .V => ⟨11,0,2,-8⟩
  | .W => ⟨13,1,0,7⟩
  | .X => ⟨20,1,0,-2⟩

def Letter.need : Letter → List Lin
  | .D => [⟨-1,2,-4⟩]
  | .A | .B => [⟨1,-1,-6⟩,⟨0,1,-1⟩,⟨0,-1,1⟩]
  | .C | .E => [⟨1,-1,-6⟩,⟨0,1,-3⟩,⟨0,-1,3⟩]
  | .F => [⟨0,1,-5⟩,⟨-1,2,-1⟩,⟨1,-2,1⟩]
  | .U | .V => [⟨0,1,-5⟩,⟨1,-2,-1⟩]
  | .W | .X => [⟨1,-2,2⟩]

def Letter.mods : Letter → List Cong
  | .D => []
  | .A | .C => [.eq4 ⟨1,-1,0⟩ 2]
  | .B | .E => [.ne4 ⟨1,-1,0⟩ 2]
  | .F => [.eq2 ⟨0,1,0⟩ 1]
  | .U => [.eq2 ⟨0,1,0⟩ 1,.eq4 ⟨1,-2,5⟩ 2]
  | .V => [.eq2 ⟨0,1,0⟩ 1,.ne4 ⟨1,-2,5⟩ 2]
  | .W => [.eq2 ⟨0,1,0⟩ 0,.eq4 ⟨1,-2,0⟩ 2]
  | .X => [.eq2 ⟨0,1,0⟩ 0,.ne4 ⟨1,-2,0⟩ 2]

/-- Actual source residual cost, included only to instantiate Reach. -/
def Letter.cost (l : Letter) (a b : Int) : Int :=
  match l with
  | .D => -30*a+18
  | .A => 2*a*a+39*a+354
  | .B => 2*a*a+39*a+250
  | .C => 2*a*a+63*a+774
  | .E => a+136
  | .F => 8*a*a+30*a+174
  | .U => 4*b*(a+b)-11*a+29*b+13
  | .V => 4*b*(a+b)-19*a+37*b-29
  | .W => 2*a*a+6*b*b+39*a-9*b+378
  | .X => 2*a*a+6*b*b+39*a-9*b+274

theorem letter_sound (l : Letter) (p : Point)
    (hg : ∀ f ∈ l.need, 0 ≤ f.val p)
    (hm : ∀ g ∈ l.mods, g.Holds p) : Rch p (l.map.app p) := by
  apply rch_one (r:=l.cost p.a p.b)
  rcases p with ⟨s,b⟩
  cases l <;>
    simp [Letter.need,Lin.val,Letter.mods,Cong.Holds] at hg hm
  all_goals simp only [Letter.map,Tr.app,Point.a,Letter.cost]
  all_goals unfold aStep
  all_goals repeat' first | split | (exfalso; omega)
  all_goals simp only [Option.some.injEq, Prod.mk.injEq]
  all_goals (repeat' apply And.intro) <;> first | trivial | omega

structure Summary where
  dom : Region
  map : Tr
  deriving Repr, DecidableEq

def Summary.Sound (s : Summary) : Prop := ∀ p, s.dom.Holds p → Rch p (s.map.app p)

/-- A primitive can be checked on any proposed polyhedral subregion. -/
def primitive (r : Region) (l : Letter) : Option Summary :=
  if l.need.all (entails r) && l.mods.all (fun g => g.check r.residue)
  then some ⟨r,l.map⟩ else none

theorem primitive_sound {r : Region} {l : Letter} {s : Summary}
    (h : primitive r l = some s) : s.Sound := by
  unfold primitive at h
  split at h
  next hg =>
    cases h
    obtain ⟨hl,hm⟩ := Bool.and_eq_true_iff.mp hg
    intro p hp
    exact letter_sound l p
      (fun f hf => entails_sound (List.all_eq_true.mp hl f hf) hp)
      (fun g hg => congruence_sound (List.all_eq_true.mp hm g hg) hp)
  next => contradiction

/-- Reuse two pre-certified blocks. No word is expanded in this check. -/
def join (r : Region) (f g : Summary) : Option Summary :=
  if imageCheck r Tr.id f.dom && imageCheck r f.map g.dom
  then some ⟨r,f.map.comp g.map⟩ else none

theorem join_sound {r : Region} {f g t : Summary}
    (hf : f.Sound) (hg : g.Sound) (h : join r f g = some t) : t.Sound := by
  unfold join at h
  split at h
  next hc =>
    cases h
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hc
    intro p hp
    have hp1 := image_sound h1 hp
    rw [app_id] at hp1
    have hp2 := image_sound h2 hp
    simpa [comp_app] using rch_trans (hf p hp1) (hg (f.map.app p) hp2)
  next => contradiction

#print axioms letter_sound
#print axioms primitive_sound
#print axioms join_sound
end H272Region
