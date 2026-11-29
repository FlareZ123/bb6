import H272RankBound

/- A rank-coordinate exact polyhedral block calculus for H272.
   The checker uses only integer inequalities and congruences. -/
namespace H272Region
open H272RankBound

structure Point where
  s : Int
  b : Int
  deriving Repr, DecidableEq

def Point.a (p : Point) : Int := p.s-p.b

def Rch (p q : Point) : Prop := ∃ n r, Reach p.a p.b q.a q.b n r

theorem rch_refl (p : Point) : Rch p p := ⟨0,0,.refl _ _⟩

theorem reach_trans {a b c d e f n r m t : Int} (h : Reach a b c d n r)
    (k : Reach c d e f m t) : Reach a b e f (n+m) (r+t) := by
  induction h with
  | refl => simpa using k
  | step hs ht ih =>
    rw [Int.add_assoc,Int.add_assoc]
    exact Reach.step hs (ih k)

theorem rch_trans {p q r : Point} (h : Rch p q) (k : Rch q r) : Rch p r := by
  obtain ⟨n,t,h⟩ := h
  obtain ⟨m,u,k⟩ := k
  exact ⟨n+m,t+u,reach_trans h k⟩

theorem rch_one {p q : Point} {r : Int} (h : aStep p.a p.b = some (q.a,q.b,r)) :
    Rch p q := ⟨1+0,r+0,.step h (.refl _ _)⟩

/-- All macro words preserve the coefficient 1 on rank. -/
structure Tr where
  ds : Int
  x : Int
  y : Int
  c : Int
  deriving Repr, DecidableEq

def Tr.app (t : Tr) (p : Point) : Point := ⟨p.s+t.ds,t.x*p.s+t.y*p.b+t.c⟩
def Tr.id : Tr := ⟨0,0,1,0⟩
def Tr.shift (ds db : Int) : Tr := ⟨ds,0,1,db⟩

def Tr.comp (f g : Tr) : Tr :=
  ⟨f.ds+g.ds,g.x+g.y*f.x,g.y*f.y,g.x*f.ds+g.y*f.c+g.c⟩

@[simp] theorem app_id (p : Point) : Tr.id.app p = p := by
  rcases p with ⟨s,b⟩
  simp [Tr.id,Tr.app]

theorem comp_app (f g : Tr) (p : Point) : (f.comp g).app p = g.app (f.app p) := by
  rcases f with ⟨d,x,y,c⟩
  rcases g with ⟨e,u,v,k⟩
  rcases p with ⟨s,b⟩
  simp [Tr.comp,Tr.app,Int.add_mul,Int.mul_add,Int.mul_assoc]
  constructor <;> omega

/-- Linear integer inequalities are represented as x*S+y*b+c >= 0. -/
structure Lin where
  x : Int
  y : Int
  c : Int
  deriving Repr, DecidableEq

def Lin.val (f : Lin) (p : Point) : Int := f.x*p.s+f.y*p.b+f.c
def Lin.rankVal (f : Lin) (s : Int) : Int := f.x*s+f.c
def Lin.pull (f : Lin) (t : Tr) : Lin :=
  ⟨f.x+f.y*t.x,f.y*t.y,f.x*t.ds+f.y*t.c+f.c⟩
def Lin.neg (f : Lin) : Lin := ⟨-f.x,-f.y,-f.c⟩

@[simp] theorem neg_val (f : Lin) (p : Point) : f.neg.val p = -f.val p := by
  simp [Lin.neg,Lin.val,Int.neg_mul]; omega

theorem pull_val (f : Lin) (t : Tr) (p : Point) : (f.pull t).val p = f.val (t.app p) := by
  rcases f with ⟨x,y,c⟩
  rcases t with ⟨d,u,v,k⟩
  rcases p with ⟨s,b⟩
  simp [Lin.pull,Lin.val,Tr.app,Int.add_mul,Int.mul_add,Int.mul_assoc]
  omega

theorem lin_mod4 (f : Lin) (p q : Point) (hs : p.s%4=q.s%4) (hb : p.b%4=q.b%4) :
    f.val p % 4 = f.val q % 4 := by
  have h1 : (f.x*p.s)%4=(f.x*q.s)%4 := by
    rw [Int.mul_emod f.x p.s,Int.mul_emod f.x q.s,hs]
  have h2 : (f.y*p.b)%4=(f.y*q.b)%4 := by
    rw [Int.mul_emod f.y p.b,Int.mul_emod f.y q.b,hb]
  have h3 : (f.x*p.s+f.y*p.b)%4=(f.x*q.s+f.y*q.b)%4 := by
    rw [Int.add_emod (f.x*p.s) (f.y*p.b),Int.add_emod (f.x*q.s) (f.y*q.b),h1,h2]
  unfold Lin.val
  rw [Int.add_emod (f.x*p.s+f.y*p.b) f.c,Int.add_emod (f.x*q.s+f.y*q.b) f.c,h3]

theorem tr_mod4 (t : Tr) (p q : Point) (hs : p.s%4=q.s%4) (hb : p.b%4=q.b%4) :
    (t.app p).s%4=(t.app q).s%4 ∧ (t.app p).b%4=(t.app q).b%4 := by
  constructor
  · simp only [Tr.app]
    rw [Int.add_emod p.s t.ds,Int.add_emod q.s t.ds,hs]
  · exact lin_mod4 ⟨t.x,t.y,t.c⟩ p q hs hb

structure Region where
  lo : Int
  hi : Int
  rs : Int
  rb : Int
  lines : List Lin
  deriving Repr, DecidableEq

def Region.residue (r : Region) : Point := ⟨r.rs,r.rb⟩
def Region.Holds (r : Region) (p : Point) : Prop :=
  r.lo ≤ p.s ∧ p.s ≤ r.hi ∧ p.s%4=r.rs ∧ p.b%4=r.rb ∧
    ∀ f ∈ r.lines, 0 ≤ f.val p

def Region.mem (r : Region) (p : Point) : Bool :=
  decide (r.lo ≤ p.s ∧ p.s ≤ r.hi ∧ p.s%4=r.rs ∧ p.b%4=r.rb) &&
  r.lines.all (fun f => decide (0 ≤ f.val p))

theorem mem_sound {r : Region} {p : Point} (h : r.mem p = true) : r.Holds p := by
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hl,hh,hs,hb⟩ := of_decide_eq_true h0
  exact ⟨hl,hh,hs,hb,fun f hf => of_decide_eq_true (List.all_eq_true.mp h1 f hf)⟩

theorem residue_mod {r : Region} {p : Point} (h : r.Holds p) :
    p.s%4=r.residue.s%4 ∧ p.b%4=r.residue.b%4 := by
  obtain ⟨_,_,hs,hb,_⟩ := h
  simp [Region.residue,←hs,←hb,Int.emod_emod]

/-- Checking a rank-only affine expression at the interval endpoints suffices. -/
def bandCheck (r : Region) (f : Lin) : Bool :=
  decide (0 ≤ f.rankVal r.lo ∧ 0 ≤ f.rankVal r.hi)

theorem band_sound {r : Region} {f : Lin} {s : Int}
    (h : bandCheck r f = true) (hl : r.lo ≤ s) (hh : s ≤ r.hi) :
    0 ≤ f.rankVal s := by
  obtain ⟨h0,h1⟩ := of_decide_eq_true h
  unfold Lin.rankVal at *
  by_cases hx : 0 ≤ f.x
  · have hmul := Int.mul_le_mul_of_nonneg_left hl hx
    omega
  · have hmul := Int.mul_le_mul_of_nonpos_left (show f.x ≤ 0 by omega) hh
    omega

/-- Compare two lower bounds, or two upper bounds, by eliminating b.
    The coefficients are positive even when both b coefficients are negative. -/
def elimPos (f g : Lin) : Lin :=
  ⟨f.y*g.x-g.y*f.x,0,f.y*g.c-g.y*f.c⟩
def elimNeg (f g : Lin) : Lin :=
  ⟨g.y*f.x-f.y*g.x,0,g.y*f.c-f.y*g.c⟩

def dominates (r : Region) (f g : Lin) : Bool :=
  if 0 < f.y ∧ 0 < g.y then bandCheck r (elimPos f g)
  else if f.y < 0 ∧ g.y < 0 then bandCheck r (elimNeg f g)
  else false

theorem elimPos_eq (f g : Lin) (p : Point) :
    (elimPos f g).rankVal p.s = f.y*g.val p-g.y*f.val p := by
  rcases f with ⟨a,b,c⟩
  rcases g with ⟨u,v,k⟩
  rcases p with ⟨s,z⟩
  simp [elimPos,Lin.rankVal,Lin.val,Int.sub_mul,Int.mul_add,Int.mul_assoc]
  have he : b*(v*z)=v*(b*z) := by
    rw [←Int.mul_assoc,Int.mul_comm b v,Int.mul_assoc]
  rw [he]
  omega

theorem elimNeg_eq (f g : Lin) (p : Point) :
    (elimNeg f g).rankVal p.s = (-f.y)*g.val p-(-g.y)*f.val p := by
  rcases f with ⟨a,b,c⟩
  rcases g with ⟨u,v,k⟩
  rcases p with ⟨s,z⟩
  simp [elimNeg,Lin.rankVal,Lin.val,Int.sub_mul,Int.mul_add,Int.mul_assoc,Int.neg_mul]
  have he : b*(v*z)=v*(b*z) := by
    rw [←Int.mul_assoc,Int.mul_comm b v,Int.mul_assoc]
  rw [he]
  omega

theorem dominates_sound {r : Region} {f g : Lin} {p : Point}
    (h : dominates r f g = true) (hl : r.lo ≤ p.s) (hh : p.s ≤ r.hi)
    (hf : 0 ≤ f.val p) : 0 ≤ g.val p := by
  unfold dominates at h
  split at h
  next hp =>
    have he := band_sound h hl hh
    rw [elimPos_eq] at he
    have hm := Int.mul_nonneg (show 0 ≤ g.y by omega) hf
    have hprod : 0 ≤ f.y*g.val p := by omega
    rw [Int.mul_comm] at hprod
    exact Int.nonneg_of_mul_nonneg_left hprod hp.1
  next _ =>
    split at h
    next hn =>
      have he := band_sound h hl hh
      rw [elimNeg_eq] at he
      have hm := Int.mul_nonneg (show 0 ≤ -g.y by omega) hf
      have hprod : 0 ≤ (-f.y)*g.val p := by omega
      rw [Int.mul_comm] at hprod
      exact Int.nonneg_of_mul_nonneg_left hprod (by omega)
    next => contradiction

/-- One same-sign guard is enough when it dominates throughout the rank band.
    This is conservative: failure is not evidence that entailment is false. -/
def entails (r : Region) (g : Lin) : Bool :=
  if g.y=0 then bandCheck r g else r.lines.any (fun f => dominates r f g)

theorem entails_sound {r : Region} {g : Lin} {p : Point}
    (h : entails r g = true) (hp : r.Holds p) : 0 ≤ g.val p := by
  obtain ⟨hl,hh,_,_,hguards⟩ := hp
  unfold entails at h
  split at h
  next hy =>
    have he := band_sound h hl hh
    simpa [Lin.val,Lin.rankVal,hy] using he
  next _ =>
    obtain ⟨f,hf,hd⟩ := List.any_eq_true.mp h
    exact dominates_sound hd hl hh (hguards f hf)

/-- A region maps into another region. All target inequalities are pulled
    back before the exact integer domination test. -/
def imageCheck (r : Region) (t : Tr) (q : Region) : Bool :=
  let z := t.app r.residue
  decide (q.lo ≤ r.lo+t.ds ∧ r.hi+t.ds ≤ q.hi ∧ z.s%4=q.rs ∧ z.b%4=q.rb) &&
    q.lines.all (fun f => entails r (f.pull t))

theorem image_sound {r q : Region} {t : Tr} {p : Point}
    (h : imageCheck r t q = true) (hp : r.Holds p) : q.Holds (t.app p) := by
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hlo,hhi,hrs,hrb⟩ := of_decide_eq_true h0
  obtain ⟨hs,hb⟩ := residue_mod hp
  obtain ⟨hms,hmb⟩ := tr_mod4 t p r.residue hs hb
  refine ⟨?_,?_,hms.trans hrs,hmb.trans hrb,?_⟩
  · have h := hp.1
    simp [Tr.app]; omega
  · have h := hp.2.1
    simp [Tr.app]; omega
  · intro f hf
    have he := entails_sound (List.all_eq_true.mp h1 f hf) hp
    rwa [pull_val] at he

#print axioms dominates_sound
#print axioms image_sound
end H272Region
