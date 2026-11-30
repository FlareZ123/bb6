import H272RegionLoop

namespace H272Region
open H272RankBound

/-- Rank-parametrized affine line, sampled on one residue class modulo 4. -/
structure Line where
  base : Point
  slope : Int
  deriving Repr, DecidableEq

def Line.at (l : Line) (j : Nat) : Point := advance l.base 4 (4*l.slope) j

def Line.map (l : Line) (t : Tr) : Line :=
  ⟨t.app l.base,t.x+t.y*l.slope⟩

@[simp] theorem line_at_zero (l : Line) : l.at 0 = l.base := by simp [Line.at]

theorem line_map_at (l : Line) (t : Tr) (j : Nat) :
    (l.map t).at j = t.app (l.at j) := by
  rcases l with ⟨⟨s,b⟩,m⟩
  rcases t with ⟨d,x,y,c⟩
  simp [Line.at,Line.map,advance,Tr.app,Int.mul_add,Int.add_mul,Int.mul_assoc]
  have h1 : x*(4*(j:Int))=4*(x*(j:Int)) := by ac_rfl
  have h2 : y*(4*(m*(j:Int)))=4*(y*(m*(j:Int))) := by ac_rfl
  rw [h1,h2]
  constructor <;> omega

theorem line_mod (l : Line) (j : Nat) :
    (l.at j).s%4=l.base.s%4 ∧ (l.at j).b%4=l.base.b%4 :=
  advance_mod _ _ _ _ (by decide) (by omega)

theorem cong_transfer {g : Cong} {p q : Point} (hs : p.s%4=q.s%4)
    (hb : p.b%4=q.b%4) (h : g.Holds q) : g.Holds p := by
  cases g with
  | eq4 f k => simpa [Cong.Holds,lin_mod4 f p q hs hb] using h
  | ne4 f k => simpa [Cong.Holds,lin_mod4 f p q hs hb] using h
  | eq2 f k =>
    have hm := lin_mod4 f p q hs hb
    have hm2 : f.val p % 2 = f.val q % 2 := by
      rw [←Int.emod_emod_of_dvd (f.val p) (show (2:Int) ∣ 4 by decide),
          ←Int.emod_emod_of_dvd (f.val q) (show (2:Int) ∣ 4 by decide),hm]
    simpa [Cong.Holds,hm2] using h

theorem cong_check_sound {g : Cong} {p : Point} (h : g.check p = true) : g.Holds p := by
  cases g <;> simpa [Cong.check,Cong.Holds] using h

def lineGuard (l : Line) (n : Nat) (g : Lin) : Bool :=
  decide (0 ≤ g.val l.base ∧ 0 ≤ g.val (l.at n))

theorem line_guard_sound {l : Line} {n j : Nat} {g : Lin}
    (h : lineGuard l n g = true) (hj : j ≤ n) : 0 ≤ g.val (l.at j) := by
  obtain ⟨h0,hn⟩ := of_decide_eq_true h
  exact nonneg_between hj h0 hn

def lineLetter (l : Line) (n : Nat) (a : Letter) : Bool :=
  a.need.all (lineGuard l n) && a.mods.all (fun g => g.check l.base)

theorem line_letter_sound {l : Line} {n j : Nat} {a : Letter}
    (h : lineLetter l n a = true) (hj : j ≤ n) :
    Rch (l.at j) ((l.map a.map).at j) := by
  obtain ⟨hg,hm⟩ := Bool.and_eq_true_iff.mp h
  rw [line_map_at]
  apply letter_sound
  · intro f hf
    exact line_guard_sound (List.all_eq_true.mp hg f hf) hj
  · intro f hf
    obtain ⟨hs,hb⟩ := line_mod l j
    exact cong_transfer hs hb (cong_check_sound (List.all_eq_true.mp hm f hf))

/-- A full affine D-run formula in rank coordinates. -/
def dTr (k : Nat) : Tr :=
  let p := (2:Int)^k
  ⟨3*(k:Int),1-p,p,3*(k:Int)+6-6*p⟩

@[simp] theorem dTr_zero : dTr 0 = Tr.id := by decide

theorem dTr_succ (k : Nat) : dTr (k+1) = (dTr k).comp Letter.D.map := by
  simp [dTr,Tr.comp,Letter.map,Int.pow_succ,Int.natCast_add,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul]
  repeat' apply And.intro
  all_goals try omega

def dPoint (p : Point) (k : Nat) : Point := (dTr k).app p
@[simp] theorem dPoint_zero (p : Point) : dPoint p 0 = p := by simp [dPoint]

theorem dPoint_succ (p : Point) (k : Nat) :
    dPoint p (k+1) = Letter.D.map.app (dPoint p k) := by
  simp [dPoint,dTr_succ,comp_app]

theorem d_a_ge (p : Point) (ha : 6 ≤ p.a) (k : Nat) : 6 ≤ (dPoint p k).a := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    rw [dPoint_succ]
    simp [Letter.map,Tr.app,Point.a] at *
    omega

def validD (p : Point) : Prop := 0 ≤ (⟨-1,2,-4⟩:Lin).val p

theorem validD_back (p : Point) (ha : 6 ≤ p.a) (k : Nat)
    (hd : validD (dPoint p (k+1))) : validD (dPoint p k) := by
  have hh := d_a_ge p ha k
  rw [dPoint_succ] at hd
  simp [validD,Lin.val,Letter.map,Tr.app,Point.a] at *
  omega

theorem d_path (p : Point) (ha : 6 ≤ p.a) (k : Nat)
    (hd : k≠0 → validD (dPoint p (k-1))) : Rch p (dPoint p k) := by
  induction k with
  | zero => simpa using rch_refl p
  | succ k ih =>
    have hlast : validD (dPoint p k) := by simpa using hd (by omega)
    have hp := ih (fun hk => by
      apply validD_back p ha (k-1)
      rw [show k-1+1=k by omega]
      exact hlast)
    rw [dPoint_succ]
    apply rch_trans hp
    apply letter_sound
    · intro f hf
      simp [Letter.need] at hf
      subst f
      exact hlast
    · simp [Letter.mods]

def lineD (l : Line) (n k : Nat) : Bool :=
  if k=0 then true else
    lineGuard l n ⟨1,-1,-6⟩ &&
    lineGuard (l.map (dTr (k-1))) n ⟨-1,2,-4⟩

theorem line_d_sound {l : Line} {n j k : Nat}
    (h : lineD l n k = true) (hj : j ≤ n) :
    Rch (l.at j) ((l.map (dTr k)).at j) := by
  rw [line_map_at]
  unfold lineD at h
  split at h
  · rename_i hk
    subst k
    simp
    exact rch_refl _
  · obtain ⟨ha,hd⟩ := Bool.and_eq_true_iff_mp h
    have ha' := line_guard_sound ha hj
    have hd' := line_guard_sound hd hj
    rw [line_map_at] at hd'
    apply d_path
    · simp [Lin.val,Point.a] at ha' ⊢
      omega
    · intro _
      exact hd'

inductive ROp where
  | one (l : Letter)
  | ds (k : Nat)
  deriving Repr

def ROp.map : ROp → Tr
  | .one l => l.map
  | .ds k => dTr k

def ROp.check (op : ROp) (l : Line) (n : Nat) : Bool :=
  match op with
  | .one a => lineLetter l n a
  | .ds k => lineD l n k

theorem op_line_sound {op : ROp} {l : Line} {n j : Nat}
    (h : op.check l n = true) (hj : j ≤ n) :
    Rch (l.at j) ((l.map op.map).at j) := by
  cases op with
  | one a => exact line_letter_sound h hj
  | ds k => exact line_d_sound h hj

def lineWord (n : Nat) (l : Line) : List ROp → Option Line
  | [] => some l
  | op::ops => if op.check l n then lineWord n (l.map op.map) ops else none

theorem line_word_sound {n j : Nat} {l q : Line} {ops : List ROp}
    (h : lineWord n l ops = some q) (hj : j ≤ n) :
    Rch (l.at j) (q.at j) := by
  induction ops generalizing l with
  | nil => cases h; exact rch_refl _
  | cons op ops ih =>
    simp only [lineWord] at h
    split at h
    next hc => exact rch_trans (op_line_sound hc hj) (ih h)
    next => contradiction

#print axioms line_letter_sound
#print axioms d_path
#print axioms line_word_sound
end H272Region
