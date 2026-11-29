import H272Affine

namespace H272Fast
open H272Affine H272RankBound

/-- Closed form of k consecutive D steps, applied to an affine family. -/
def dLine (p : Line) (k : Nat) : Line :=
  let x := p.1.shift 6
  let y := x.scale ((2:Int)^k)
  (y.shift (-6), ((p.2.add x).sub y).shift (3*(k:Int)))

@[simp] theorem dLine_zero (p : Line) : dLine p 0 = p := by
  rcases p with ⟨⟨a,x⟩,⟨b,y⟩⟩
  simp [dLine,Aff.shift,Aff.scale,Aff.add,Aff.sub]
  omega

theorem dLine_succ (p : Line) (k : Nat) :
    dLine p (k+1) = Letter.D.apply (dLine p k) := by
  rcases p with ⟨⟨a,x⟩,⟨b,y⟩⟩
  simp [dLine,Letter.apply,Aff.shift,Aff.scale,Aff.add,Aff.sub,Int.pow_succ,
    Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have hp : (2:Int)*2^k = 2^k+2^k := by omega
  rw [hp]
  simp only [Int.mul_add]
  constructor <;> omega

def validA (p : Line) (i : Int) : Prop := 6 ≤ (p.at i).1

def validD (p : Line) (i : Int) : Prop := (p.at i).1+4 ≤ (p.at i).2

theorem dLine_a (p : Line) (i : Int) (h : validA p i) (k : Nat) : validA (dLine p k) i := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [dLine_succ]
    simp [validA,Line.at,Letter.apply] at *
    omega

theorem dLine_back (p : Line) (i : Int) (k : Nat) (h : validA p i)
    (hd : validD (dLine p (k+1)) i) : validD (dLine p k) i := by
  have ha := dLine_a p i h k
  rw [dLine_succ] at hd
  generalize he : dLine p k = q at ha hd ⊢
  rcases q with ⟨a,b⟩
  simp [validD,validA,Line.at,Letter.apply] at *
  omega

theorem dLine_sound (p : Line) (i : Int) (h : validA p i) (k : Nat)
    (hd : k ≠ 0 → validD (dLine p (k-1)) i) : Rch (p.at i) ((dLine p k).at i) := by
  induction k with
  | zero => simpa using rch_refl (p.at i)
  | succ k ih =>
    have hlast : validD (dLine p k) i := by simpa using hd (by omega)
    have hp : Rch (p.at i) ((dLine p k).at i) := by
      apply ih
      intro hk
      have e : k-1+1=k := by omega
      apply dLine_back p i (k-1) h
      rw [e]
      exact hlast
    rw [dLine_succ]
    apply rch_trans hp
    apply letter_sound
    intro g hg
    simp [Letter.guards] at hg
    subst g
    simpa [Guard.holds,validD,Line.at] using hlast

/-- Checking the final D guard and initial a>=6 on the interval implies
    all intervening guards. This replaces O(k) branch checks by O(1). -/
def dCheck (n : Nat) (p : Line) (k : Nat) : Bool :=
  if k = 0 then true else
    let last := dLine p (k-1)
    leCheck (Aff.const 6) p.1 n && leCheck (last.1.shift 4) last.2 n

theorem dCheck_sound {n k : Nat} {p : Line} (h : dCheck n p k = true)
    {i : Int} (hi : 0 ≤ i) (hin : i ≤ n) : Rch (p.at i) ((dLine p k).at i) := by
  unfold dCheck at h
  split at h
  next hk => subst k; simpa using rch_refl (p.at i)
  next hk =>
    have ⟨ha,hd⟩ := Bool.and_eq_true_iff.mp h
    apply dLine_sound p i
    · simpa [validA,Line.at] using leCheck_sound ha hi hin
    · intro _
      simpa [validD,Line.at] using leCheck_sound hd hi hin

inductive Op where
  | one (l : Letter)
  | ds (k : Nat)
  deriving Repr

def opCheck (n : Nat) (p : Line) : Op → Option Line
  | .one l => if (l.guards p.1 p.2).all (Guard.check n) then some (l.apply p) else none
  | .ds k => if dCheck n p k then some (dLine p k) else none

theorem op_sound {n : Nat} {p q : Line} {op : Op}
    (h : opCheck n p op = some q) {i : Int} (hi : 0 ≤ i) (hin : i ≤ n) : Rch (p.at i) (q.at i) := by
  cases op with
  | one l =>
    simp only [opCheck] at h
    split at h
    next hc =>
      cases h
      apply letter_sound
      intro g hg
      exact guard_sound (List.all_eq_true.mp hc g hg) hi hin
    next => contradiction
  | ds k =>
    simp only [opCheck] at h
    split at h
    next hc => cases h; exact dCheck_sound hc hi hin
    next => contradiction

def fastWord (n : Nat) (p : Line) : List Op → Option Line
  | [] => some p
  | op::ops => (opCheck n p op).bind (fun q => fastWord n q ops)

theorem fastWord_sound {n : Nat} {p q : Line} {ops : List Op}
    (h : fastWord n p ops = some q) {i : Int} (hi : 0 ≤ i) (hin : i ≤ n) : Rch (p.at i) (q.at i) := by
  induction ops generalizing p with
  | nil => cases h; exact rch_refl _
  | cons op ops ih =>
    simp only [fastWord] at h
    cases hc : opCheck n p op with
    | none => simp [hc] at h
    | some r => rw [hc] at h; exact rch_trans (op_sound hc hi hin) (ih h)

#print axioms dLine_sound
#print axioms dCheck_sound
#print axioms fastWord_sound
end H272Fast
