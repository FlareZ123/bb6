import H272Affine

namespace H272DRun
open H272Affine H272RankBound

/-- Closed form of k consecutive D letters, without any guard assumptions. -/
def dState (s : State) (k : Nat) : State :=
  let p : Int := 2^k
  ((s.1+6)*p-6, s.2-(s.1+6)*(p-1)+3*(k:Int))

def dLine (s : Line) (k : Nat) : Line :=
  let p : Int := 2^k
  (((s.1.shift 6).scale p).shift (-6),
   (s.2.sub ((s.1.shift 6).scale (p-1))).shift (3*(k:Int)))

theorem dLine_at (s : Line) (k : Nat) (i : Int) : (dLine s k).at i = dState (s.at i) k := by
  simp [dLine,dState,Line.at,Int.mul_comm]; omega

@[simp] theorem dState_zero (s : State) : dState s 0 = s := by
  rcases s with ⟨a,b⟩
  simp [dState]

theorem dState_succ (s : State) (k : Nat) :
    dState s (k+1) = (2*(dState s k).1+6, (dState s k).2-(dState s k).1-3) := by
  rcases s with ⟨a,b⟩
  simp only [dState,Int.pow_succ,Int.natCast_succ,Prod.mk.injEq]
  constructor <;> grind

theorem dState_ge (s : State) (ha : 6 ≤ s.1) (k : Nat) : 6 ≤ (dState s k).1 := by
  induction k with
  | zero => simpa using ha
  | succ k ih => rw [dState_succ]; omega

theorem d_one (s : State) (h : s.1+4 ≤ s.2) : Rch s (2*s.1+6,s.2-s.1-3) := by
  rcases s with ⟨a,b⟩
  apply rch_one (r := -30*a+18)
  simp [aStep, show b ≠ a+3 by omega, show a+3 < b by omega]

/-- The last guard of a D-run suffices because a increases and b decreases. -/
theorem d_path_succ (s : State) (ha : 6 ≤ s.1) (k : Nat)
    (h : (dState s k).1+4 ≤ (dState s k).2) : Rch s (dState s (k+1)) := by
  induction k with
  | zero =>
    rw [dState_succ,dState_zero]
    apply d_one
    simpa using h
  | succ k ih =>
    have hh : (dState s k).1+4 ≤ (dState s k).2 := by
      rw [dState_succ] at h
      have hge := dState_ge s ha k
      omega
    exact rch_trans (ih hh) (by rw [dState_succ s (k+1)]; exact d_one _ h)

def checkD (n : Nat) (p : Line) (k : Nat) : Option Line :=
  if k = 0 then some p else
    let q := dLine p (k-1)
    if leCheck (.const 6) p.1 n && leCheck (q.1.shift 4) q.2 n
    then some (dLine p k) else none

theorem checkD_sound {n : Nat} {p q : Line} {k : Nat} (h : checkD n p k = some q)
    {i : Int} (hi : 0 ≤ i) (hin : i ≤ n) : Rch (p.at i) (q.at i) := by
  cases k with
  | zero => simp [checkD] at h; subst q; exact rch_refl _
  | succ k =>
    simp only [checkD,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at h
    split at h
    next hc =>
      cases h
      have ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hc
      have h₃ := leCheck_sound h₁ hi hin
      have h₄ := leCheck_sound h₂ hi hin
      have h₅ : 6 ≤ (p.at i).1 := by simpa [Line.at] using h₃
      have h₆ : (dState (p.at i) k).1+4 ≤ (dState (p.at i) k).2 := by
        have hh : ((dLine p k).at i).1+4 ≤ ((dLine p k).at i).2 := by
          simpa [Line.at] using h₄
        simpa only [dLine_at] using hh
      rw [dLine_at]
      exact d_path_succ _ h₅ k h₆
    next => contradiction

/-- Run-length encoded word checker: long D-runs cost one affine guard check. -/
def checkRLE (n : Nat) (p : Line) : List (Letter × Nat) → Option Line
  | [] => some p
  | (l,k)::ls =>
    let next := match l with
      | .D => checkD n p k
      | l => wordCheck n p (List.replicate k l)
    next.bind fun q => checkRLE n q ls

theorem checkRLE_sound {n : Nat} {p q : Line} {w : List (Letter × Nat)}
    (h : checkRLE n p w = some q) {i : Int} (hi : 0 ≤ i) (hin : i ≤ n) : Rch (p.at i) (q.at i) := by
  induction w generalizing p with
  | nil => cases h; exact rch_refl _
  | cons c cs ih =>
    rcases c with ⟨l,k⟩
    simp only [checkRLE] at h
    cases hx : (match l with | .D => checkD n p k | l => wordCheck n p (List.replicate k l)) with
    | none => simp [hx] at h
    | some t =>
      rw [hx] at h
      have hr : Rch (p.at i) (t.at i) := by
        cases l <;> first | exact checkD_sound hx hi hin | exact word_sound hx hi hin
      exact rch_trans hr (ih h)

#print axioms d_path_succ
#print axioms checkRLE_sound
end H272DRun
