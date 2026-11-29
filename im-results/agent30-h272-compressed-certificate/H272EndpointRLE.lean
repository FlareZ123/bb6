import H272PointRLE

namespace H272EndpointRLE
open H272Affine H272RankBound H272DRun H272PointRLE

/-- Numeric branch tests, exactly the hypotheses of Letter.guards. -/
def guard (l : Letter) (s : State) : Bool :=
  let (a,b) := s
  match l with
  | .D => decide (a+4 ≤ b)
  | .A => decide (6 ≤ a ∧ b=1 ∧ a%4=2)
  | .B => decide (6 ≤ a ∧ b=1 ∧ a%4≠2)
  | .C => decide (6 ≤ a ∧ b=3 ∧ a%4=2)
  | .E => decide (6 ≤ a ∧ b=3 ∧ a%4≠2)
  | .F => decide (5 ≤ b ∧ b=a+1 ∧ b%2=1)
  | .U => decide (5 ≤ b ∧ b+1≤a ∧ b%2=1 ∧ (a-b+5)%4=2)
  | .V => decide (5 ≤ b ∧ b+1≤a ∧ b%2=1 ∧ (a-b+5)%4≠2)
  | .W => decide (b≤a+2 ∧ b%2=0 ∧ (a-b)%4=2)
  | .X => decide (b≤a+2 ∧ b%2=0 ∧ (a-b)%4≠2)

def applyLetter (l : Letter) (s : State) : State :=
  let (a,b) := s
  match l with
  | .D => (2*a+6,b-a-3)
  | .A => (6,a+7)
  | .B => (22,a-2)
  | .C => (6,a+13)
  | .E => (a+8,2)
  | .F => (6,a+b+2)
  | .U => (a-b+11,2*b-4)
  | .V => (a-b+19,2*b-8)
  | .W => (6,a+b+7)
  | .X => (22,a+b-2)

theorem applyLetter_at (l : Letter) (p : Line) (i : Int) :
    applyLetter l (p.at i) = (l.apply p).at i := by
  rcases p with ⟨a,b⟩
  cases l <;> simp [applyLetter,Line.at,Letter.apply] <;> omega

theorem guard_at (l : Letter) (p : Line) (i : Int) (h : guard l (p.at i) = true) :
    ∀ g ∈ l.guards p.1 p.2, g.holds i := by
  rcases p with ⟨a,b⟩
  cases l <;> simp [guard,Line.at] at h <;> 
    simp [Letter.guards,Guard.holds] <;> exact of_decide_eq_true h

theorem guard_interp {g : Guard} {n : Nat} {i : Int} (hi : 0 ≤ i) (hin : i ≤ n)
    (h0 : g.holds 0) (hn : g.holds n) : g.holds i := by
  cases g with
  | le f g =>
    apply leCheck_sound (n := n) (by simpa [leCheck,Guard.holds] using And.intro h0 hn) hi hin
  | eq f g =>
    have h1 : f.at i ≤ g.at i := leCheck_sound (n:=n)
      (by simp [leCheck, show f.at 0 = g.at 0 from h0,show f.at n = g.at n from hn]) hi hin
    have h2 : g.at i ≤ f.at i := leCheck_sound (n:=n)
      (by simp [leCheck, show f.at 0 = g.at 0 from h0,show f.at n = g.at n from hn]) hi hin
    exact Int.le_antisymm h1 h2
  | mod4 f r => simpa [Guard.holds,at_mod4] using h0
  | notMod4 f r => simpa [Guard.holds,at_mod4] using h0
  | mod2 f r => simpa [Guard.holds,at_mod2] using h0

theorem letter_ends {l : Letter} {p : Line} {n : Nat} {i : Int}
    (hi : 0 ≤ i) (hin : i ≤ n)
    (h0 : guard l (p.at 0) = true) (hn : guard l (p.at n) = true) :
    Rch (p.at i) ((l.apply p).at i) := by
  apply letter_sound
  intro g hg
  exact guard_interp hi hin (guard_at l p 0 h0 g hg) (guard_at l p n hn g hg)

/-- An affine family is determined throughout the closed interval by its two endpoints. -/
theorem line_eq_ends {p q : Line} {n : Nat} {i : Int} (hi : 0 ≤ i) (hin : i ≤ n)
    (h0 : p.at 0 = q.at 0) (hn : p.at n = q.at n) : p.at i = q.at i := by
  have h1 : (Guard.eq p.1 q.1).holds i := guard_interp hi hin (congrArg Prod.fst h0) (congrArg Prod.fst hn)
  have h2 : (Guard.eq p.2 q.2).holds i := guard_interp hi hin (congrArg Prod.snd h0) (congrArg Prod.snd hn)
  exact Prod.ext h1 h2

/-- Check a D run at the two actual endpoint states. -/
def dGuard (s : State) (k : Nat) : Bool :=
  if k = 0 then true else
    let q := dState s (k-1)
    decide (6 ≤ s.1 ∧ q.1+4 ≤ q.2)

theorem d_guard_ends {p : Line} {n k : Nat} {i : Int} (hi : 0 ≤ i) (hin : i ≤ n)
    (h0 : dGuard (p.at 0) k = true) (hn : dGuard (p.at n) k = true) :
    Rch (p.at i) ((dLine p k).at i) := by
  cases k with
  | zero => simpa [dLine_at] using rch_refl (p.at i)
  | succ k =>
    simp [dGuard] at h0 hn
    have ha : (Guard.le (.const 6) p.1).holds i :=
      guard_interp hi hin (by simpa [Guard.holds,Line.at] using h0.1) (by simpa [Guard.holds,Line.at] using hn.1)
    let q := dLine p k
    have hd : (Guard.le (q.1.shift 4) q.2).holds i := by
      apply guard_interp hi hin
      · have hq : (q.at 0).1+4 ≤ (q.at 0).2 := by simpa [q,dLine_at] using h0.2
        simpa [Guard.holds,Line.at] using hq
      · have hq : (q.at n).1+4 ≤ (q.at n).2 := by simpa [q,dLine_at] using hn.2
        simpa [Guard.holds,Line.at] using hq
    have ha' : 6 ≤ (p.at i).1 := by simpa [Guard.holds,Line.at] using ha
    have hd' : (dState (p.at i) k).1+4 ≤ (dState (p.at i) k).2 := by
      have hq : (q.at i).1+4 ≤ (q.at i).2 := by simpa [Guard.holds,Line.at] using hd
      simpa [q,dLine_at] using hq
    rw [dLine_at]
    exact d_path_succ _ ha' k hd'

abbrev Ends := State × State

def oneEnds (l : Letter) (s : Ends) : Option Ends :=
  if guard l s.1 && guard l s.2 then some (applyLetter l s.1,applyLetter l s.2) else none

def runEnds (l : Letter) (s : Ends) : Nat → Option Ends
  | 0 => some s
  | k+1 => (oneEnds l s).bind (fun t => runEnds l t k)

def dEnds (s : Ends) (k : Nat) : Option Ends :=
  if dGuard s.1 k && dGuard s.2 k then some (dState s.1 k,dState s.2 k) else none

def endpoints (p : Line) (n : Nat) : Ends := (p.at 0,p.at n)

def Realizes (p q : Line) (n : Nat) : Prop := ∀ i : Int, 0 ≤ i → i ≤ n → Rch (p.at i) (q.at i)

theorem runEnds_sound {l : Letter} {p : Line} {n k : Nat} {t : Ends}
    (h : runEnds l (endpoints p n) k = some t) :
    ∃ q, endpoints q n = t ∧ Realizes p q n := by
  induction k generalizing p with
  | zero => cases h; exact ⟨p,rfl,fun _ _ _ => rch_refl _⟩
  | succ k ih =>
    simp only [runEnds,oneEnds] at h
    split at h
    next hc =>
      have ⟨h0,hn⟩ := Bool.and_eq_true_iff.mp hc
      have he : (applyLetter l (endpoints p n).1,applyLetter l (endpoints p n).2) = endpoints (l.apply p) n := by
        simp [endpoints,applyLetter_at]
      rw [he] at h
      obtain ⟨q,hq,hr⟩ := ih h
      exact ⟨q,hq,fun i hi hin => rch_trans (letter_ends hi hin h0 hn) (hr i hi hin)⟩
    next => contradiction

theorem dEnds_sound {p : Line} {n k : Nat} {t : Ends}
    (h : dEnds (endpoints p n) k = some t) :
    ∃ q, endpoints q n = t ∧ Realizes p q n := by
  unfold dEnds at h
  split at h
  next hc =>
    cases h
    have ⟨h0,hn⟩ := Bool.and_eq_true_iff.mp hc
    refine ⟨dLine p k,?_,fun i hi hin => d_guard_ends hi hin h0 hn⟩
    simp [endpoints,dLine_at]
  next => contradiction

def checkEnds (s : Ends) : List (Letter × Nat) → Option Ends
  | [] => some s
  | (l,k)::ls =>
    let next := match l with | .D => dEnds s k | _ => runEnds l s k
    next.bind fun t => checkEnds t ls

theorem checkEnds_sound {p : Line} {n : Nat} {w : List (Letter × Nat)} {t : Ends}
    (h : checkEnds (endpoints p n) w = some t) :
    ∃ q, endpoints q n = t ∧ Realizes p q n := by
  induction w generalizing p with
  | nil => cases h; exact ⟨p,rfl,fun _ _ _ => rch_refl _⟩
  | cons c cs ih =>
    rcases c with ⟨l,k⟩
    simp only [checkEnds] at h
    cases hx : (match l with | .D => dEnds (endpoints p n) k | _ => runEnds l (endpoints p n) k) with
    | none => simp [hx] at h
    | some u =>
      rw [hx] at h
      have hr : ∃ q, endpoints q n = u ∧ Realizes p q n := by
        cases l <;> first | exact dEnds_sound hx | exact runEnds_sound hx
      obtain ⟨q,hq,hr⟩ := hr
      rw [←hq] at h
      obtain ⟨r,hh,hs⟩ := ih h
      exact ⟨r,hh,fun i hi hin => rch_trans (hr i hi hin) (hs i hi hin)⟩

#print axioms checkEnds_sound
end H272EndpointRLE
