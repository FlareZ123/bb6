import H272RankBound

namespace H272Affine
open H272RankBound

structure Aff where
  c : Int
  m : Int
  deriving Repr, DecidableEq

def Aff.at (f : Aff) (i : Int) := f.c + f.m * (4*i)
def Aff.add (f g : Aff) : Aff := ⟨f.c+g.c,f.m+g.m⟩
def Aff.sub (f g : Aff) : Aff := ⟨f.c-g.c,f.m-g.m⟩
def Aff.scale (k : Int) (f : Aff) : Aff := ⟨k*f.c,k*f.m⟩
def Aff.const (k : Int) : Aff := ⟨k,0⟩
def Aff.shift (f : Aff) (k : Int) : Aff := ⟨f.c+k,f.m⟩

@[simp] theorem at_add (f g : Aff) (i : Int) : (f.add g).at i = f.at i + g.at i := by
  simp [Aff.at, Aff.add, Int.add_mul]; omega
@[simp] theorem at_sub (f g : Aff) (i : Int) : (f.sub g).at i = f.at i - g.at i := by
  simp [Aff.at, Aff.sub, Int.sub_mul]; omega
@[simp] theorem at_scale (k : Int) (f : Aff) (i : Int) : (f.scale k).at i = k * f.at i := by
  simp [Aff.at, Aff.scale, Int.mul_add, Int.mul_assoc]
@[simp] theorem at_const (k i : Int) : (Aff.const k).at i = k := by simp [Aff.at,Aff.const]
@[simp] theorem at_shift (f : Aff) (k i : Int) : (f.shift k).at i = f.at i+k := by
  simp [Aff.at, Aff.shift]; omega

def leCheck (f g : Aff) (n : Nat) : Bool := decide (f.at 0 ≤ g.at 0 ∧ f.at n ≤ g.at n)

theorem leCheck_sound {f g : Aff} {n : Nat} (h : leCheck f g n = true)
    {i : Int} (hi : 0 ≤ i) (hin : i ≤ n) : f.at i ≤ g.at i := by
  have h' := of_decide_eq_true h
  have h0 : (f.sub g).at 0 ≤ 0 := by simp; omega
  have hn : (f.sub g).at n ≤ 0 := by simp; omega
  let d := f.sub g
  have h0' : d.c ≤ 0 := by simpa [d, Aff.at] using h0
  have hn' : d.c + d.m*(4*(n:Int)) ≤ 0 := hn
  have hd : d.at i ≤ 0 := by
    by_cases hm : 0 ≤ d.m
    · have hh := Int.mul_le_mul_of_nonneg_left (show 4*i ≤ 4*(n:Int) by omega) hm
      unfold Aff.at; omega
    · have hh := Int.mul_le_mul_of_nonpos_left (show d.m ≤ 0 by omega) (show 0 ≤ 4*i by omega)
      unfold Aff.at; omega
  dsimp [d] at hd
  simp at hd
  omega

theorem at_mod4 (f : Aff) (i : Int) : f.at i % 4 = f.c % 4 := by
  unfold Aff.at
  rw [← Int.mul_assoc, Int.mul_comm f.m 4, Int.mul_assoc]
  exact Int.add_mul_emod_self_left _ _ _


theorem at_mod2 (f : Aff) (i : Int) : f.at i % 2 = f.c % 2 := by
  rw [← Int.emod_emod_of_dvd (f.at i) (show (2:Int) ∣ 4 by decide), at_mod4]
  exact Int.emod_emod_of_dvd _ (by decide)

inductive Guard where
  | le (f g : Aff)
  | eq (f g : Aff)
  | mod4 (f : Aff) (r : Int)
  | notMod4 (f : Aff) (r : Int)
  | mod2 (f : Aff) (r : Int)
  deriving Repr

def Guard.holds (i : Int) : Guard → Prop
  | .le f g => f.at i ≤ g.at i
  | .eq f g => f.at i = g.at i
  | .mod4 f r => f.at i % 4 = r
  | .notMod4 f r => f.at i % 4 ≠ r
  | .mod2 f r => f.at i % 2 = r

def Guard.check (n : Nat) : Guard → Bool
  | .le f g => leCheck f g n
  | .eq f g => leCheck f g n && leCheck g f n
  | .mod4 f r => decide (f.c % 4 = r)
  | .notMod4 f r => decide (f.c % 4 ≠ r)
  | .mod2 f r => decide (f.c % 2 = r)

theorem guard_sound {g : Guard} {n : Nat} (h : g.check n = true)
    {i : Int} (hi : 0 ≤ i) (hin : i ≤ n) : g.holds i := by
  cases g with
  | le f g => exact leCheck_sound h hi hin
  | eq f g =>
    have ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    exact Int.le_antisymm (leCheck_sound h₁ hi hin) (leCheck_sound h₂ hi hin)
  | mod4 f r => simpa [Guard.holds, at_mod4] using of_decide_eq_true h
  | notMod4 f r => simpa [Guard.holds, at_mod4] using of_decide_eq_true h
  | mod2 f r => simpa [Guard.holds, at_mod2] using of_decide_eq_true h

abbrev State := Int × Int
abbrev Line := Aff × Aff

def Line.at (p : Line) (i : Int) : State := (p.1.at i,p.2.at i)
def Rch (s t : State) : Prop := ∃ n r, Reach s.1 s.2 t.1 t.2 n r

theorem rch_refl (s : State) : Rch s s := ⟨0,0,.refl _ _⟩
theorem rch_one {a b a' b' r : Int} (h : aStep a b = some (a',b',r)) :
    Rch (a,b) (a',b') := ⟨1+0,r+0,.step h (.refl _ _)⟩
theorem reach_trans {a b c d e f n r m s : Int} (h : Reach a b c d n r)
    (k : Reach c d e f m s) : Reach a b e f (n+m) (r+s) := by
  induction h with
  | refl => simpa using k
  | step hs ht ih =>
    rw [Int.add_assoc,Int.add_assoc]
    exact Reach.step hs (ih k)
theorem rch_trans {s t u : State} (h : Rch s t) (k : Rch t u) : Rch s u := by
  obtain ⟨n,r,h⟩ := h
  obtain ⟨m,c,k⟩ := k
  exact ⟨n+m,r+c,reach_trans h k⟩

inductive Letter where
  | D | A | B | C | E | F | U | V | W | X
  deriving Repr, DecidableEq

open Guard in
def Letter.guards (l : Letter) (a b : Aff) : List Guard :=
  match l with
  | .D => [le (a.shift 4) b]
  | .A => [le (.const 6) a, eq b (.const 1), mod4 a 2]
  | .B => [le (.const 6) a, eq b (.const 1), notMod4 a 2]
  | .C => [le (.const 6) a, eq b (.const 3), mod4 a 2]
  | .E => [le (.const 6) a, eq b (.const 3), notMod4 a 2]
  | .F => [le (.const 5) b, eq b (a.shift 1), mod2 b 1]
  | .U => [le (.const 5) b, le (b.shift 1) a, mod2 b 1, mod4 ((a.sub b).shift 5) 2]
  | .V => [le (.const 5) b, le (b.shift 1) a, mod2 b 1, notMod4 ((a.sub b).shift 5) 2]
  | .W => [le b (a.shift 2), mod2 b 0, mod4 (a.sub b) 2]
  | .X => [le b (a.shift 2), mod2 b 0, notMod4 (a.sub b) 2]

def Letter.apply (l : Letter) (p : Line) : Line :=
  let (a,b) := p
  match l with
  | .D => ((a.scale 2).shift 6,(b.sub a).shift (-3))
  | .A => (.const 6,a.shift 7)
  | .B => (.const 22,a.shift (-2))
  | .C => (.const 6,a.shift 13)
  | .E => (a.shift 8,.const 2)
  | .F => (.const 6,(a.add b).shift 2)
  | .U => ((a.sub b).shift 11,(b.scale 2).shift (-4))
  | .V => ((a.sub b).shift 19,(b.scale 2).shift (-8))
  | .W => (.const 6,(a.add b).shift 7)
  | .X => (.const 22,(a.add b).shift (-2))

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

theorem letter_sound (l : Letter) (p : Line) (i : Int)
    (h : ∀ g ∈ l.guards p.1 p.2, g.holds i) : Rch (p.at i) ((l.apply p).at i) := by
  rcases p with ⟨a,b⟩
  have hstep : ∃ r, aStep (a.at i) (b.at i) = some (((l.apply (a,b)).at i).1, ((l.apply (a,b)).at i).2,r) := by
    refine ⟨l.cost (a.at i) (b.at i), ?_⟩
    cases l <;> simp [Letter.guards,Guard.holds] at h <;>
      simp [Line.at,Letter.apply,Letter.cost,aStep]
    all_goals repeat' first | split | (exfalso; omega)
    all_goals simp only [Option.some.injEq, Prod.mk.injEq]
    all_goals (repeat' apply And.intro) <;> first | trivial | omega
  obtain ⟨r,hr⟩ := hstep
  exact rch_one hr


def wordCheck (n : Nat) (p : Line) : List Letter → Option Line
  | [] => some p
  | l::ls => if (l.guards p.1 p.2).all (Guard.check n)
             then wordCheck n (l.apply p) ls else none

theorem word_sound {n : Nat} {p q : Line} {w : List Letter}
    (h : wordCheck n p w = some q) {i : Int} (hi : 0 ≤ i) (hin : i ≤ n) :
    Rch (p.at i) (q.at i) := by
  induction w generalizing p with
  | nil =>
    simp [wordCheck] at h
    subst q
    exact rch_refl _
  | cons l ls ih =>
    simp only [wordCheck] at h
    split at h
    next hg =>
      apply rch_trans (letter_sound l p i ?_) (ih h)
      intro g hmem
      exact guard_sound (List.all_eq_true.mp hg g hmem) hi hin
    next => contradiction

-- A repeated word whose input/output shift by the same multiple of four.
-- Check the full parameter interval in one traversal of the word.
def repeatCheck (s : State) (da db : Int) (n : Nat) (w : List Letter) : Bool :=
  let p : Line := (⟨s.1,da⟩,⟨s.2,db⟩)
  let q : Line := (⟨s.1+4*da,da⟩,⟨s.2+4*db,db⟩)
  wordCheck (n-1) p w == some q

def advance (s : State) (da db : Int) (i : Int) : State :=
  (s.1+4*da*i,s.2+4*db*i)

theorem repeat_sound {s : State} {da db : Int} {n : Nat} {w : List Letter}
    (h : repeatCheck s da db n w = true) : Rch s (advance s da db n) := by
  let p : Line := (⟨s.1,da⟩,⟨s.2,db⟩)
  let q : Line := (⟨s.1+4*da,da⟩,⟨s.2+4*db,db⟩)
  have hcheck : wordCheck (n-1) p w = some q := by
    exact beq_iff_eq.mp h
  have hround (j : Nat) (hj : j < n) : Rch (advance s da db j) (advance s da db (j+1)) := by
    have hh := word_sound hcheck (i := j) (by omega) (by omega)
    have hp : p.at (j:Int) = advance s da db j := by
      simp [p,Line.at,Aff.at,advance,Int.mul_left_comm,Int.mul_comm]
    have hq : q.at (j:Int) = advance s da db ((j: Int)+1) := by
      simp [q,Line.at,Aff.at,advance,Int.mul_comm,Int.mul_left_comm]
      simp only [Int.add_mul,Int.mul_add]
      constructor <;> omega
    rw [hp,hq] at hh
    simpa using hh
  have ht : ∀ j : Nat, j ≤ n → Rch s (advance s da db j) := by
    intro j
    induction j with
    | zero => simpa [advance] using rch_refl s
    | succ j ih =>
      intro hj
      exact rch_trans (ih (by omega)) (hround j (by omega))
  exact ht n (by omega)

#print axioms leCheck_sound
#print axioms guard_sound
#print axioms word_sound
#print axioms repeat_sound

end H272Affine
