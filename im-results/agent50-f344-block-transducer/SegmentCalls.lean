import FiniteCalls
import Lean.Elab.Tactic.Omega

namespace BB6.Agent50F344Finite
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller
abbrev E : Fin 6 := 4

def BECall (s t : List Bool) : Prop := ∀ q : Fin 6, (q=B ∨ q=E) → ∀ b r,
  Exec ⟨q,s,b::r⟩ ⟨A,b::t,r⟩
abbrev BEPath := Path BECall

def halfCalls (x : Bool) (n : Nat) := (n + if x then 1 else 0)/2
def flipN (x : Bool) (n : Nat) := if n%2=0 then x else !x

theorem half_false (n : Nat) : halfCalls false (n+1) = halfCalls true n := by
  simp [halfCalls]
theorem half_true (n : Nat) : halfCalls true (n+1) = 1+halfCalls false n := by
  simp [halfCalls]; omega
theorem flip_succ (x : Bool) (n : Nat) : flipN x (n+1)=flipN (!x) n := by
  unfold flipN
  by_cases h : n%2=0
  · have h' : (n+1)%2≠0 := by omega
    simp [h,h']
  · have h' : (n+1)%2=0 := by omega
    simp [h,h']

/-- Alternating finite controller: the low phase issues no downstream
requests; the high phase issues exactly K. Generalizes X and terminal Y. -/
theorem alternating {α β : Type} {S : α→α→Prop} {R : β→β→Prop}
    (f : Bool→α→β) (K : Nat)
    (low : ∀ s, R (f false s) (f true s))
    (high : ∀ s t, Path S K s t → R (f true s) (f false t))
    (n : Nat) (x : Bool) (s t : α)
    (h : Path S (halfCalls x n*K) s t) : Path R n (f x s) (f (flipN x n) t) := by
  induction n generalizing x s t with
  | zero =>
    have hz : halfCalls x 0*K=0 := by cases x <;> simp [halfCalls]
    rw [hz] at h
    rw [Path.zero h]
    simp [flipN]
    exact .nil _
  | succ n ih =>
    rw [flip_succ]
    cases x with
    | false =>
      rw [half_false] at h
      exact .cons (low s) (ih true s t h)
    | true =>
      rw [half_true,Nat.add_mul, Nat.one_mul] at h
      obtain ⟨u,hu,ht⟩ := Path.split K (halfCalls false n*K) h
      exact .cons (high s u hu) (ih false u t ht)

theorem be_enter9 (s r : List Bool) (q : Fin 6) (hq : q=B ∨ q=E) :
    ent q 9 s r ⟹₅₀ outL B 6 s r := by
  rcases hq with rfl|rfl
  · exact ⟨4,by decide,rfl⟩
  · exact ⟨8,by decide,rfl⟩
theorem a6 (s r : List Bool) : leftIn A 6 s r ⟹₅₀ outL E 7 s r := ⟨9,by decide,rfl⟩
theorem a7 (s r : List Bool) : leftIn A 7 s r ⟹₅₀ outL E 3 s r := ⟨5,by decide,rfl⟩
theorem a3 (s r : List Bool) (b : Bool) : leftIn A 3 s (b::r) ⟹₅₀ outR A 9 s r b := ⟨12,by decide,rfl⟩

theorem inner9_call (s t : List Bool) (h : BEPath 3 s t) :
    BECall (digit 9++s) (digit 9++t) := by
  obtain ⟨u,hu,ht⟩ := Path.split 1 2 h
  obtain ⟨v,hv,ht⟩ := Path.split 1 1 ht
  have h1 := Path.single hu
  have h2 := Path.single hv
  have h3 := Path.single ht
  intro q hq b r
  calc
    ent q 9 s (b::r) ⟹₅₀ outL B 6 s (b::r) := be_enter9 s _ q hq
    _ ⟹₅₀ leftIn A 6 u (b::r) := h1 B (Or.inl rfl) false (true::true::false::b::r)
    _ ⟹₅₀ outL E 7 u (b::r) := a6 _ _
    _ ⟹₅₀ leftIn A 7 v (b::r) := h2 E (Or.inr rfl) true (true::true::false::b::r)
    _ ⟹₅₀ outL E 3 v (b::r) := a7 _ _
    _ ⟹₅₀ leftIn A 3 t (b::r) := h3 E (Or.inr rfl) true (true::false::false::b::r)
    _ ⟹₅₀ _ := a3 _ _ _

theorem inner9_batch (n : Nat) (s t : List Bool) (h : BEPath (3*n) s t) :
    BEPath n (digit 9++s) (digit 9++t) := by
  induction n generalizing s t with
  | zero =>
    have e : s=t := Path.zero h
    subst t; exact .nil _
  | succ n ih =>
    have h' : BEPath (3+3*n) s t := by rw [show 3+3*n=3*(n+1) by omega]; exact h
    obtain ⟨u,hu,ht⟩ := Path.split 3 (3*n) h'
    exact .cons (inner9_call s u hu) (ih u t ht)

def nines : Nat → List Bool
  | 0 => []
  | n+1 => digit 9++nines n

theorem nines_batch (k n : Nat) (s t : List Bool) (h : BEPath (3^k*n) s t) :
    BEPath n (nines k++s) (nines k++t) := by
  induction k generalizing n with
  | zero => simpa [nines] using h
  | succ k ih =>
    have h' : BEPath (3^k*(3*n)) s t := by
      rw [Nat.pow_succ, Nat.mul_assoc] at h
      exact h
    exact inner9_batch n _ _ (ih (3*n) h')

def yPrefix (k : Nat) (x : Bool) (s : List Bool) : List Bool :=
  digit (if x then 9 else 8) ++ digit 6 ++ sixes k ++ false::s

theorem y_low (k : Nat) (s : List Bool) : BECall (yPrefix k false s) (yPrefix k true s) := by
  intro q hq b r
  rcases hq with rfl|rfl
  · exact ⟨7,by decide,rfl⟩
  · exact ⟨11,by decide,rfl⟩

theorem y_finish (l r : List Bool) (b : Bool) :
    leftIn B 6 (digit 2++l) (b::r) ⟹₅₀ outR A 8 (digit 6++l) r b := ⟨12,by decide,rfl⟩

theorem y_high (k : Nat) (s t : List Bool) (h : GPath (3^k) s t) :
    BECall (yPrefix k true s) (yPrefix k false t) := by
  intro q hq b r
  calc
    ent q 9 (digit 6++sixes k++false::s) (b::r) ⟹₅₀
      outL B 6 (digit 6++sixes k++false::s) (b::r) := be_enter9 _ _ _ hq
    _ ⟹₅₀ leftIn B 6 (digit 2++sixes k++false::t) (b::r) :=
      (finite_all_sizes k).1 s t h false (true::true::false::b::r)
    _ ⟹₅₀ _ := y_finish _ _ _

theorem y_batch (k n : Nat) (x : Bool) (s t : List Bool)
    (h : GPath (halfCalls x n*3^k) s t) :
    BEPath n (yPrefix k x s) (yPrefix k (flipN x n) t) :=
  alternating (yPrefix k) (3^k) (y_low k) (y_high k) n x s t h

def xPrefix (x : Bool) (s : List Bool) : List Bool :=
  (digit (if x then 5 else 1)).tail ++ s

theorem x_low (s : List Bool) : GCall (xPrefix false s) (xPrefix true s) := by
  intro b r
  exact ⟨3,by decide,rfl⟩

theorem x_high (s t : List Bool) (h : BEPath 1 s t) :
    GCall (xPrefix true s) (xPrefix false t) := by
  have h1 := Path.single h
  intro b r
  calc
    ent D 5 s (b::r) ⟹₅₀ outL E 11 s (b::r) := ⟨6,by decide,rfl⟩
    _ ⟹₅₀ leftIn A 11 t (b::r) := h1 E (Or.inr rfl) true (true::false::true::b::r)
    _ ⟹₅₀ outR F 1 t r b := ⟨12,by decide,rfl⟩

theorem x_batch (n : Nat) (x : Bool) (s t : List Bool)
    (h : BEPath (halfCalls x n) s t) :
    GPath n (xPrefix x s) (xPrefix (flipN x n) t) := by
  exact alternating xPrefix 1 x_low x_high n x s t (by simpa using h)

def segPrefix (x y : Bool) (r k : Nat) (s : List Bool) : List Bool :=
  xPrefix x (nines r ++ yPrefix k y s)

def segCount (x y : Bool) (r k n : Nat) : Nat :=
  halfCalls y (3^r*halfCalls x n)*3^k

/-- Arbitrary-length exact finite request-count theorem for X 9^r Y 6^(k+1).
No assumption that any suffix has an infinite successful G orbit. -/
theorem segment_batch (x y : Bool) (r k n : Nat) (s t : List Bool)
    (h : GPath (segCount x y r k n) s t) :
    GPath n (segPrefix x y r k s)
      (segPrefix (flipN x n) (flipN y (3^r*halfCalls x n)) r k t) := by
  exact x_batch n x _ _ (nines_batch r (halfCalls x n) _ _
    (y_batch k (3^r*halfCalls x n) y s t h))

structure Segment where
  x : Bool
  y : Bool
  r : Nat
  k : Nat

def chainPrefix : List Segment → List Bool → List Bool
  | [], s => s
  | g::gs, s => segPrefix g.x g.y g.r g.k (chainPrefix gs s)

def chainCount : List Segment → Nat → Nat
  | [], n => n
  | g::gs, n => chainCount gs (segCount g.x g.y g.r g.k n)

def chainFlip : List Segment → Nat → List Segment
  | [], _ => []
  | g::gs, n =>
    ⟨flipN g.x n,flipN g.y (3^g.r*halfCalls g.x n),g.r,g.k⟩ ::
      chainFlip gs (segCount g.x g.y g.r g.k n)

theorem chain_batch (gs : List Segment) (n : Nat) (s t : List Bool)
    (h : GPath (chainCount gs n) s t) :
    GPath n (chainPrefix gs s) (chainPrefix (chainFlip gs n) t) := by
  induction gs generalizing n with
  | nil => exact h
  | cons g gs ih =>
    exact segment_batch g.x g.y g.r g.k n _ _ (ih (segCount g.x g.y g.r g.k n) h)

theorem segPrefix_append (x y : Bool) (r k : Nat) (s L : List Bool) :
    segPrefix x y r k (s++L) = segPrefix x y r k s ++ L := by
  simp only [segPrefix,xPrefix,yPrefix,List.cons_append,List.append_assoc]

theorem chainPrefix_append (gs : List Segment) (s L : List Bool) :
    chainPrefix gs (s++L) = chainPrefix gs s ++ L := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change segPrefix g.x g.y g.r g.k (chainPrefix gs (s++L)) = _
    rw [ih,segPrefix_append]; rfl

/-- Closed finite word equalities keep costly definitional equality checks
out of the symbolic arbitrary-tail proof. -/
theorem chain_batch_closed (gs : List Segment) (n K : Nat) (a b s t : List Bool)
    (hn : chainCount gs n=K) (ha : chainPrefix gs s=a)
    (hb : chainPrefix (chainFlip gs n) t=b)
    (h : ∀ L, GPath K (s++L) (t++L)) (L : List Bool) :
    GPath n (a++L) (b++L) := by
  have hp : GPath (chainCount gs n) (s++L) (t++L) := by rw [hn]; exact h L
  have H := chain_batch gs n (s++L) (t++L) hp
  rw [chainPrefix_append,chainPrefix_append,ha,hb] at H
  exact H

#print axioms chain_batch_closed

#print axioms chain_batch

#print axioms segment_batch
end BB6.Agent50F344Finite
