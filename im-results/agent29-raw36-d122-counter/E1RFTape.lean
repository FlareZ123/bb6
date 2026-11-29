import E1RFColumnSafety

namespace BB6.Agent18E1RFTape
open BB6.Agent18E1RFColumn

abbrev Ray := Nat → Bool
abbrev Row := Nat → Digit

def push {α : Type} (x : α) (r : Nat → α) : Nat → α
  | 0 => x
  | n+1 => r n

def tail {α : Type} (r : Nat → α) : Nat → α := fun n => r (n+1)

@[simp] theorem push_zero {α : Type} (x : α) (r : Nat → α) : push x r 0 = x := rfl
@[simp] theorem tail_push {α : Type} (x : α) (r : Nat → α) : tail (push x r) = r := rfl
@[simp] theorem push_tail {α : Type} (r : Nat → α) : push (r 0) (tail r) = r := by
  funext n
  cases n <;> rfl

def hi : Digit → Bool
  | .two => true
  | _ => false

def lo : Digit → Bool
  | .one => true
  | _ => false

def bits (row : Row) (n : Nat) : Bool :=
  if n % 2 = 0 then hi (row (n/2)) else lo (row (n/2))

theorem bits_head (row : Row) : bits row = push (hi (row 0)) (push (lo (row 0)) (bits (tail row))) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      change (if (n+1+1)%2=0 then hi (row ((n+1+1)/2)) else lo (row ((n+1+1)/2))) = _
      change _ = if n%2=0 then hi (row (n/2+1)) else lo (row (n/2+1))
      rw [show (n+1+1)%2 = n%2 by omega, show (n+1+1)/2 = n/2+1 by omega]

def fromSignal (s : Signal) (row : Row) : Nat → Signal
  | 0 => s
  | j+1 => (delta (fromSignal s row j) (row j)).2

def transform (s : Signal) (row : Row) (j : Nat) : Digit :=
  (delta (fromSignal s row j) (row j)).1

def safeRow (s : Signal) (row : Row) : Prop := ∀ j, safe (fromSignal s row j) (row j)

theorem signal_tail (s : Signal) (row : Row) (j : Nat) :
    fromSignal (delta s (row 0)).2 (tail row) j = fromSignal s row (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (delta (fromSignal (delta s (row 0)).2 (tail row) j) (row (j+1))).2 = _
    rw [ih]
    rfl

theorem safe_tail {s : Signal} {row : Row} (h : safeRow s row) :
    safeRow (delta s (row 0)).2 (tail row) := by
  intro j
  rw [signal_tail]
  exact h (j+1)

theorem transform_head (s : Signal) (row : Row) :
    transform s row = push (delta s (row 0)).1 (transform (delta s (row 0)).2 (tail row)) := by
  funext j
  cases j with
  | zero => rfl
  | succ j =>
    change (delta (fromSignal s row (j+1)) (row (j+1))).1 = _
    rw [← signal_tail]
    rfl

theorem d_inert (row : Row) (j : Nat) : fromSignal .d row j = .d := by
  induction j with
  | zero => rfl
  | succ j ih => simp [fromSignal, ih, delta]

theorem d_copy (row : Row) : transform .d row = row := by
  funext j
  simp [transform, d_inert, delta]

theorem from_a (row : Row) (j : Nat) : fromSignal .a row j = rowSignal row j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [fromSignal, rowSignal, ih]

theorem transform_a (row : Row) : transform .a row = nextRow row := by
  funext j
  simp [transform, nextRow, from_a]

/-- Infinite-ray zipper, with scanned cell included in the left ray,
    matching the original SweepPumping zipper orientation. -/
structure Tape where
  q : Fin 6
  l : Ray
  r : Ray

structure Action where
  write : Bool
  right : Bool
  next : Fin 6

def table (q : Fin 6) (x : Bool) : Option Action :=
  match q.val, x with
  | 0, false => some ⟨true,true,1⟩
  | 0, true  => some ⟨false,false,5⟩
  | 1, false => some ⟨true,true,2⟩
  | 1, true  => some ⟨false,true,0⟩
  | 2, false => some ⟨false,true,3⟩
  | 2, true  => some ⟨false,true,5⟩
  | 3, false => some ⟨false,false,3⟩
  | 3, true  => some ⟨true,true,4⟩
  | 4, false => some ⟨true,true,5⟩
  | 5, false => some ⟨true,false,0⟩
  | 5, true  => some ⟨false,false,5⟩
  | _, _ => none

def move (a : Action) (z : Tape) : Tape :=
  if a.right then ⟨a.next,push (z.r 0) (push a.write (tail z.l)),tail z.r⟩
  else ⟨a.next,tail z.l,push a.write z.r⟩

def step (z : Tape) : Option Tape := (table z.q (z.l 0)).map (fun a => move a z)

def run : Nat → Tape → Option Tape
  | 0, z => some z
  | n+1, z => (step z).bind (run n)

theorem run_add (n k : Nat) (z : Tape) : run (n+k) z = (run n z).bind (run k) := by
  induction n generalizing z with
  | zero => simp [run]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [run]
    cases step z with
    | none => rfl
    | some z => exact ih z

def Live (a b : Tape) : Prop := ∃ t, 0 < t ∧ run t a = some b

theorem join {a b c : Tape} {n k : Nat} (h : run n a = some b) (g : run k b = some c) :
    run (n+k) a = some c := by rw [run_add,h]; exact g

theorem live_join {a b c : Tape} (h : Live a b) (g : Live b c) : Live a c := by
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨k,hk,g⟩ := g
  exact ⟨n+k,by omega,join h g⟩

def p2 (x y : Bool) (r : Ray) : Ray := push x (push y r)

def e (d : Digit) (r : Ray) : Ray := p2 (hi d) (lo d) r

theorem bits_step (row : Row) : bits row = e (row 0) (bits (tail row)) := bits_head row

theorem bits_transform (s : Signal) (row : Row) :
    bits (transform s row) = e (delta s (row 0)).1 (bits (transform (delta s (row 0)).2 (tail row))) := by
  rw [bits_step (transform s row), transform_head s row]
  rfl

-- Active evaluation starts at A on the first bit of 00 or 01; finishes
-- at F on the preceding cell, with arbitrary left context untouched.
def active (b : Bool) (L : Ray) (row : Row) : Tape := ⟨0,push false L,push b (bits row)⟩
def done (b : Bool) (L : Ray) (row : Row) : Tape := ⟨5,L,p2 false b (bits row)⟩

-- Literal arbitrary-ray primitive bridges. The input words below are
-- unrolled on the left (head first) and right (nearest first) rays.
theorem a0_case (L R : Ray) :
    run 11 ⟨0,push false L,push false (e .zero R)⟩ =
      some ⟨5,L,p2 false false (e .one R)⟩ := rfl

theorem a10_case (L R : Ray) :
    run 11 ⟨0,push false L,push false (e .one (e .zero R))⟩ =
      some ⟨5,L,p2 false false (e .two (e .one R))⟩ := rfl

theorem a11_case (L R : Ray) :
    run 11 ⟨0,push false L,push false (e .one (e .one R))⟩ =
      some ⟨5,L,p2 false false (e .two (e .zero R))⟩ := rfl

theorem a2_enter (L R : Ray) :
    run 4 ⟨0,push false L,push false (e .two R)⟩ =
      some ⟨0,push false (p2 true true L),push true R⟩ := rfl

theorem a2_exit (L R : Ray) :
    run 2 ⟨5,p2 true true L,R⟩ = some ⟨5,L,p2 false false R⟩ := rfl

theorem scan_enter (L R : Ray) :
    run 2 ⟨0,push false L,push true R⟩ =
      some ⟨0,push (R 0) (p2 false true L),tail R⟩ := rfl

theorem scan_exit (L R : Ray) :
    run 2 ⟨5,p2 false true L,R⟩ = some ⟨5,L,p2 false true R⟩ := rfl

theorem scan_two (L R : Ray) :
    run 3 ⟨0,push false L,push true (e .two R)⟩ =
      some ⟨5,p2 false true L,e .zero R⟩ := rfl

-- Step bounds come from the exact active-signal cutoff: recursive calls
-- consume one digit, and b is handled by the two finite terminal cases.
theorem eval_active (k : Nat) : ∀ (s : Signal) (row : Row) (L : Ray),
    (s = .a ∨ s = .c) → safeRow s row → fromSignal s row k = .d →
    Live (active (s = .c) L row) (done (s = .c) L (transform s row)) := by
  induction k with
  | zero =>
    intro s row L hs _ h
    rcases hs with rfl | rfl <;> contradiction
  | succ k ih =>
    intro s row L hs hsafety hcut
    have htail := safe_tail hsafety
    have hcut' := (signal_tail s row k).trans hcut
    rcases hs with rfl | rfl
    · -- signal a
      cases hx : row 0 with
      | zero =>
        have ho : bits (transform .a row) = e .one (bits (tail row)) := by
          rw [bits_transform, hx]; exact congrArg (e .one ∘ bits) (d_copy (tail row))
        simp only [active,done,ho]
        rw [bits_step row, hx]
        exact ⟨11,by decide,a0_case L _⟩
      | one =>
        have hb : safeRow .b (tail row) := by simpa [hx,delta] using htail
        have h0 := hb 0
        cases hy : tail row 0 with
        | zero =>
          have ho : bits (transform .a row) = e .two (e .one (bits (tail (tail row)))) := by
            rw [bits_transform,hx]
            change e .two (bits (transform .b (tail row))) = _
            rw [bits_transform,hy]
            simp [delta,d_copy]
          simp only [active,done,ho]
          rw [bits_step row,hx,bits_step (tail row),hy]
          exact ⟨11,by decide,a10_case L _⟩
        | one =>
          have ho : bits (transform .a row) = e .two (e .zero (bits (tail (tail row)))) := by
            rw [bits_transform,hx]
            change e .two (bits (transform .b (tail row))) = _
            rw [bits_transform,hy]
            simp [delta,d_copy]
          simp only [active,done,ho]
          rw [bits_step row,hx,bits_step (tail row),hy]
          exact ⟨11,by decide,a11_case L _⟩
        | two => simp [safe,fromSignal,hy] at h0
      | two =>
        have hc : safeRow .c (tail row) := by simpa [hx,delta] using htail
        have hkc : fromSignal .c (tail row) k = .d := by simpa [hx,delta] using hcut'
        obtain ⟨t,ht,h⟩ := ih .c (tail row) (p2 true true L) (Or.inr rfl) hc hkc
        have ho : bits (transform .a row) = e .one (bits (transform .c (tail row))) := by
          rw [bits_transform,hx]; rfl
        simp only [active,done,ho]
        rw [bits_step row,hx]
        refine ⟨4+t+2,by omega,?_⟩
        exact join (join (a2_enter L _) h) (a2_exit L _)
    · -- signal c
      cases hx : row 0 with
      | zero =>
        have ha : safeRow .a (tail row) := by simpa [hx,delta] using htail
        have hka : fromSignal .a (tail row) k = .d := by simpa [hx,delta] using hcut'
        obtain ⟨t,ht,h⟩ := ih .a (tail row) (p2 false true L) (Or.inl rfl) ha hka
        have ho : bits (transform .c row) = e .zero (bits (transform .a (tail row))) := by
          rw [bits_transform,hx]; rfl
        simp only [active,done,decide_true,ho]
        rw [bits_step row,hx]
        refine ⟨2+t+2,by omega,?_⟩
        exact join (join (scan_enter L _) h) (scan_exit L _)
      | one =>
        have hc : safeRow .c (tail row) := by simpa [hx,delta] using htail
        have hkc : fromSignal .c (tail row) k = .d := by simpa [hx,delta] using hcut'
        obtain ⟨t,ht,h⟩ := ih .c (tail row) (p2 false true L) (Or.inr rfl) hc hkc
        have ho : bits (transform .c row) = e .one (bits (transform .c (tail row))) := by
          rw [bits_transform,hx]; rfl
        simp only [active,done,decide_true,ho]
        rw [bits_step row,hx]
        refine ⟨2+t+2,by omega,?_⟩
        exact join (join (scan_enter L _) h) (scan_exit L _)
      | two =>
        have ho : bits (transform .c row) = e .zero (bits (tail row)) := by
          rw [bits_transform,hx]; simp [delta,d_copy]
        simp only [active,done,decide_true,ho]
        rw [bits_step row,hx]
        exact ⟨5,by decide,join (scan_two L _) (scan_exit L _)⟩

def repeatPair (x y : Bool) : Nat → Ray → Ray
  | 0, r => r
  | n+1, r => p2 x y (repeatPair x y n r)

theorem repeat_snoc (x y : Bool) (n : Nat) (r : Ray) :
    repeatPair x y n (p2 x y r) = p2 x y (repeatPair x y n r) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [repeatPair,ih]

theorem enter_prefix (p : Nat) (L R : Ray) :
    run (2*p) ⟨0,push false L,repeatPair true false p (push false R)⟩ =
      some ⟨0,push false (repeatPair false true p L),push false R⟩ := by
  induction p generalizing L with
  | zero => rfl
  | succ p ih =>
    have h : run 2 ⟨0,push false L,repeatPair true false (p+1) (push false R)⟩ =
        some ⟨0,push false (p2 false true L),repeatPair true false p (push false R)⟩ := by
      cases p <;> rfl
    have g := ih (p2 false true L)
    have H := join h g
    rw [repeat_snoc] at H
    rw [show 2*(p+1)=2+2*p by omega]
    exact H

theorem exit_prefix (p : Nat) (L R : Ray) :
    run (2*p) ⟨5,repeatPair false true p L,R⟩ =
      some ⟨5,L,repeatPair false true p R⟩ := by
  induction p generalizing R with
  | zero => rfl
  | succ p ih =>
    have h := scan_exit (repeatPair false true p L) R
    have H := join h (ih (p2 false true R))
    rw [repeat_snoc] at H
    rw [show 2*(p+1)=2+2*p by omega]
    exact H

theorem rotate_prefix (p : Nat) (R : Ray) :
    push true (repeatPair false true p R) = repeatPair true false p (push true R) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change p2 true false (push true (repeatPair false true p R)) =
      p2 true false (repeatPair true false p (push true R))
    rw [ih]

def zeros : Ray := fun _ => false

def root (p : Nat) (row : Row) : Tape :=
  ⟨0,zeros,repeatPair true false p (push false (bits row))⟩

theorem root_step (p : Nat) (row : Row) (hs : safeRow .a row)
    (k : Nat) (hk : fromSignal .a row k = .d) : Live (root p row) (root (p+1) (transform .a row)) := by
  have h := enter_prefix p zeros (bits row)
  obtain ⟨t,ht,g⟩ := eval_active k .a row (repeatPair false true p zeros) (Or.inl rfl) hs hk
  have h' := join h g
  have h'' := join h' (exit_prefix p zeros (p2 false false (bits (transform .a row))))
  have f : run 1 ⟨5,zeros,repeatPair false true p (p2 false false (bits (transform .a row)))⟩ =
      some ⟨0,zeros,push true (repeatPair false true p (p2 false false (bits (transform .a row))))⟩ := rfl
  have H := join h'' f
  rw [rotate_prefix] at H
  have eq : repeatPair true false p (push true (p2 false false (bits (transform .a row)))) =
      repeatPair true false (p+1) (push false (bits (transform .a row))) := by
    exact repeat_snoc true false p _
  rw [eq] at H
  exact ⟨2*p+t+2*p+1,by omega,H⟩

theorem root_growth (n : Nat) : Live (root n (grid n)) (root (n+1) (grid (n+1))) := by
  obtain ⟨hs,k,hk⟩ := row_total n
  have hsafe : safeRow .a (grid n) := by
    intro j
    rw [from_a]
    exact hs j
  have hcut : fromSignal .a (grid n) k = .d := by
    rw [from_a]
    exact (hk k (Nat.le_refl _)).2
  have h := root_step n (grid n) hsafe k hcut
  rw [transform_a] at h
  exact h

def blank : Tape := ⟨0,zeros,zeros⟩

theorem root_zero : root 0 (grid 0) = blank := by
  have h : bits (grid 0) = zeros := by
    funext n
    simp [bits,grid,hi,lo,zeros]
  unfold root blank
  rw [h]
  congr 1
  funext n
  cases n <;> rfl

/-- Arbitrarily long live primitive runs in the exact functional-ray model. -/
theorem arbitrary (n : Nat) : ∃ t, n ≤ t ∧ run t blank = some (root n (grid n)) := by
  induction n with
  | zero => exact ⟨0,by decide,congrArg some root_zero.symm⟩
  | succ n ih =>
    obtain ⟨t,ht,h⟩ := ih
    obtain ⟨u,hu,g⟩ := root_growth n
    exact ⟨t+u,by omega,join h g⟩

theorem live_every_length (n : Nat) : ∃ z, run n blank = some z := by
  obtain ⟨t,ht,h⟩ := arbitrary n
  rw [show t=n+(t-n) by omega,run_add] at h
  cases hn : run n blank with
  | none => simp [hn] at h
  | some z => exact ⟨z,rfl⟩

#print axioms eval_active
#print axioms root_growth
#print axioms live_every_length
end BB6.Agent18E1RFTape
