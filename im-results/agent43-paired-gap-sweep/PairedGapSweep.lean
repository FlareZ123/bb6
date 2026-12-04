
import Std
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep

inductive Q where | A | B | C | D | E | F
deriving DecidableEq, Repr
open Q

/-- Literal E0 instructions for H262, H289, H171, respectively. -/
inductive Variant where | RA | LB | RD
deriving DecidableEq, Repr

structure Cfg where
  q : Q
  l : List Bool
  s : Bool
  r : List Bool
deriving DecidableEq, Repr

def table (v : Variant) : Q → Bool → Option (Bool × Bool × Q)
  | A, false => some (true,true,B)
  | A, true => some (false,true,C)
  | B, false => some (true,false,C)
  | B, true => some (false,false,D)
  | C, false => some (true,true,A)
  | C, true => some (false,false,B)
  | D, false => some (true,false,E)
  | D, true => some (false,true,A)
  | E, false => some (match v with
    | .RA => (true,true,A)
    | .LB => (true,false,B)
    | .RD => (true,true,D))
  | E, true => some (true,false,F)
  | F, false => some (false,false,C)
  | F, true => none

def stepWith (t : Q → Bool → Option (Bool × Bool × Q)) (c : Cfg) : Option Cfg :=
  (t c.q c.s).map fun (w,d,q) =>
    if d then ⟨q,w::c.l,c.r.headD false,c.r.tail⟩
    else ⟨q,c.l.tail,c.l.headD false,w::c.r⟩

abbrev step (v : Variant) := stepWith (table v)

def iter (f : Cfg → Option Cfg) : Nat → Cfg → Option Cfg
  | 0,c => some c
  | n+1,c => (f c).bind (iter f n)

abbrev run (v : Variant) := iter (step v)

theorem iter_add (f : Cfg → Option Cfg) (n m : Nat) (c : Cfg) :
    iter f (n+m) c = (iter f n c).bind (iter f m) := by
  induction n generalizing c with
  | zero => simp [iter]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [iter]
    cases h : f c with
    | none => rfl
    | some c' => simp [ih]

theorem chain (v : Variant) {n m : Nat} {c d e : Cfg}
    (h1 : run v n c = some d) (h2 : run v m d = some e) :
    run v (n+m) c = some e := by
  change iter (step v) (n+m) c = some e
  rw [iter_add]
  change (run v n c).bind (run v m) = some e
  rw [h1]
  exact h2

/-- Nearest-first stack which includes the currently scanned cell. -/
def lc (q : Q) (L R : List Bool) : Cfg :=
  ⟨q,L.tail,L.headD false,R⟩

def rc (q : Q) (L R : List Bool) : Cfg :=
  ⟨q,L,R.headD false,R.tail⟩

def xs : Nat → List Bool
  | 0 => []
  | n+1 => false :: true :: xs n

abbrev y : List Bool := [false,true,true]
abbrev mark : List Bool := [true,false,false,true]
abbrev finish : List Bool := [false,false,true]

def gap (a : Nat) : List Bool := xs (a+1) ++ y

/-- a is one less than the positive number of X blocks in a gap. -/
def revCode : Nat → List Bool
  | 0 => [false,false,false,true,true]
  | n+1 => [false,false,true] ++ xs n ++ [false,false,true,true]

def gaps : List Nat → List Bool
  | [] => []
  | a::as => gap a ++ gaps as

def revCodes : List Nat → List Bool
  | [] => []
  | a::as => revCodes as ++ revCode a

def leftCost : List Nat → Nat
  | [] => 0
  | a::as => (2*a+5) + leftCost as

def rightCost : List Nat → Nat
  | [] => 0
  | a::as => (2*a+15) + rightCost as

theorem xs_snoc (n : Nat) :
    xs n ++ [false,true] = xs (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [xs, List.cons_append, ih]

theorem xs_add (m n : Nat) : xs m ++ xs n = xs (m+n) := by
  induction m with
  | zero => simp [xs]
  | succ m ih => rw [Nat.succ_add]; simp only [xs, List.cons_append, ih]

theorem leftB_xs (v : Variant) (n : Nat) (L R : List Bool) :
    run v (2*n) (lc B (xs n ++ L) R) = some (lc B L (xs n ++ R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 : run v 2 (lc B (xs (n+1) ++ L) R) =
        some (lc B (xs n ++ L) ([false,true] ++ R)) := by rfl
    have h2 := ih ([false,true] ++ R)
    have h := chain v h1 h2
    rw [show 2 + 2*n = 2*(n+1) by omega] at h
    simpa only [← List.append_assoc, xs_snoc] using h

theorem rightC_xs (v : Variant) (n : Nat) (L R : List Bool) :
    run v (2*n) (rc C L (xs n ++ R)) = some (rc C (xs n ++ L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 : run v 2 (rc C L (xs (n+1) ++ R)) =
        some (rc C ([false,true] ++ L) (xs n ++ R)) := by rfl
    have h2 := ih ([false,true] ++ L)
    have h := chain v h1 h2
    rw [show 2 + 2*n = 2*(n+1) by omega] at h
    simpa only [← List.append_assoc, xs_snoc] using h

theorem left_gap (v : Variant) (a : Nat) (L R : List Bool) :
    run v (2*a+5) (lc D (gap a ++ L) R) =
      some (lc D L (revCode a ++ R)) := by
  cases a with
  | zero => rfl
  | succ a =>
    have h1 : run v 4 (lc D (gap (a+1) ++ L) R) =
        some (lc B (xs a ++ (y ++ L)) ([false,false,true,true] ++ R)) := by
      simp only [gap, xs, List.cons_append, List.append_assoc]
      rfl
    have h2 := leftB_xs v a (y ++ L) ([false,false,true,true] ++ R)
    have h3 : run v 3 (lc B (y ++ L) (xs a ++ ([false,false,true,true] ++ R))) =
        some (lc D L ([false,false,true] ++ (xs a ++ ([false,false,true,true] ++ R)))) := by rfl
    have h := chain v (chain v h1 h2) h3
    rw [show 4 + 2*a + 3 = 2*(a+1)+5 by omega] at h
    simpa only [revCode, List.append_assoc] using h

theorem left_gaps (v : Variant) (gs : List Nat) (L R : List Bool) :
    run v (leftCost gs) (lc D (gaps gs ++ L) R) =
      some (lc D L (revCodes gs ++ R)) := by
  induction gs generalizing R with
  | nil => rfl
  | cons a gs ih =>
    have h1 := left_gap v a (gaps gs ++ L) R
    have h2 := ih (revCode a ++ R)
    simpa only [leftCost, gaps, revCodes, List.append_assoc] using chain v h1 h2

def tailCode : Nat → List Bool
  | 0 => [false,true,true]
  | n+1 => [true] ++ xs n ++ [false,false,true,true]

theorem left_tail (v : Variant) (k : Nat) (R : List Bool) :
    run v (2*k+4) (lc D (xs (k+1)) R) =
      some (rc A [true] (tailCode k ++ R)) := by
  cases k with
  | zero => rfl
  | succ k =>
    have h1 : run v 4 (lc D (xs (k+2)) R) =
        some (lc B (xs k) ([false,false,true,true] ++ R)) := by rfl
    have h2 := leftB_xs v k [] ([false,false,true,true] ++ R)
    rw [List.append_nil] at h2
    have h3 : run v 2 (lc B [] (xs k ++ ([false,false,true,true] ++ R))) =
        some (rc A [true] (true :: (xs k ++ ([false,false,true,true] ++ R)))) := by rfl
    have h := chain v (chain v h1 h2) h3
    rw [show 4+2*k+2 = 2*(k+1)+4 by omega] at h
    simpa only [tailCode, List.append_assoc, List.cons_append, List.nil_append] using h

theorem right_tail (v : Variant) (k : Nat) (R : List Bool) :
    run v (2*k+7) (rc A [true] (tailCode k ++ R)) =
      some (rc B (mark ++ xs k) R) := by
  cases k with
  | zero => rfl
  | succ k =>
    have h1 : run v 1 (rc A [true] (tailCode (k+1) ++ R)) =
        some (rc C [false,true] (xs k ++ ([false,false,true,true] ++ R))) := by
      simp only [tailCode, List.append_assoc]
      rfl
    have h2 := rightC_xs v k [false,true] ([false,false,true,true] ++ R)
    rw [xs_snoc] at h2
    have h3 : run v 8 (rc C (xs (k+1)) ([false,false,true,true] ++ R)) =
        some (rc B (mark ++ xs (k+1)) R) := by rfl
    have h := chain v (chain v h1 h2) h3
    rw [show 1+2*k+8=2*(k+1)+7 by omega] at h
    exact h

theorem right_gap (v : Variant) (a : Nat) (L R : List Bool) :
    run v (2*a+15) (rc B (mark ++ L) (revCode a ++ R)) =
      some (rc B (mark ++ gap a ++ L) R) := by
  cases a with
  | zero => rfl
  | succ a =>
    have h1 : run v 9 (rc B (mark ++ L) (revCode (a+1) ++ R)) =
        some (rc C ([false,true] ++ (gap 0 ++ L)) (xs a ++ ([false,false,true,true] ++ R))) := by
      simp only [revCode, List.append_assoc]
      rfl
    have h2 := rightC_xs v a ([false,true] ++ (gap 0 ++ L)) ([false,false,true,true] ++ R)
    have heq : xs a ++ ([false,true] ++ (gap 0 ++ L)) = xs (a+1) ++ (gap 0 ++ L) := by
      rw [← List.append_assoc, xs_snoc]
    rw [heq] at h2
    have h3 : run v 8 (rc C (xs (a+1) ++ (gap 0 ++ L)) ([false,false,true,true] ++ R)) =
        some (rc B (mark ++ (xs (a+1) ++ (gap 0 ++ L))) R) := by
      simp only [xs, List.cons_append]
      rfl
    have h := chain v (chain v h1 h2) h3
    rw [show 9+2*a+8=2*(a+1)+15 by omega] at h
    simpa only [gap, ← List.append_assoc, xs_add, show a+1+1=a+2 by omega] using h

theorem right_gaps (v : Variant) (gs : List Nat) (L R : List Bool) :
    run v (rightCost gs) (rc B (mark ++ L) (revCodes gs ++ R)) =
      some (rc B (mark ++ (gaps gs ++ L)) R) := by
  induction gs generalizing R with
  | nil => rfl
  | cons a gs ih =>
    have h1 := ih (revCode a ++ R)
    have h2 := right_gap v a (gaps gs ++ L) R
    simpa only [rightCost, gaps, revCodes, List.append_assoc, Nat.add_comm (2*a+15) (rightCost gs)] using chain v h1 h2

def sectionCfg (gs : List Nat) (k : Nat) : Cfg :=
  rc B ([true,true] ++ gaps gs ++ xs k) []

def cost (gs : List Nat) (k : Nat) : Nat :=
  3 + leftCost gs + (2*k+4) + (2*k+7) + rightCost gs + 11

/-- Exact ordinary-step return, simultaneously for H171/H262/H289.
    No E0 transition and no undefined F1 is used by this entire sweep. -/
theorem regular_return (v : Variant) (gs : List Nat) (k : Nat) :
    run v (cost gs k) (sectionCfg gs (k+1)) = some (sectionCfg (1::gs) k) := by
  have h1 : run v 3 (sectionCfg gs (k+1)) =
      some (lc D (gaps gs ++ xs (k+1)) finish) := by rfl
  have h2 := left_gaps v gs (xs (k+1)) finish
  have h3 := left_tail v k (revCodes gs ++ finish)
  have h4 := right_tail v k (revCodes gs ++ finish)
  have h5 := right_gaps v gs (xs k) finish
  have h6 : run v 11 (rc B (mark ++ (gaps gs ++ xs k)) finish) =
      some (sectionCfg (1::gs) k) := by
    simp only [sectionCfg, gaps, gap, xs, List.append_assoc]
    rfl
  exact chain v (chain v (chain v (chain v (chain v h1 h2) h3) h4) h5) h6

def epochCost (gs : List Nat) : Nat → Nat
  | 0 => 0
  | k+1 => cost gs k + epochCost (1::gs) k

/-- Consume an arbitrary trailing X run in one exact counted epoch. -/
theorem regular_epoch (v : Variant) (gs : List Nat) (k : Nat) :
    run v (epochCost gs k) (sectionCfg gs k) =
      some (sectionCfg (List.replicate k 1 ++ gs) 0) := by
  induction k generalizing gs with
  | zero => rfl
  | succ k ih =>
    have h := chain v (regular_return v gs k) (ih (1::gs))
    have hr : ∀ (n : Nat), List.replicate n 1 ++ (1::gs) = List.replicate (n+1) 1 ++ gs := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]
    rw [hr] at h
    exact h


/-- Literal tables of H260, H280 and H465, respectively. -/
def mirrorTable (v : Variant) : Q → Bool → Option (Bool × Bool × Q)
  | A, false => some (true,true,B)
  | A, true => some (false,true,D)
  | B, false => some (true,false,C)
  | B, true => some (false,true,A)
  | C, false => some (true,false,A)
  | C, true => some (false,false,B)
  | D, false => some (true,true,E)
  | D, true => some (false,false,C)
  | E, false => some (match v with
    | .RA => (true,false,C)
    | .LB => (true,true,A)
    | .RD => (true,false,D))
  | E, true => some (true,true,F)
  | F, false => some (false,true,B)
  | F, true => none

def perm : Q → Q
  | A => C
  | B => A
  | C => B
  | D => D
  | E => E
  | F => F

def mirrorCfg (c : Cfg) : Cfg :=
  ⟨perm c.q,c.r,c.s,c.l⟩

theorem mirror_step (v : Variant) (c : Cfg) :
    stepWith (mirrorTable v) (mirrorCfg c) =
      (step v c).map mirrorCfg := by
  rcases c with ⟨q,l,s,r⟩
  cases v <;> cases q <;> cases s <;> rfl

theorem mirror_run (v : Variant) (n : Nat) (c : Cfg) :
    iter (stepWith (mirrorTable v)) n (mirrorCfg c) =
      (run v n c).map mirrorCfg := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    change iter (stepWith (mirrorTable v)) (n+1) (mirrorCfg c) =
      (iter (step v) (n+1) c).map mirrorCfg
    simp only [iter, mirror_step]
    cases h : step v c with
    | none => rfl
    | some c' => exact ih c'

def blank (q : Q) : Cfg := ⟨q,[],false,[]⟩

theorem seed_A (v : Variant) :
    run v 10 (blank A) = some (sectionCfg [] 2) := by rfl

theorem seed_B (v : Variant) :
    run v 5 (blank B) = some (sectionCfg [] 1) := by rfl

/-- All six literal machines reduce to three dynamics, with the original
    and mirrored blank starts transported to different sections. -/
theorem mirror_seed (v : Variant) :
    iter (stepWith (mirrorTable v)) 5 (blank A) =
      some (mirrorCfg (sectionCfg [] 1)) := by
  have h := mirror_run v 5 (blank B)
  rw [seed_B] at h
  exact h

theorem regular_mirror (v : Variant) (gs : List Nat) (k : Nat) :
    iter (stepWith (mirrorTable v)) (epochCost gs k) (mirrorCfg (sectionCfg gs k)) =
      some (mirrorCfg (sectionCfg (List.replicate k 1 ++ gs) 0)) := by
  rw [mirror_run, regular_epoch]
  rfl

theorem cost_cons (a : Nat) (gs : List Nat) (k : Nat) :
    cost (a::gs) k = cost gs k + (4*a+20) := by
  simp only [cost, leftCost, rightCost]
  omega

theorem cost_tick (gs : List Nat) (k : Nat) :
    cost (1::gs) k = cost gs (k+1) + 20 := by
  simp only [cost, leftCost, rightCost]
  omega

/-- Triangular number, used without division in the checked cost formula. -/
def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + n

theorem epochCost_succ (gs : List Nat) (k : Nat) :
    epochCost gs (k+1) = (k+1) * cost gs k + 20 * tri (k+1) := by
  induction k generalizing gs with
  | zero => simp [epochCost, tri]
  | succ k ih =>
    change cost gs (k+1) + epochCost (1::gs) (k+1) = (k+2)*cost gs (k+1) + 20*tri (k+2)
    rw [ih (1::gs), cost_tick]
    simp only [tri, Nat.mul_add, Nat.succ_mul]
    omega

#print axioms mirror_step
#print axioms mirror_run
#print axioms seed_A
#print axioms seed_B
#print axioms mirror_seed
#print axioms regular_mirror
#print axioms epochCost_succ

#print axioms regular_return
#print axioms regular_epoch
end BB6.Agent43.PairedGapSweep
