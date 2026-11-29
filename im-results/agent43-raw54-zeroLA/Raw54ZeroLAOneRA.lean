import FARCheck
import WeightedTNF
import RootShift

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent43Raw54ZeroLAOneRA
open BB6Coverage

/-- The two exact one-hole tables in the E1=0LA, E0=1RA residual. -/
inductive V | va | vb

def p : V → PartialMachine
  | .va => FAR.fromCodes [7,0,11,17,13,21,14,16,3,0,24,3]
  | .vb => FAR.fromCodes [7,0,11,17,13,23,14,16,3,0,24,4]

structure O where
  q : Fin 6
  l : List Bool
  r : List Bool
  deriving DecidableEq

abbrev A (l r : List Bool) : O := ⟨0,l,r⟩

def move (w : O) (t : Move) : O :=
  if t.right then ⟨t.next,t.write::w.l,w.r.tail⟩
  else ⟨t.next,w.l.tail,w.l.headD false::t.write::w.r.tail⟩

def step (v : V) (w : O) : Option O :=
  match p v (w.q,w.r.headD false) with
  | some (some t) => some (move w t)
  | _ => none

def runO (v : V) : Nat → O → Option O
  | 0,w => some w
  | n+1,w => (step v w).bind (runO v n)

theorem joinO (v : V) (n m : Nat) (a b c : O)
    (h : runO v n a = some b) (j : runO v m b = some c) :
    runO v (n+m) a = some c := by
  induction n generalizing a with
  | zero => simp [runO] at h; subst b; simpa only [Nat.zero_add] using j
  | succ n ih =>
    rw [show n+1+m=n+m+1 by omega,runO]
    cases e : step v a with
    | none => simp [runO,e] at h
    | some a' => simp [runO,e] at h ⊢; exact ih a' h

def Match (w : O) (c : Config) : Prop :=
  c.state=w.q ∧ FAR.Represents c w.l w.r

theorem step_sound (v : V) (m : Machine) (hm : compatible (p v) m)
    (a b : O) (c : Config) (h : Match a c) (e : step v a = some b) :
    ∃ d, rawStep m c=some d ∧ Match b d := by
  unfold step at e
  cases hp : p v (a.q,a.r.headD false) with
  | none => simp only [hp] at e; contradiction
  | some tr =>
    cases tr with
    | none => simp only [hp] at e; contradiction
    | some t =>
      have hs : readSlot c = (a.q,a.r.headD false) := by
        exact Prod.ext h.1 (FAR.rep_read h.2)
      have ht := hm _ _ hp
      refine ⟨applyMove c t,by rw [rawStep,hs,ht]; rfl,?_⟩
      simp only [hp,Option.some.injEq] at e
      subst b
      cases he : t.right with
      | false =>
        exact ⟨by simp [move,he,applyMove],
          by simpa [move,he] using FAR.rep_left h.2 t he⟩
      | true =>
        exact ⟨by simp [move,he,applyMove],
          by simpa [move,he] using FAR.rep_right h.2 t he⟩

theorem run_sound (v : V) (m : Machine) (hm : compatible (p v) m)
    (n : Nat) (a b : O) (c : Config) (h : Match a c)
    (e : runO v n a = some b) :
    ∃ d, run m n c=some d ∧ Match b d := by
  induction n generalizing a c with
  | zero => simp [runO] at e; subst b; exact ⟨c,rfl,h⟩
  | succ n ih =>
    cases hs : step v a with
    | none => simp [runO,hs] at e
    | some a' =>
      obtain ⟨d,hd,hm'⟩ := step_sound v m hm a a' c h hs
      obtain ⟨f,hf,hf'⟩ := ih a' d hm' (by simpa [runO,hs] using e)
      refine ⟨f,?_,hf'⟩
      rw [show n+1=1+n by omega,run_append]
      simpa [run,hd] using hf

def Reach (v : V) (a b : O) : Prop :=
  ∀ m, compatible (p v) m → ∀ c, Match a c →
    ∃ n d, 0<n ∧ run m n c=some d ∧ Match b d

theorem exact_reach {v : V} {n : Nat} {a b : O}
    (h : 0<n) (e : runO v n a=some b) : Reach v a b := by
  intro m hm c hc
  obtain ⟨d,hd,hd'⟩ := run_sound v m hm n a b c hc e
  exact ⟨n,d,h,hd,hd'⟩

theorem Reach.trans {v : V} {a b c : O}
    (h : Reach v a b) (j : Reach v b c) : Reach v a c := by
  intro m hm x hx
  obtain ⟨n,y,hn,hy,hy'⟩ := h m hm x hx
  obtain ⟨k,z,hk,hz,hz'⟩ := j m hm y hy'
  refine ⟨n+k,z,by omega,?_,hz'⟩
  rw [run_append,hy]
  exact hz

abbrev z : Bool := false
abbrev o : Bool := true

/-- Each gap g denotes g zeros followed by a pair 11. -/
def gapWord : List Nat → List Bool
  | [] => []
  | g::gs => List.replicate g z ++ [o,o] ++ gapWord gs

def addFirst (d : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => (x+d)::xs

def decFirst : List Nat → List Nat
  | [] => []
  | x::xs => (x-1)::xs

/-- Counter code observed in the A/empty-left return configurations.
    This is a candidate universal encoding; its TM invariance is not yet proved. -/
def E (n : Nat) : List Nat :=
  if n=0 then [] else
    let q := n / 4
    match n % 4 with
    | 0 => addFirst 6 (E q)
    | 1 => 1 :: addFirst 3 (E q)
    | 2 => 3 :: 0 :: decFirst (E q)
    | _ => 1 :: 0 :: 0 :: decFirst (E q)
termination_by n
decreasing_by all_goals omega

def RA (n : Nat) : Nat :=
  match n % 4 with
  | 0 => 0
  | 1 => 14
  | 2 => 0
  | 3 => 20 + RA (n / 4)
  | _ => 0
termination_by n
decreasing_by all_goals omega

def RB (n : Nat) : Nat :=
  match n % 4 with
  | 0 => 0
  | 1 => 16
  | 2 => 0
  | 3 => 22 + RB (n / 4)
  | _ => 0
termination_by n
decreasing_by all_goals omega

def cfg (gs : List Nat) : O := A [] (gapWord gs)

def P (n : Nat) : O :=
  cfg ([3,3] ++ List.replicate n 2 ++ [0] ++ E n)

def I (n : Nat) : O :=
  cfg ([7] ++ List.replicate n 2 ++ addFirst 4 (E (n+1)))

def Q (n : Nat) : O :=
  cfg ([3,3] ++ List.replicate n 2 ++ addFirst 4 (E (n+1)))

def J (n : Nat) : O :=
  cfg ([7] ++ List.replicate (n+1) 2 ++ [0] ++ E (n+1))

/-- Common D-phase boundary: the head is on a 1 in state D, with the
    counter suffix E(n) to its right and n repeated 1110 blocks to its left. -/
def leftD (n : Nat) : List Bool :=
  [z] ++ List.replicate 5 o ++ [z] ++
    (List.replicate n ([o,o,o,z] : List Bool)).flatten ++
    List.replicate 4 o

def D (n : Nat) : O := ⟨3, leftD n, o :: gapWord (E n)⟩

/-- Common B0 boundary after the recursive carry routine. -/
def leftC (n : Nat) : List Bool :=
  List.replicate 4 o ++
    (List.replicate (n-1) ([z,o,o,o] : List Bool)).flatten ++ [o]

def C (n : Nat) : O :=
  ⟨1, leftC n, z :: gapWord ([4] ++ addFirst 4 (E (n+1)))⟩

def piCostA (n : Nat) : Nat := 14*n+43+RA n
def piCostB (n : Nat) : Nat := 16*n+45+RB n
def qpCostA (n : Nat) : Nat := 14*n+48
def qpCostB (n : Nat) : Nat := 16*n+50

/-- The common 41-step seed from blank to P(0). -/
theorem seedA : runO .va 41 (A [] []) = some (P 0) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem seedB : runO .vb 41 (A [] []) = some (P 0) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]

/-- Exact finite macro checks. These are not yet the quantified induction. -/
theorem p0A : runO .va 43 (P 0) = some (I 0) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem i0A : runO .va 7 (I 0) = some (Q 0) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem q0A : runO .va 48 (Q 0) = some (P 1) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem p0B : runO .vb 45 (P 0) = some (I 0) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem i0B : runO .vb 7 (I 0) = some (Q 0) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem q0B : runO .vb 50 (Q 0) = some (P 1) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]

theorem p1A : runO .va 71 (P 1) = some (I 1) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem i1A : runO .va 7 (I 1) = some (Q 1) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem q1A : runO .va 62 (Q 1) = some (P 2) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem p1B : runO .vb 77 (P 1) = some (I 1) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem i1B : runO .vb 7 (I 1) = some (Q 1) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem q1B : runO .vb 66 (Q 1) = some (P 2) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]

/-- The second sweep factors through J(n), followed by a fixed seven-step
    prefix rewrite back to the P family. -/
theorem q0jA : runO .va 41 (Q 0) = some (J 0) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem j0pA : runO .va 7 (J 0) = some (P 1) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem q1jA : runO .va 55 (Q 1) = some (J 1) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem j1pA : runO .va 7 (J 1) = some (P 2) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem q0jB : runO .vb 43 (Q 0) = some (J 0) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem j0pB : runO .vb 7 (J 0) = some (P 1) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem q1jB : runO .vb 59 (Q 1) = some (J 1) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem j1pB : runO .vb 7 (J 1) = some (P 2) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]

/-- The P-to-D prefix is shared structurally; B has a two-step-per-block
    longer entry sweep. -/
theorem p1dA : runO .va 21 (P 1) = some (D 1) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem p2dA : runO .va 25 (P 2) = some (D 2) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem p3dA : runO .va 29 (P 3) = some (D 3) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem p1dB : runO .vb 25 (P 1) = some (D 1) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem p2dB : runO .vb 31 (P 2) = some (D 2) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem p3dB : runO .vb 37 (P 3) = some (D 3) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]

/-- The remaining D-to-I counter routine has the same linear part for both
    tables; only the recursive carry constant differs. -/
theorem d1iA : runO .va 50 (D 1) = some (I 1) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem d2iA : runO .va 46 (D 2) = some (I 2) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem d3iA : runO .va 76 (D 3) = some (I 3) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem d1iB : runO .vb 52 (D 1) = some (I 1) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem d2iB : runO .vb 46 (D 2) = some (I 2) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem d3iB : runO .vb 78 (D 3) = some (I 3) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]

/-- The counter/carry subroutine ends at the common C(n) boundary; the
    following 10-step unwind is independent of the table variant. -/
theorem d1cA : runO .va 40 (D 1) = some (C 1) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem d2cA : runO .va 26 (D 2) = some (C 2) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem d3cA : runO .va 46 (D 3) = some (C 3) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem d1cB : runO .vb 42 (D 1) = some (C 1) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem d2cB : runO .vb 26 (D 2) = some (C 2) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem d3cB : runO .vb 48 (D 3) = some (C 3) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]

theorem c1iA : runO .va 10 (C 1) = some (I 1) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem c2iA : runO .va 20 (C 2) = some (I 2) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem c3iA : runO .va 30 (C 3) = some (I 3) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem c1iB : runO .vb 10 (C 1) = some (I 1) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem c2iB : runO .vb 20 (C 2) = some (I 2) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]
theorem c3iB : runO .vb 30 (C 3) = some (I 3) := by simp [runO, step, move, p, FAR.fromCodes, P, I, Q, J, cfg, gapWord, E, addFirst, D, leftD, C, leftC]


/-! ## Universal linear phases

The D-boundary's unary block sweeps and the C-boundary's return sweep are
proved for arbitrary repetition counts and arbitrary untouched tape tails.
Only the D-to-C counter carry remains non-linear.
-/

def rep (P : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => P ++ rep P n

theorem rep_snoc (P : List Bool) (n : Nat) :
    rep P n ++ P = P ++ rep P n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp [rep, List.append_assoc, ih]

theorem rep_eq_flatten (P : List Bool) (n : Nat) :
    rep P n = (List.replicate n P).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rep, List.replicate_succ, ih]

theorem gapWord_append (xs ys : List Nat) :
    gapWord (xs ++ ys) = gapWord xs ++ gapWord ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [gapWord, ih, List.append_assoc]

theorem gapWord_rep2 (n : Nat) :
    gapWord (List.replicate n 2) = rep [z,z,o,o] n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gapWord, rep, List.replicate_succ, ih, List.append_assoc]

theorem sweepL (v : V) (q : Fin 6) (lp rp I O : List Bool) (k : Nat)
    (one : ∀ L R, runO v k ⟨q,lp++I++L,rp++R⟩ =
      some ⟨q,lp++L,rp++O++R⟩)
    (n : Nat) (L R : List Bool) :
    runO v (k*n) ⟨q,lp++rep I n++L,rp++R⟩ =
      some ⟨q,lp++L,rp++rep O n++R⟩ := by
  induction n generalizing R with
  | zero => simp [rep,runO]
  | succ n ih =>
    have h1 := one (rep I n++L) R
    have h2 := ih (O++R)
    have h1' : runO v k ⟨q,lp++rep I (n+1)++L,rp++R⟩ =
        some ⟨q,lp++rep I n++L,rp++(O++R)⟩ := by
      simpa [rep,List.append_assoc] using h1
    have H := joinO v k (k*n) _ _ _ h1' h2
    rw [Nat.mul_succ,Nat.add_comm (k*n) k]
    simpa [rep,List.append_assoc,rep_snoc] using H

theorem sweepR (v : V) (q : Fin 6) (lp rp I O : List Bool) (k : Nat)
    (one : ∀ L R, runO v k ⟨q,lp++L,rp++I++R⟩ =
      some ⟨q,lp++O++L,rp++R⟩)
    (n : Nat) (L R : List Bool) :
    runO v (k*n) ⟨q,lp++L,rp++rep I n++R⟩ =
      some ⟨q,lp++rep O n++L,rp++R⟩ := by
  induction n generalizing L with
  | zero => simp [rep,runO]
  | succ n ih =>
    have h1 := one L (rep I n++R)
    have h2 := ih (O++L)
    have h1' : runO v k ⟨q,lp++L,rp++rep I (n+1)++R⟩ =
        some ⟨q,lp++(O++L),rp++rep I n++R⟩ := by
      simpa [rep,List.append_assoc] using h1
    have H := joinO v k (k*n) _ _ _ h1' h2
    rw [Nat.mul_succ,Nat.add_comm (k*n) k]
    simpa [rep,List.append_assoc,rep_snoc] using H

def stageA (n : Nat) : O :=
  ⟨2, [o,o,o,z]++[o,o,o,z]++List.replicate 4 o,
    [o,o]++rep [z,z,o,o] n++[o,o]++gapWord (E (n+1))⟩

def stageB (n : Nat) : O :=
  ⟨0, [o,z]++[o,o,o,z]++List.replicate 4 o,
    [z,z,o,o]++rep [z,z,o,o] n++[o,o]++gapWord (E (n+1))⟩

def midA (n : Nat) : O :=
  ⟨2, rep [o,o,o,z] n++[o,o,o,z]++[o,o,o,z]++List.replicate 4 o,
    [o,o,o,o]++gapWord (E (n+1))⟩

def midB (n : Nat) : O :=
  ⟨0, [o,z]++rep [o,o,o,z] n++[o,o,o,z]++List.replicate 4 o,
    [z,z,o,o,o,o]++gapWord (E (n+1))⟩

theorem p_prefixA (n : Nat) :
    runO .va 14 (P (n+1)) = some (stageA n) := by
  simp [runO,step,move,p,FAR.fromCodes,P,cfg,gapWord,gapWord_append,
    gapWord_rep2,stageA,List.replicate_succ,List.append_assoc]

theorem p_prefixB (n : Nat) :
    runO .vb 14 (P (n+1)) = some (stageB n) := by
  simp [runO,step,move,p,FAR.fromCodes,P,cfg,gapWord,gapWord_append,
    gapWord_rep2,stageB,List.replicate_succ,List.append_assoc]

theorem p_blockA (L R : List Bool) :
    runO .va 4 ⟨2,L,[o,o,z,z,o,o]++R⟩ =
      some ⟨2,[o,o,o,z]++L,[o,o]++R⟩ := by rfl

theorem p_blockB (L R : List Bool) :
    runO .vb 6 ⟨0,[o,z]++L,[z,z,o,o,z,z,o,o]++R⟩ =
      some ⟨0,[o,z]++[o,o,o,z]++L,[z,z,o,o]++R⟩ := by rfl

theorem p_suffixA (L R : List Bool) :
    runO .va 7 ⟨2,[o,o,o,z]++L,[o,o,o,o]++R⟩ =
      some ⟨3,[z]++List.replicate 5 o++[z]++L,[o]++R⟩ := by rfl

theorem p_suffixB (L R : List Bool) :
    runO .vb 11 ⟨0,[o,z]++L,[z,z,o,o,o,o]++R⟩ =
      some ⟨3,[z]++List.replicate 5 o++[z]++L,[o]++R⟩ := by rfl

theorem p_to_dA (n : Nat) :
    runO .va (4*n+21) (P (n+1)) = some (D (n+1)) := by
  have hp := p_prefixA n
  have hs := sweepR .va 2 [] [o,o] [z,z,o,o] [o,o,o,z] 4 p_blockA n
    ([o,o,o,z]++[o,o,o,z]++List.replicate 4 o)
    ([o,o]++gapWord (E (n+1)))
  have hs' : runO .va (4*n) (stageA n) = some (midA n) := by
    simpa [stageA,midA,List.append_assoc] using hs
  have hm : midA n =
      ⟨2,[o,o,o,z]++(rep [o,o,o,z] n++[o,o,o,z]++List.replicate 4 o),
        [o,o,o,o]++gapWord (E (n+1))⟩ := by
    simp [midA,rep_snoc,List.append_assoc]
  have hf : runO .va 7 (midA n) = some (D (n+1)) := by
    rw [hm]
    simpa [D,leftD,rep_eq_flatten,rep_snoc,List.append_assoc] using
      (p_suffixA (rep [o,o,o,z] n++[o,o,o,z]++List.replicate 4 o)
        (gapWord (E (n+1))))
  have h := joinO .va 14 (4*n) (P (n+1)) (stageA n) (midA n) hp hs'
  have h' := joinO .va (14+4*n) 7 (P (n+1)) (midA n) (D (n+1)) h hf
  have ht : 14+4*n+7 = 4*n+21 := by omega
  rw [ht] at h'
  exact h'

theorem p_to_dB (n : Nat) :
    runO .vb (6*n+25) (P (n+1)) = some (D (n+1)) := by
  have hp := p_prefixB n
  have hs := sweepR .vb 0 [o,z] [z,z,o,o] [z,z,o,o] [o,o,o,z] 6 p_blockB n
    ([o,o,o,z]++List.replicate 4 o)
    ([o,o]++gapWord (E (n+1)))
  have hs' : runO .vb (6*n) (stageB n) = some (midB n) := by
    simpa [stageB,midB,List.append_assoc] using hs
  have hf : runO .vb 11 (midB n) = some (D (n+1)) := by
    simpa [D,leftD,rep_eq_flatten,rep_snoc,List.append_assoc,midB] using
      (p_suffixB (rep [o,o,o,z] n++[o,o,o,z]++List.replicate 4 o)
        (gapWord (E (n+1))))
  have h := joinO .vb 14 (6*n) (P (n+1)) (stageB n) (midB n) hp hs'
  have h' := joinO .vb (14+6*n) 11 (P (n+1)) (midB n) (D (n+1)) h hf
  have ht : 14+6*n+11 = 6*n+25 := by omega
  rw [ht] at h'
  exact h'

theorem c_blockA (L R : List Bool) :
    runO .va 10 ⟨1,[o,o,o,o]++[z,o,o,o]++L,[z,z,z,z,z,o,o]++R⟩ =
      some ⟨1,[o,o,o,o]++L,[z,z,z,z,z,o,o]++[z,z,o,o]++R⟩ := by rfl

theorem c_blockB (L R : List Bool) :
    runO .vb 10 ⟨1,[o,o,o,o]++[z,o,o,o]++L,[z,z,z,z,z,o,o]++R⟩ =
      some ⟨1,[o,o,o,o]++L,[z,z,z,z,z,o,o]++[z,z,o,o]++R⟩ := by rfl

theorem c_baseA (R : List Bool) :
    runO .va 10 ⟨1,List.replicate 5 o,[z,z,z,z,z,o,o]++R⟩ =
      some ⟨0,[],[z,z,z,z,z,z,z,o,o,z,z]++R⟩ := by rfl

theorem c_baseB (R : List Bool) :
    runO .vb 10 ⟨1,List.replicate 5 o,[z,z,z,z,z,o,o]++R⟩ =
      some ⟨0,[],[z,z,z,z,z,z,z,o,o,z,z]++R⟩ := by rfl

def cMid (n : Nat) : O :=
  ⟨1,List.replicate 5 o,
    [z,z,z,z,z,o,o]++rep [z,z,o,o] n++gapWord (addFirst 4 (E (n+2)))⟩

theorem c_to_i (v : V)
    (one : ∀ L R, runO v 10
      ⟨1,[o,o,o,o]++[z,o,o,o]++L,[z,z,z,z,z,o,o]++R⟩ =
        some ⟨1,[o,o,o,o]++L,[z,z,z,z,z,o,o]++[z,z,o,o]++R⟩)
    (base : ∀ R, runO v 10
      ⟨1,List.replicate 5 o,[z,z,z,z,z,o,o]++R⟩ =
        some ⟨0,[],[z,z,z,z,z,z,z,o,o,z,z]++R⟩)
    (n : Nat) :
    runO v (10*(n+1)) (C (n+1)) = some (I (n+1)) := by
  have hs := sweepL v 1 [o,o,o,o] [z,z,z,z,z,o,o] [z,o,o,o] [z,z,o,o] 10
    one n [o] (gapWord (addFirst 4 (E (n+2))))
  have hs' : runO v (10*n) (C (n+1)) = some (cMid n) := by
    simpa [C,leftC,cMid,rep_eq_flatten,gapWord_append,gapWord,List.append_assoc] using hs
  have hb := base (rep [z,z,o,o] n++gapWord (addFirst 4 (E (n+2))))
  have h := joinO v (10*n) 10 (C (n+1)) (cMid n) (I (n+1)) hs' hb
  have ht : 10*n+10 = 10*(n+1) := by omega
  rw [ht] at h
  simpa [I,cfg,gapWord_append,gapWord_rep2,rep,List.append_assoc] using h

theorem c_to_iA (n : Nat) : runO .va (10*(n+1)) (C (n+1)) = some (I (n+1)) :=
  c_to_i .va c_blockA c_baseA n

theorem c_to_iB (n : Nat) : runO .vb (10*(n+1)) (C (n+1)) = some (I (n+1)) :=
  c_to_i .vb c_blockB c_baseB n


#print axioms seedA
#print axioms seedB
#print axioms p0A
#print axioms q0A
#print axioms p1A
#print axioms q1A
#print axioms p_to_dA
#print axioms p_to_dB
#print axioms c_to_iA
#print axioms c_to_iB
end BB6.Agent43Raw54ZeroLAOneRA
