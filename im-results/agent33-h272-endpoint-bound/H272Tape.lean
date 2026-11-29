import Std
set_option maxHeartbeats 2000000
namespace H272Tape

abbrev Side := Nat → Bool
def blankSide : Side := fun _ => false
def cons (b : Bool) (s : Side) : Side := fun n => match n with | 0 => b | k+1 => s k
def tail (s : Side) : Side := fun n => s (n+1)
@[simp] theorem cons_head (b : Bool) (s : Side) : cons b s 0 = b := rfl
@[simp] theorem cons_tail (b : Bool) (s : Side) : tail (cons b s) = s := rfl
@[simp] theorem blank_head : blankSide 0 = false := rfl
@[simp] theorem blank_tail : tail blankSide = blankSide := rfl
@[simp] theorem blank_cons : cons false blankSide = blankSide := by funext n; cases n <;> rfl
@[simp] theorem cons_head_tail (s : Side) : cons (s 0) (tail s) = s := by funext n; cases n <;> rfl

def push : List Bool → Side → Side
  | [], s => s
  | b::bs, s => cons b (push bs s)
infixr:65 " ▷ " => push

def rep (w : List Bool) : Nat → Side → Side
  | 0, s => s
  | n+1, s => w ▷ rep w n s

@[simp] theorem push_nil (s : Side) : [] ▷ s = s := rfl
@[simp] theorem push_cons (x : Bool) (w : List Bool) (s : Side) : (x::w) ▷ s = cons x (w ▷ s) := rfl
@[simp] theorem rep_zero (w : List Bool) (s : Side) : rep w 0 s = s := rfl
@[simp] theorem rep_succ (w : List Bool) (n : Nat) (s : Side) : rep w (n+1) s = w ▷ rep w n s := rfl

theorem rep_add (w : List Bool) (n m : Nat) (s : Side) : rep w (n+m) s = rep w n (rep w m s) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add,rep_succ,rep_succ,ih]

theorem rep_push_comm (w : List Bool) (n : Nat) (s : Side) : rep w n (w ▷ s) = w ▷ rep w n s := by
  have h := rep_add w n 1 s
  simpa using h.symm

def ones := rep [true]
def p11 := rep [true,true]
def p10 := rep [true,false]
def p01 := rep [false,true]
def p1110 := rep [true,true,true,false]

theorem ones_two (k : Nat) (s : Side) : ones (2*k) s = p11 k s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 2*(k+1) = 2*k+1+1 := by omega
    simp [ones,p11] at ih
    simp [ones,p11,h,ih]

theorem rotate (k : Nat) (s : Side) : p01 k (cons false s) = cons false (p10 k s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [p01,p10] at ih
    simp [p01,p10,ih]

inductive Q where | A | B | C | D | E | F
  deriving DecidableEq, Repr
open Q
structure Cfg where
  q : Q
  l : Side
  r : Side

def R (q : Q) (l r : Side) : Cfg := ⟨q,l,r⟩
def L (q : Q) (l r : Side) : Cfg := ⟨q,tail l,cons (l 0) r⟩
def right (q : Q) (w : Bool) (c : Cfg) : Cfg := R q (cons w c.l) (tail c.r)
def left (q : Q) (w : Bool) (c : Cfg) : Cfg := L q c.l (cons w (tail c.r))
def step (c : Cfg) : Option Cfg :=
  match c.q, c.r 0 with
  | A,false => some (right B true c)
  | A,true => some (left F false c)
  | B,false => some (right C true c)
  | B,true => some (right A true c)
  | C,false => some (right D false c)
  | C,true => some (right B false c)
  | D,false => some (left E true c)
  | D,true => none
  | E,false => some (left A false c)
  | E,true => some (left E true c)
  | F,false => some (right D true c)
  | F,true => some (left A true c)

def run : Nat → Cfg → Option Cfg
  | 0,c => some c
  | n+1,c => (step c).bind (run n)
def Runs (n : Nat) (c d : Cfg) : Prop := run n c = some d

theorem run_add (n m : Nat) (c : Cfg) : run (n+m) c = (run n c).bind (run m) := by
  induction n generalizing c with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add,run,run]
    cases step c <;> simp [ih]

theorem seq {n m : Nat} {c d e : Cfg} (h : Runs n c d) (k : Runs m d e) : Runs (n+m) c e := by
  unfold Runs at *; rw [run_add,h]; exact k

theorem cost {n m : Nat} {c d : Cfg} (h : Runs n c d) (e : n = m) : Runs m c d := e ▸ h

theorem SA (k : Nat) (l r : Side) : Runs (2*k) (R A l (p01 k r)) (R A (p11 k l) r) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    have h : Runs 2 (R A l (p01 (k+1) r)) (R A (p11 1 l) (p01 k r)) := rfl
    have hh := seq h (ih (p11 1 l))
    rw [show 2*(k+1) = 2+2*k by omega]
    simpa only [p11, rep_push_comm,rep_succ,rep_zero] using hh

theorem SF (k : Nat) (l r : Side) : Runs (2*k) (L F (p11 k l) r) (L F l (p01 k r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    have h : Runs 2 (L F (p11 (k+1) l) r) (L F (p11 k l) (p01 1 r)) := rfl
    have hh := seq h (ih (p01 1 r))
    rw [show 2*(k+1) = 2+2*k by omega]
    simpa only [p01, rep_push_comm,rep_succ,rep_zero] using hh

theorem SA' (k : Nat) (l r : Side) : Runs (2*k) (L A (p11 k l) r) (L A l (p10 k r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    have h : Runs 2 (L A (p11 (k+1) l) r) (L A (p11 k l) (p10 1 r)) := rfl
    have hh := seq h (ih (p10 1 r))
    rw [show 2*(k+1) = 2+2*k by omega]
    simpa only [p10, rep_push_comm,rep_succ,rep_zero] using hh

theorem SC (k : Nat) (l r : Side) : Runs (2*k) (R C l (p10 k r)) (R C (p10 k l) r) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    have h : Runs 2 (R C l (p10 (k+1) r)) (R C (p10 1 l) (p10 k r)) := rfl
    have hh := seq h (ih (p10 1 l))
    rw [show 2*(k+1) = 2+2*k by omega]
    simpa only [p10, rep_push_comm,rep_succ,rep_zero] using hh

theorem SE (k : Nat) (l r : Side) : Runs k (L E (ones k l) r) (L E l (ones k r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    have h : Runs 1 (L E (ones (k+1) l) r) (L E (ones k l) (ones 1 r)) := rfl
    have hh := seq h (ih (ones 1 r))
    have hh' : Runs (k+1) (L E (ones (k+1) l) r) (L E l (ones k (ones 1 r))) := cost hh (by omega)
    simpa only [ones, rep_push_comm,rep_succ,rep_zero] using hh'


-- Direct steps below have fixed length, independent of the opaque side tails.
macro "prim" : tactic => `(tactic| first | rfl | simp [Runs,run,step,right,left,R,L,p11,p10,p01,ones,p1110])

theorem Ta (k : Nat) (l r : Side) :
    Runs (4*k+6) (R A (p11 k ([true,false] ▷ l)) ([true,true] ▷ r)) (R A (p11 (k+2) l) r) := by
  have h₁ : Runs 1 (R A (p11 k ([true,false] ▷ l)) ([true,true] ▷ r))
      (L F (p11 k ([true,false] ▷ l)) ([false,true] ▷ r)) := rfl
  have h₂ := SF k ([true,false] ▷ l) ([false,true] ▷ r)
  have h₃ : Runs 3 (L F ([true,false] ▷ l) (p01 k ([false,true] ▷ r)))
      (R A (p11 1 l) (p01 k ([false,true] ▷ r))) := rfl
  have h₄ := SA (k+1) (p11 1 l) r
  have h₃' : Runs 3 (L F ([true,false] ▷ l) (p01 k ([false,true] ▷ r)))
      (R A (p11 1 l) (p01 (k+1) r)) := by
    simpa only [p01,rep_succ,rep_push_comm] using h₃
  have h₄' : Runs (2*(k+1)) (R A (p11 1 l) (p01 (k+1) r)) (R A (p11 (k+2) l) r) := by
    simpa only [p11, ← rep_add, Nat.add_assoc] using h₄
  exact cost (seq (seq (seq h₁ h₂) h₃') h₄') (by omega)

theorem Tb (k : Nat) (l r : Side) :
    Runs (4*k+4) (R A (p11 k ([true,false] ▷ l)) ([true,false] ▷ r)) (R A (p11 (k+1) l) ([false,false] ▷ r)) := by
  have h₁ : Runs 1 (R A (p11 k ([true,false] ▷ l)) ([true,false] ▷ r))
      (L F (p11 k ([true,false] ▷ l)) ([false,false] ▷ r)) := rfl
  have h₂ := SF k ([true,false] ▷ l) ([false,false] ▷ r)
  have h₃ : Runs 3 (L F ([true,false] ▷ l) (p01 k ([false,false] ▷ r)))
      (R A (p11 1 l) (p01 k ([false,false] ▷ r))) := rfl
  have h₄ := SA k (p11 1 l) ([false,false] ▷ r)
  have h₄' : Runs (2*k) (R A (p11 1 l) (p01 k ([false,false] ▷ r))) (R A (p11 (k+1) l) ([false,false] ▷ r)) := by
    simpa only [p11, ← rep_add] using h₄
  exact cost (seq (seq (seq h₁ h₂) h₃) h₄') (by omega)

theorem Tb' (l r : Side) : Runs 2 (R A (p10 1 l) ([true,false] ▷ r)) (R A l ([false,true,false,false] ▷ r)) := rfl

def L6 : Side := ones 6 blankSide
def LL (j k : Nat) : Side := p11 k (p10 j L6)

theorem L1 (n : Nat) (r : Side) : Runs (4*n+19)
    (R A (p11 (n+1) blankSide) ([true,true,true] ▷ r))
    (R A (LL (n+1) 0) r) := by
  have h₁ : Runs 1 (R A (p11 (n+1) blankSide) ([true,true,true] ▷ r))
    (L F (p11 (n+1) blankSide) ([false,true,true] ▷ r)) := rfl
  have h₂ := SF (n+1) blankSide ([false,true,true] ▷ r)
  have h₃ : Runs 12 (L F blankSide (p01 (n+1) ([false,true,true] ▷ r)))
      (R A (ones 4 blankSide) (cons false (p01 n ([false,true,true] ▷ r)))) := by prim
  have h₄ : Runs 2 (R A (ones 4 blankSide) (cons false (p01 n ([false,true,true] ▷ r))))
      (R C L6 (p10 n ([true,true] ▷ r))) := by
    rw [show [false,true,true] ▷ r = cons false ([true,true] ▷ r) from rfl,rotate]
    rfl
  have h₅ := SC n L6 ([true,true] ▷ r)
  have h₆ : Runs 2 (R C (p10 n L6) ([true,true] ▷ r)) (R A (LL (n+1) 0) r) := rfl
  exact cost (seq (seq (seq (seq (seq h₁ h₂) h₃) h₄) h₅) h₆) (by omega)

theorem Drain (t k j : Nat) (l r : Side) : Runs (4*k*t+4*t*t+2*t)
    (R A (p11 k (p10 (j+t) l)) (p11 t r))
    (R A (p11 (k+2*t) (p10 j l)) r) := by
  induction t generalizing k with
  | zero => simp [Runs,run,p11]
  | succ t ih =>
    have h₁ := Ta k (p10 (j+t) l) (p11 t r)
    have h₁' : Runs (4*k+6) (R A (p11 k (p10 (j+(t+1)) l)) (p11 (t+1) r))
        (R A (p11 (k+2) (p10 (j+t) l)) (p11 t r)) := by
      rw [show j+(t+1)=j+t+1 by omega]
      exact h₁
    have h₂ := ih (k+2)
    have hh := seq h₁' h₂
    rw [show k+2*(t+1) = k+2+2*t by omega]
    exact cost hh (by grind)

theorem Z1 (l r : Side) : Runs 8 (R A l ([false,true,false,false,true,true,true,false] ▷ r))
    (R A (p11 2 l) ([false,true,false,false] ▷ r)) := rfl

theorem Zk (k : Nat) (l r : Side) : Runs (8*k)
    (R A l ([false,true,false,false] ▷ p1110 k r))
    (R A (p11 (2*k) l) ([false,true,false,false] ▷ r)) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    have h₁ : Runs 8 (R A l ([false,true,false,false] ▷ p1110 (k+1) r))
        (R A (p11 2 l) ([false,true,false,false] ▷ p1110 k r)) := rfl
    have h₂ := ih (p11 2 l)
    have hh := seq h₁ h₂
    rw [show 8*(k+1) = 8+8*k by omega, show 2*(k+1) = 2*k+2 by omega]
    simpa only [p11, ← rep_add] using hh

theorem Zs (l r : Side) : Runs 12 (R A l ([false,true,false,false,true,true,true,true] ▷ r))
    (R A (p11 4 l) r) := by
  have h₁ : Runs 6 (R A l ([false,true,false,false,true,true,true,true] ▷ r))
      (R A ([true,false,true,true,true,true] ▷ l) ([true,true] ▷ r)) := rfl
  have h₂ := Ta 0 (p11 2 l) r
  exact seq h₁ h₂

def R0 : Side := [false,true] ▷ blankSide

theorem End1 (l : Side) : Runs 9 (R A l ([false,false,true] ▷ blankSide))
    (R D ([true,true,true] ▷ l) ([false,false,true] ▷ blankSide)) := by prim

theorem EndE (k : Nat) (l : Side) : Runs (2*k+13)
    (R A (p11 k ([true,false] ▷ l)) R0)
    (R D (cons true l) (cons false (p10 (k+2) R0))) := by
  have h₁ : Runs 7 (R A (p11 k ([true,false] ▷ l)) R0)
      (L A (p11 (k+2) ([true,false] ▷ l)) R0) := by
    have he : p11 (k+2) ([true,false] ▷ l) = [true,true,true,true] ▷ p11 k ([true,false] ▷ l) := rfl
    rw [he]
    prim
  have h₂ := SA' (k+2) ([true,false] ▷ l) R0
  have h₃ : Runs 2 (L A ([true,false] ▷ l) (p10 (k+2) R0))
      (R D (cons true l) (cons false (p10 (k+2) R0))) := rfl
  exact cost (seq (seq h₁ h₂) h₃) (by omega)

theorem EndE0 (k : Nat) : Runs (2*k+17)
    (R A (p11 k L6) R0)
    (R A blankSide (p01 (k+5) ([false,false,true] ▷ blankSide))) := by
  have h₁ : Runs 7 (R A (p11 k L6) R0)
      (L A (p11 (k+5) blankSide) R0) := by
    have he : p11 (k+5) blankSide = [true,true,true,true] ▷ p11 k L6 := by
      change p11 (k+5) blankSide = p11 2 (p11 k (p11 3 blankSide))
      simp only [p11,← rep_add]
      rw [show k+5=2+(k+3) by omega]
    rw [he]
    prim
  have h₂ := SA' (k+5) blankSide R0
  have h₂' : Runs (2*(k+5)) (L A (p11 (k+5) blankSide) R0)
      (R A blankSide (p01 (k+5) ([false,false,true] ▷ blankSide))) := by
    have hrot := rotate (k+5) (cons false (cons true blankSide))
    -- Left of the scan is all blank, so the new head is the leading zero.
    change Runs (2*(k+5)) (L A (p11 (k+5) blankSide) R0) (R A blankSide (p01 (k+5) (cons false R0)))
    rw [rotate]
    exact h₂
  exact cost (seq h₁ h₂') (by omega)


@[simp] theorem ones_cons (n : Nat) (s : Side) : ones n (cons true s) = cons true (ones n s) :=
  rep_push_comm [true] n s

theorem DLs (n : Nat) (l r : Side) : Runs (n+5)
    (R D (ones n ([true,false,true,false] ▷ l)) (cons false r))
    (R D (cons true l) ([false,false] ▷ ones (n+2) r)) := by
  have h₁ : Runs 1 (R D (ones n ([true,false,true,false] ▷ l)) (cons false r))
      (L E (ones n ([true,false,true,false] ▷ l)) (cons true r)) := rfl
  have h₂ := SE n ([true,false,true,false] ▷ l) (cons true r)
  have h₃ : Runs 4 (L E ([true,false,true,false] ▷ l) (ones n (cons true r)))
      (R D (cons true l) ([false,false] ▷ cons true (ones n (cons true r)))) := rfl
  have h₃' : Runs 4 (L E ([true,false,true,false] ▷ l) (ones n (cons true r)))
      (R D (cons true l) ([false,false] ▷ ones (n+2) r)) := by
    rw [ones_cons] at h₃
    rw [ones_cons]
    exact h₃
  exact cost (seq (seq h₁ h₂) h₃') (by omega)

theorem DLr (k : Nat) (l Y : Side) : Runs (6*k)
    (R D (cons true (p10 (2*k) l)) ([false,false] ▷ Y))
    (R D (cons true l) ([false,false] ▷ p1110 k Y)) := by
  induction k generalizing Y with
  | zero => rfl
  | succ k ih =>
    have h₁ := DLs 1 (p10 (2*k) l) (cons false Y)
    have h₁' : Runs 6 (R D (cons true (p10 (2*(k+1)) l)) ([false,false] ▷ Y))
        (R D (cons true (p10 (2*k) l)) ([false,false] ▷ p1110 1 Y)) := by
      rw [show 2*(k+1) = 2*k+2 by omega]
      exact h₁
    have h₂ := ih (p1110 1 Y)
    have hh := seq h₁' h₂
    rw [show 6*(k+1)=6+6*k by omega]
    simpa only [p1110,← rep_add] using hh

theorem DL0 (n : Nat) (r : Side) : Runs (n+18)
    (R D (ones n L6) (cons false r)) (R A L6 (ones (n+3) r)) := by
  have h₁ : Runs 1 (R D (ones n L6) (cons false r)) (L E (ones n L6) (cons true r)) := rfl
  have h₂ := SE n L6 (cons true r)
  have h₃ : Runs 17 (L E L6 (ones n (cons true r))) (R A L6 (ones (n+3) r)) := by
    have hh : Runs 17 (L E L6 (ones n (cons true r))) (R A L6 (cons true (cons true (ones n (cons true r))))) := by
      unfold L6
      prim
    rw [ones_cons] at hh
    rw [ones_cons]
    exact hh
  exact cost (seq (seq h₁ h₂) h₃) (by omega)

theorem DL1 (n : Nat) (r : Side) : Runs (n+9)
    (R D (ones n ([true,false] ▷ L6)) (cons false r))
    (R A blankSide ([false,true,false,true,false,true,false,false] ▷ ones (n+2) r)) := by
  have h₁ : Runs 1 (R D (ones n ([true,false] ▷ L6)) (cons false r)) (L E (ones n ([true,false] ▷ L6)) (cons true r)) := rfl
  have h₂ := SE n ([true,false] ▷ L6) (cons true r)
  have h₃ : Runs 8 (L E ([true,false] ▷ L6) (ones n (cons true r)))
      (R A blankSide ([false,true,false,true,false,true,false,false] ▷ cons true (ones n (cons true r)))) := by
    unfold L6
    prim
  have h₃' : Runs 8 (L E ([true,false] ▷ L6) (ones n (cons true r)))
      (R A blankSide ([false,true,false,true,false,true,false,false] ▷ ones (n+2) r)) := by
    rw [ones_cons] at h₃
    rw [ones_cons]
    exact h₃
  exact cost (seq (seq h₁ h₂) h₃') (by omega)

theorem PO (K : Nat) (Y : Side) : Runs (22+8*K)
    (R D (cons true (p10 1 L6)) ([false,false] ▷ p1110 K Y))
    (R A (p11 (2*K+4) blankSide) ([false,true,false,false] ▷ Y)) := by
  have h₁ := DL1 1 (cons false (p1110 K Y))
  have h₂ : Runs 4 (R A blankSide ([false,true,false,true,false,true,false,false] ▷ ones 3 (cons false (p1110 K Y))))
      (R A (p11 2 blankSide) ([false,true,false,false] ▷ p1110 (K+1) Y)) := by prim
  have h₃ := Zk (K+1) (p11 2 blankSide) Y
  have h₃' : Runs (8*(K+1)) (R A (p11 2 blankSide) ([false,true,false,false] ▷ p1110 (K+1) Y))
      (R A (p11 (2*K+4) blankSide) ([false,true,false,false] ▷ Y)) := by
    rw [show 2*K+4=2*(K+1)+2 by omega]
    simpa only [p11,← rep_add] using h₃
  exact cost (seq (seq h₁ h₂) h₃') (by omega)

theorem PE (K : Nat) (Y : Side) : Runs (48+8*K)
    (R D (cons true L6) ([false,false] ▷ p1110 K Y))
    (R A (p11 (2*K) (p10 2 L6)) ([false,true,false,false] ▷ Y)) := by
  have h₁ := DL0 1 (cons false (p1110 K Y))
  have h₂ := L1 2 ([true,false] ▷ p1110 K Y)
  have h₃ := Tb' (p10 2 L6) (p1110 K Y)
  have h₄ := Zk K (p10 2 L6) Y
  exact cost (seq (seq (seq h₁ h₂) h₃) h₄) (by omega)

theorem DLo (K n : Nat) (r : Side) : Runs (n+13+14*K)
    (R D (ones n (p10 (2*K+1) L6)) (cons false r))
    (R A (p11 (2*K+2) blankSide) ([false,true,false,false] ▷ ones (n+2) r)) := by
  cases K with
  | zero =>
    have h₁ := DL1 n r
    have h₂ : Runs 4 (R A blankSide ([false,true,false,true,false,true,false,false] ▷ ones (n+2) r))
        (R A (p11 2 blankSide) ([false,true,false,false] ▷ ones (n+2) r)) := by prim
    exact cost (seq h₁ h₂) (by omega)
  | succ K =>
    have h₁ := DLs n (p10 (2*K+1) L6) r
    have h₂ := DLr K (p10 1 L6) (ones (n+2) r)
    have h₂' : Runs (6*K) (R D (cons true (p10 (2*K+1) L6)) ([false,false] ▷ ones (n+2) r))
        (R D (cons true (p10 1 L6)) ([false,false] ▷ p1110 K (ones (n+2) r))) := by
      simpa only [p10,← rep_add] using h₂
    have h₃ := PO K (ones (n+2) r)
    have hh := seq (seq h₁ h₂') h₃
    rw [show 2*(K+1)+1=2*K+1+2 by omega,show 2*(K+1)+2=2*K+4 by omega]
    exact cost hh (by omega)

theorem DLe (K n : Nat) (r : Side) : Runs (n+53+14*K)
    (R D (ones n (p10 (2*K+2) L6)) (cons false r))
    (R A (p11 (2*K) (p10 2 L6)) ([false,true,false,false] ▷ ones (n+2) r)) := by
  have h₁ := DLs n (p10 (2*K) L6) r
  have h₂ := DLr K L6 (ones (n+2) r)
  have h₃ := PE K (ones (n+2) r)
  exact cost (seq (seq h₁ h₂) h₃) (by omega)


-- These are the canonical map states of the upstream proof, a = 2*k.
def AK (k b : Nat) : Cfg := R A (p11 k blankSide) (cons true (ones b R0))

theorem A2J (n b : Nat) : Runs (4*n+19) (AK (n+1) (b+2)) (R A (LL (n+1) 0) (ones b R0)) :=
  L1 n (ones b R0)

theorem ones_split (k e : Nat) (s : Side) : ones (2*k+e) s = p11 k (ones e s) := by
  rw [ones,rep_add]
  exact ones_two k (ones e s)

theorem ones_concat (n m : Nat) (s : Side) : ones n (ones m s) = ones (n+m) s := (rep_add _ n m s).symm
theorem p11_concat (n m : Nat) (s : Side) : p11 n (p11 m s) = p11 (n+m) s := (rep_add _ n m s).symm

theorem RuleD (n d : Nat) : Runs (4*n*n+14*n+25) (AK (n+1) (2*n+5+d)) (AK (2*n+5) d) := by
  have h₁ := A2J n (2*n+3+d)
  have h₁' : Runs (4*n+19) (AK (n+1) (2*n+5+d))
      (R A (p10 (n+1) L6) (p11 (n+1) (ones (d+1) R0))) := by
    rw [show 2*n+5+d=(2*n+3+d)+2 by omega]
    rw [← ones_split,show 2*(n+1)+(d+1)=2*n+3+d by omega]
    exact h₁
  have h₂ := Drain (n+1) 0 0 L6 (ones (d+1) R0)
  have hh := seq h₁' (show Runs (4*0*(n+1)+4*(n+1)*(n+1)+2*(n+1))
      (R A (p10 (n+1) L6) (p11 (n+1) (ones (d+1) R0)))
      (R A (p11 (2*n+2) L6) (ones (d+1) R0)) from by
    rw [show 2*n+2=2*(n+1) by omega]
    simpa only [Nat.zero_add,p10,p11,rep_zero] using h₂)
  have hL : p11 (2*n+2) L6 = p11 (2*n+5) blankSide := by
    change p11 (2*n+2) (p11 3 blankSide) = _
    rw [p11_concat,show 2*n+2+3=2*n+5 by omega]
  rw [hL] at hh
  exact cost hh (by grind)

theorem OddStart (t j : Nat) : Runs (4*(j+t)+19+(4*t*t+2*t)+(8*t+4)+9)
    (AK (j+1+t) (2*t+3)) (R D (ones (4*t+5) (p10 j L6)) (cons false R0)) := by
  have h₁ := A2J (j+t) (2*t+1)
  have h₁' : Runs (4*(j+t)+19) (AK (j+1+t) (2*t+3))
      (R A (p10 (j+1+t) L6) (p11 t (ones 1 R0))) := by
    rw [show j+1+t=j+t+1 by omega,← ones_split]
    exact h₁
  have h₂ := Drain t 0 (j+1) L6 (ones 1 R0)
  have h₂' : Runs (4*t*t+2*t) (R A (p10 (j+1+t) L6) (p11 t (ones 1 R0)))
      (R A (p11 (2*t) (p10 (j+1) L6)) (ones 1 R0)) := by
    simpa only [Nat.mul_zero,Nat.zero_mul,Nat.zero_add,p11,rep_zero] using h₂
  have h₃ := Tb (2*t) (p10 j L6) (cons true blankSide)
  have h₄ := End1 (p11 (2*t+1) (p10 j L6))
  have hh := seq (seq (seq h₁' h₂') h₃) h₄
  have hL : [true,true,true] ▷ p11 (2*t+1) (p10 j L6) = ones (4*t+5) (p10 j L6) := by
    change ones 3 (p11 (2*t+1) (p10 j L6)) = _
    rw [← ones_two,ones_concat,show 3+2*(2*t+1)=4*t+5 by omega]
  rw [hL] at hh
  exact cost hh (by omega)

theorem RuleT (t : Nat) : Runs (4*t*t+18*t+55) (AK (t+1) (2*t+3)) (AK 3 (4*t+7)) := by
  have h₁ := OddStart t 0
  have h₁' : Runs (4*(0+t)+19+(4*t*t+2*t)+(8*t+4)+9)
      (AK (t+1) (2*t+3)) (R D (ones (4*t+5) L6) (cons false R0)) := by
    rw [show t+1=1+t by omega]
    exact h₁
  have h₂ := DL0 (4*t+5) R0
  have hh := seq h₁' h₂
  have hr : 4*t+5+3 = 4*t+7+1 := by omega
  rw [hr] at hh
  exact cost hh (by grind)

theorem RuleU (t K : Nat) : Runs (4*t*t+18*t+22*K+66) (AK (2*K+2+t) (2*t+3)) (AK (2*K+6) (4*t+2)) := by
  have h₁ := OddStart t (2*K+1)
  have h₂ := DLo K (4*t+5) R0
  have h₃ := Zs (p11 (2*K+2) blankSide) (ones (4*t+3) R0)
  have h₃' : Runs 12 (R A (p11 (2*K+2) blankSide) ([false,true,false,false] ▷ ones (4*t+5+2) R0))
      (AK (2*K+6) (4*t+2)) := by
    rw [show 4*t+5+2=4*t+3+4 by omega]
    unfold AK
    rw [show 2*K+6=4+(2*K+2) by omega,← p11_concat 4 (2*K+2) blankSide]
    exact h₃
  exact cost (seq (seq h₁ h₂) h₃') (by grind)

theorem X2 (m : Nat) : Runs (m+124) (R D (ones (m+7) (p10 2 L6)) (cons false R0)) (AK 11 m) := by
  have h₁ := DLe 0 (m+7) R0
  have h₂ := Zs (p10 2 L6) (ones (m+5) R0)
  have h₂' : Runs 12 (R A (p10 2 L6) ([false,true,false,false] ▷ ones (m+7+2) R0))
      (R A (p11 4 (p10 2 L6)) (ones (m+5) R0)) := by
    rw [show m+7+2=m+5+4 by omega]
    exact h₂
  have h₃ := Drain 2 4 0 L6 (ones (m+1) R0)
  have h₃' : Runs (4*4*2+4*2*2+2*2) (R A (p11 4 (p10 2 L6)) (ones (m+5) R0)) (AK 11 m) := by
    rw [show m+5=2*2+(m+1) by omega,ones_split]
    exact h₃
  exact cost (seq (seq (show Runs _ _ _ from h₁) h₂') h₃') (by grind)

theorem RuleV (t K : Nat) : Runs (4*t*t+26*t+38*K+184) (AK (2*K+4+t) (2*t+5)) (AK (2*K+11) (4*t+2)) := by
  have h₁ := OddStart (t+1) (2*K+2)
  have h₁' : Runs (4*((2*K+2)+(t+1))+19+(4*(t+1)*(t+1)+2*(t+1))+(8*(t+1)+4)+9)
      (AK (2*K+4+t) (2*t+5)) (R D (ones (4*(t+1)+5) (p10 (2*K+2) L6)) (cons false R0)) := by
    rw [show 2*K+4+t=2*K+2+1+(t+1) by omega, show 2*t+5=2*(t+1)+3 by omega]
    exact h₁
  have h₂ := DLe K (4*(t+1)+5) R0
  have h₃ := Zs (p11 (2*K) (p10 2 L6)) (ones (4*t+7) R0)
  have h₃' : Runs 12 (R A (p11 (2*K) (p10 2 L6)) ([false,true,false,false] ▷ ones (4*(t+1)+5+2) R0))
      (R A (p11 (2*K+4) (p10 2 L6)) (ones (4*t+7) R0)) := by
    rw [show 4*(t+1)+5+2=4*t+7+4 by omega,show 2*K+4=4+2*K by omega,← p11_concat 4 (2*K) (p10 2 L6)]
    exact h₃
  have h₄ := Drain 2 (2*K+4) 0 L6 (ones (4*t+3) R0)
  have h₄' : Runs (4*(2*K+4)*2+4*2*2+2*2) (R A (p11 (2*K+4) (p10 2 L6)) (ones (4*t+7) R0)) (AK (2*K+11) (4*t+2)) := by
    rw [show 4*t+7=2*2+(4*t+3) by omega,ones_split]
    have hh := h₄
    have hL : p11 (2*K+4+2*2) L6 = p11 (2*K+11) blankSide := by
      change p11 (2*K+4+2*2) (p11 3 blankSide) = _
      rw [p11_concat,show 2*K+4+2*2+3=2*K+11 by omega]
    change Runs _ _ (R A (p11 (2*K+4+2*2) L6) (ones (4*t+3) R0)) at hh
    rw [hL,show 4*t+3=4*t+2+1 by omega] at hh
    exact hh
  exact cost (seq (seq (seq h₁' h₂) h₃') h₄') (by grind)


theorem RuleR (K : Nat) : Runs (42*K+204) (AK (2*K+3) 3) (AK 3 (4*K+19)) := by
  have h₁ := OddStart 0 (2*K+2)
  have h₂ := DLe K 5 R0
  have h₃ := Zs (p11 (2*K) (p10 2 L6)) (ones 3 R0)
  have h₃' : Runs 12 (R A (p11 (2*K) (p10 2 L6)) ([false,true,false,false] ▷ ones 7 R0))
      (R A (p11 (2*K+4) (p10 2 L6)) (ones 3 R0)) := by
    rw [show 2*K+4=4+2*K by omega,← p11_concat 4 (2*K) (p10 2 L6)]
    exact h₃
  have h₄ := Ta (2*K+4) (p10 1 L6) (ones 1 R0)
  have h₅ := Tb (2*K+6) L6 (cons true blankSide)
  have h₆ := End1 (p11 (2*K+6+1) L6)
  have hh := seq (seq (seq (seq (seq h₁ h₂) h₃') h₄) h₅) h₆
  have hL : [true,true,true] ▷ p11 (2*K+6+1) L6 = ones (4*K+17) L6 := by
    change ones 3 (p11 (2*K+6+1) L6) = _
    rw [← ones_two,ones_concat,show 3+2*(2*K+6+1)=4*K+17 by omega]
  rw [hL] at hh
  have h₇ := DL0 (4*K+17) R0
  have ht := seq hh h₇
  rw [show 4*K+17+3=4*K+19+1 by omega] at ht
  exact cost ht (by grind)

theorem EvenStart (t j : Nat) : Runs (4*(j+t)+19+(4*t*t+2*t)+(4*t+13))
    (AK (j+1+t) (2*t+2)) (R D (cons true (p10 j L6)) (cons false (p10 (2*t+2) R0))) := by
  have h₁ := A2J (j+t) (2*t)
  have h₁' : Runs (4*(j+t)+19) (AK (j+1+t) (2*t+2)) (R A (p10 (j+1+t) L6) (p11 t R0)) := by
    rw [show j+1+t=j+t+1 by omega,← ones_two]
    exact h₁
  have h₂ := Drain t 0 (j+1) L6 R0
  have h₂' : Runs (4*t*t+2*t) (R A (p10 (j+1+t) L6) (p11 t R0))
      (R A (p11 (2*t) (p10 (j+1) L6)) R0) := by
    simpa only [Nat.mul_zero,Nat.zero_mul,Nat.zero_add,p11,rep_zero] using h₂
  have h₃ := EndE (2*t) (p10 j L6)
  exact cost (seq (seq h₁' h₂') h₃) (by omega)

theorem EvenMid (t : Nat) (l : Side) : Runs (12+2*(2*t+1)+9)
    (R A l ([false,true,false,false] ▷ ones 3 (p10 (2*t+2) R0)))
    (R D ([true,true,true] ▷ p11 (2*t+1) (p11 4 l)) (cons false R0)) := by
  have h₁ := Zs l (cons false (p10 (2*t+1) R0))
  have h₁' : Runs 12 (R A l ([false,true,false,false] ▷ ones 3 (p10 (2*t+2) R0)))
      (R A (p11 4 l) (p01 (2*t+1) (cons false R0))) := by
    rw [rotate]
    exact h₁
  have h₂ := SA (2*t+1) (p11 4 l) (cons false R0)
  have h₃ := End1 (p11 (2*t+1) (p11 4 l))
  exact seq (seq h₁' h₂) h₃

theorem RuleW0 (n : Nat) : Runs (4*(n+1)*(n+1)+18*(n+1)+76)
    (AK (n+1) (2*n+4)) (AK 3 (4*n+13)) := by
  have h₁ := A2J n (2*n+2)
  have h₁' : Runs (4*n+19) (AK (n+1) (2*n+4)) (R A (p10 (n+1) L6) (p11 (n+1) R0)) := by
    rw [show 2*n+4=2*n+2+2 by omega,← ones_two,show 2*(n+1)=2*n+2 by omega]
    exact h₁
  have h₂ := Drain (n+1) 0 0 L6 R0
  have h₂' : Runs (4*(n+1)*(n+1)+2*(n+1)) (R A (p10 (n+1) L6) (p11 (n+1) R0))
      (R A (p11 (2*(n+1)) L6) R0) := by
    simpa only [Nat.mul_zero,Nat.zero_mul,Nat.zero_add,p11,p10,rep_zero] using h₂
  have h₃ := EndE0 (2*(n+1))
  have h₄ := SA (2*(n+1)+5) blankSide (cons false R0)
  have h₅ := End1 (p11 (2*(n+1)+5) blankSide)
  have hh := seq (seq (seq (seq h₁' h₂') h₃) h₄) h₅
  have hL : [true,true,true] ▷ p11 (2*(n+1)+5) blankSide = ones (4*n+11) L6 := by
    change ones 3 (p11 (2*(n+1)+5) blankSide) = _
    simp only [← ones_two,ones_concat,L6]
    rw [show 3+2*(2*(n+1)+5)=4*n+11+6 by omega]
  rw [hL] at hh
  have h₆ := DL0 (4*n+11) R0
  have ht := seq hh h₆
  rw [show 4*n+11+3=4*n+13+1 by omega] at ht
  exact cost ht (by grind)

theorem RuleW (K t : Nat) : Runs (4*t*t+18*t+26*K+102) (AK (2*K+2+t) (2*t+2)) (AK 3 (4*K+4*t+13)) := by
  have h₁ := EvenStart t (2*K+1)
  have h₂ := DLo K 1 (p10 (2*t+2) R0)
  have h₃ := EvenMid t (p11 (2*K+2) blankSide)
  have hh := seq (seq h₁ h₂) h₃
  have hL : [true,true,true] ▷ p11 (2*t+1) (p11 4 (p11 (2*K+2) blankSide)) = ones (4*K+4*t+11) L6 := by
    change ones 3 (p11 (2*t+1) (p11 4 (p11 (2*K+2) blankSide))) = _
    simp only [← ones_two,ones_concat,L6]
    rw [show 3+(2*(2*t+1)+(2*4+2*(2*K+2)))=4*K+4*t+11+6 by omega]
  rw [hL] at hh
  have h₄ := DL0 (4*K+4*t+11) R0
  have ht := seq hh h₄
  rw [show 4*K+4*t+11+3=4*K+4*t+13+1 by omega] at ht
  exact cost ht (by grind)

theorem RuleX (K t : Nat) : Runs (4*t*t+18*t+26*K+247) (AK (2*K+3+t) (2*t+2)) (AK 11 (4*K+4*t+6)) := by
  have h₁ := EvenStart t (2*K+2)
  have h₂ := DLe K 1 (p10 (2*t+2) R0)
  have h₃ := EvenMid t (p11 (2*K) (p10 2 L6))
  have hh := seq (seq h₁ h₂) h₃
  have hL : [true,true,true] ▷ p11 (2*t+1) (p11 4 (p11 (2*K) (p10 2 L6))) = ones (4*K+4*t+6+7) (p10 2 L6) := by
    change ones 3 (p11 (2*t+1) (p11 4 (p11 (2*K) (p10 2 L6)))) = _
    simp only [← ones_two,ones_concat]
    rw [show 3+(2*(2*t+1)+(2*4+2*(2*K)))=4*K+4*t+6+7 by omega]
  rw [hL] at hh
  have h₄ := X2 (4*K+4*t+6)
  exact cost (seq hh h₄) (by grind)

theorem RuleX0 (t : Nat) : Runs (4*t*t+18*t+221) (AK (1+t) (2*t+2)) (AK 11 (4*t+2)) := by
  have h₁ := EvenStart t 0
  have h₂ := DL0 1 (p10 (2*t+2) R0)
  have h₃ := L1 2 (cons true (p10 (2*t+2) R0))
  have h₄ := Ta 0 (p10 2 L6) (cons false (p10 (2*t+1) R0))
  have h₄' : Runs 6 (R A (LL 3 0) (cons true (p10 (2*t+2) R0)))
      (R A (p11 2 (p10 2 L6)) (p01 (2*t+1) (cons false R0))) := by
    rw [rotate]
    exact h₄
  have h₅ := SA (2*t+1) (p11 2 (p10 2 L6)) (cons false R0)
  have h₆ := End1 (p11 (2*t+1) (p11 2 (p10 2 L6)))
  have hh := seq (seq (seq (seq (seq h₁ h₂) h₃) h₄') h₅) h₆
  have hL : [true,true,true] ▷ p11 (2*t+1) (p11 2 (p10 2 L6)) = ones (4*t+2+7) (p10 2 L6) := by
    change ones 3 (p11 (2*t+1) (p11 2 (p10 2 L6))) = _
    simp only [← ones_two,ones_concat]
    rw [show 3+(2*(2*t+1)+2*2)=4*t+2+7 by omega]
  rw [hL] at hh
  have h₇ := X2 (4*t+2)
  exact cost (seq hh h₇) (by grind)


theorem B1start (n : Nat) : Runs (4*n+26) (AK (n+1) 1)
    (R D (cons true (p10 (n+1) L6)) (cons false R0)) := by
  have h₁ : Runs 1 (AK (n+1) 1) (L F (p11 (n+1) blankSide) ([false,true] ▷ R0)) := rfl
  have h₂ := SF (n+1) blankSide ([false,true] ▷ R0)
  have h₃ : Runs 12 (L F blankSide (p01 (n+1) ([false,true] ▷ R0)))
      (R A (ones 4 blankSide) (cons false (p01 n ([false,true] ▷ R0)))) := by prim
  have h₄ : Runs 2 (R A (ones 4 blankSide) (cons false (p01 n ([false,true] ▷ R0))))
      (R C L6 (p10 n (cons true R0))) := by
    rw [show [false,true] ▷ R0 = cons false (cons true R0) from rfl,rotate]
    rfl
  have h₅ := SC n L6 (cons true R0)
  have h₆ : Runs 9 (R C (p10 n L6) (cons true R0)) (R D (cons true (p10 (n+1) L6)) (cons false R0)) := by prim
  exact cost (seq (seq (seq (seq (seq h₁ h₂) h₃) h₄) h₅) h₆) (by omega)

theorem RuleP (K : Nat) : Runs (26*K+84) (AK (2*K+1) 1) (AK 3 (4*K+9)) := by
  have h₁ := B1start (2*K)
  have h₂ := DLo K 1 R0
  have h₃ := Zk 1 (p11 (2*K+2) blankSide) (cons true blankSide)
  have h₄ := SA 1 (p11 2 (p11 (2*K+2) blankSide)) (cons false R0)
  have h₅ := End1 (p11 1 (p11 2 (p11 (2*K+2) blankSide)))
  have hh := seq (seq (seq (seq h₁ h₂) h₃) h₄) h₅
  have hL : [true,true,true] ▷ p11 1 (p11 2 (p11 (2*K+2) blankSide)) = ones (4*K+7) L6 := by
    change ones 3 (p11 1 (p11 2 (p11 (2*K+2) blankSide))) = _
    simp only [← ones_two,ones_concat,L6]
    rw [show 3+(2*1+(2*2+2*(2*K+2)))=4*K+7+6 by omega]
  rw [hL] at hh
  have h₆ := DL0 (4*K+7) R0
  have ht := seq hh h₆
  rw [show 4*K+7+3=4*K+9+1 by omega] at ht
  exact cost ht (by grind)

theorem RuleQ (K : Nat) : Runs (26*K+229) (AK (2*K+2) 1) (AK 11 (4*K+2)) := by
  have h₁ := B1start (2*K+1)
  have h₂ := DLe K 1 R0
  have h₃ := Zk 1 (p11 (2*K) (p10 2 L6)) (cons true blankSide)
  have h₄ := SA 1 (p11 2 (p11 (2*K) (p10 2 L6))) (cons false R0)
  have h₅ := End1 (p11 1 (p11 2 (p11 (2*K) (p10 2 L6))))
  have hh := seq (seq (seq (seq h₁ h₂) h₃) h₄) h₅
  have hL : [true,true,true] ▷ p11 1 (p11 2 (p11 (2*K) (p10 2 L6))) = ones (4*K+2+7) (p10 2 L6) := by
    change ones 3 (p11 1 (p11 2 (p11 (2*K) (p10 2 L6)))) = _
    simp only [← ones_two,ones_concat]
    rw [show 3+(2*1+(2*2+2*(2*K)))=4*K+2+7 by omega]
  rw [hL] at hh
  have h₆ := X2 (4*K+2)
  exact cost (seq hh h₆) (by grind)

def HaltCfg (n : Nat) : Cfg := R D (cons false (p10 n L6)) (cons true blankSide)

theorem HaltK (n : Nat) : Runs (4*n+18) (AK (n+1) 0) (HaltCfg n) := by
  have h₁ : Runs 1 (AK (n+1) 0) (L F (p11 (n+1) blankSide) (cons false R0)) := rfl
  have h₂ := SF (n+1) blankSide (cons false R0)
  have h₃ : Runs 12 (L F blankSide (p01 (n+1) (cons false R0)))
      (R A (ones 4 blankSide) (cons false (p01 n (cons false R0)))) := by prim
  have h₄ : Runs 2 (R A (ones 4 blankSide) (cons false (p01 n (cons false R0))))
      (R C L6 (p10 n R0)) := by rw [rotate]; rfl
  have h₅ := SC n L6 R0
  have h₆ : Runs 1 (R C (p10 n L6) R0) (HaltCfg n) := rfl
  exact cost (seq (seq (seq (seq (seq h₁ h₂) h₃) h₄) h₅) h₆) (by omega)

theorem halt_undefined (n : Nat) : step (HaltCfg n) = none := rfl

def blankCfg : Cfg := R A blankSide blankSide

theorem Init : Runs 35 blankCfg (AK 3 1) := by
  unfold blankCfg AK R0
  prim

#print axioms RuleD
#print axioms RuleP
#print axioms RuleQ
#print axioms RuleR
#print axioms RuleT
#print axioms RuleU
#print axioms RuleV
#print axioms RuleW
#print axioms RuleW0
#print axioms RuleX
#print axioms RuleX0
#print axioms HaltK
#print axioms Init

end H272Tape
