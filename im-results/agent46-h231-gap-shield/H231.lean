import Std
namespace H231

abbrev Stream := Nat → Bool
def blank : Stream := fun _ => false
def cons (b : Bool) (s : Stream) : Stream
  | 0 => b
  | n+1 => s n
def tl (s : Stream) : Stream := fun n => s (n+1)
def bits : List Bool → Stream → Stream
  | [], s => s
  | b::bs, s => cons b (bits bs s)
inductive Q where | A | B | C | D | E | F deriving DecidableEq
structure Cfg where
  q : Q
  l : Stream
  r : Stream
def a (l r : Stream) : Cfg := ⟨.A,l,r⟩
def b (l r : Stream) : Cfg := ⟨.B,tl l,cons (l 0) r⟩
-- (new state, write bit, move right?)
def tr : Q → Bool → Option (Q × Bool × Bool)
  | .A,false => some (.B,true,true)
  | .A,true  => some (.E,false,true)
  | .B,false => some (.C,true,false)
  | .B,true  => some (.A,false,true)
  | .C,false => some (.D,false,false)
  | .C,true  => some (.B,true,false)
  | .D,false => some (.A,true,false)
  | .D,true  => some (.F,true,false)
  | .E,false => some (.B,false,false)
  | .E,true  => some (.D,false,true)
  | .F,false => some (.B,false,false)
  | .F,true  => none
def step (c : Cfg) : Option Cfg :=
  match tr c.q (c.r 0) with
  | none => none
  | some (q,w,true) => some ⟨q,cons w c.l,tl c.r⟩
  | some (q,w,false) => some ⟨q,tl c.l,cons (c.l 0) (cons w (tl c.r))⟩
def run : Nat → Cfg → Option Cfg
  | 0,c => some c
  | n+1,c => (step c).bind (run n)

theorem run_add (m n : Nat) (c : Cfg) :
    run (m+n) c = (run m c).bind (run n) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih =>
    rw [show m+1+n=m+n+1 by omega]
    simp only [run]
    cases h : step c with
    | none => rfl
    | some d => exact ih d

def X (s : Stream) : Stream := bits [false,true] s
def xs : Nat → Stream → Stream
  | 0,s => s
  | n+1,s => X (xs n s)
def ys : Nat → Stream → Stream
  | 0,s => s
  | n+1,s => cons true (ys n s)

theorem xs_comm (n : Nat) (s : Stream) : xs n (X s) = X (xs n s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [xs]; rw [ih]

theorem ys_add (m n : Nat) (s : Stream) : ys m (ys n s) = ys (m+n) s := by
  induction m with
  | zero => simp [ys]
  | succ m ih =>
    rw [show m+1+n=m+n+1 by omega]
    simp only [ys]; rw [ih]

theorem root : run 3 (a blank blank) = some (b blank (ys 2 blank)) := rfl
theorem ax (L R : Stream) : run 2 (a L (X R)) = some (a (X L) R) := rfl
theorem aempty (L : Stream) : run 3 (a L blank) = some (b L (ys 2 blank)) := rfl
theorem a10 (L R : Stream) :
    run 2 (a L (bits [true,false] R)) = some (b (cons false L) (cons false R)) := rfl
theorem a110 (L R : Stream) :
    run 5 (a L (bits [true,true,false] R)) = some (a (bits [false,true,false] L) R) := rfl
theorem a111 (L R : Stream) :
    run 4 (a L (ys 3 R)) = some (b (cons false L) (X R)) := rfl
theorem b1 (L R : Stream) :
    run 1 (b (cons true L) R) = some (a (cons false L) R) := rfl
theorem bx (L R : Stream) :
    run 2 (b (X L) R) = some (b L (ys 2 R)) := rfl
theorem b0100 (L R : Stream) :
    run 4 (b (bits [false,false,true,false] L) R) = some (b L (xs 2 R)) := rfl
theorem b1000 (L R : Stream) :
    run 8 (b (bits [false,false,false,true] L) R) =
      some (a (bits [false,true,false] L) (cons true R)) := rfl
theorem b0000 (L R : Stream) :
    run 5 (b (bits [false,false,false,false] L) R) =
      some (a (X L) (X R)) := rfl
theorem b1100_halt (L R : Stream) :
    run 4 (b (bits [false,false,true,true] L) R) = none := rfl

theorem ax_sweep (k : Nat) (L R : Stream) :
    run (2*k) (a L (xs k R)) = some (a (xs k L) R) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2+2*k by omega, run_add]
    change (run 2 (a L (X (xs k R)))).bind (run (2*k)) = _
    rw [ax]; change run (2*k) (a (X L) (xs k R)) = _
    rw [ih, xs_comm]; rfl

theorem bx_sweep (k : Nat) (L R : Stream) :
    run (2*k) (b (xs k L) R) = some (b L (ys (2*k) R)) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2+2*k by omega, run_add]
    change (run 2 (b (X (xs k L)) R)).bind (run (2*k)) = _
    rw [bx]; change run (2*k) (b (xs k L) (ys 2 R)) = _
    rw [ih, ys_add]
    rw [show 2*k+2=2+2*k by omega]

-- Counted stable macro D_k, written as cons 0 (X^n L) for k=n+2.
theorem a3_core (n : Nat) (L W : Stream) :
    run 9 (a (xs (n+2) L) (ys 3 W)) =
      some (a (cons false (xs n L)) (xs 3 W)) := rfl

theorem a3 (n : Nat) (L W : Stream) :
    run (2*(n+2)+9) (a L (xs (n+2) (ys 3 W))) =
      some (a (cons false (xs n L)) (xs 3 W)) := by
  rw [run_add, ax_sweep]; exact a3_core n L W

theorem a1_core (n : Nat) (L W : Stream) :
    run 7 (a (xs (n+2) L) (cons true (cons false W))) =
      some (a (cons false (xs n L)) (xs 2 (cons false W))) := rfl

theorem a1 (n : Nat) (L W : Stream) :
    run (2*(n+2)+7) (a L (xs (n+2) (cons true (cons false W)))) =
      some (a (cons false (xs n L)) (xs 2 (cons false W))) := by
  rw [run_add, ax_sweep]; exact a1_core n L W

theorem a2_core (n : Nat) (L W : Stream) :
    run 11 (a (xs (n+2) L) (ys 2 (xs 2 W))) =
      some (b (xs (n+2) L) (xs 3 W)) := rfl

theorem a2 (n : Nat) (L W : Stream) :
    run (4*(n+2)+11) (a L (xs (n+2) (ys 2 (xs 2 W)))) =
      some (b L (ys (2*(n+2)) (xs 3 W))) := by
  rw [show 4*(n+2)+11=2*(n+2)+11+2*(n+2) by omega, run_add, run_add, ax_sweep]
  change (run 11 (a (xs (n+2) L) (ys 2 (xs 2 W)))).bind (run (2*(n+2))) = _
  rw [a2_core]; exact bx_sweep (n+2) L (xs 3 W)

theorem aterm2_core (n : Nat) (L : Stream) :
    run 15 (a (xs (n+2) L) (ys 2 blank)) =
      some (a (cons false (xs n L)) (xs 2 (ys 4 blank))) := rfl

theorem aterm2 (n : Nat) (L : Stream) :
    run (2*(n+2)+15) (a L (xs (n+2) (ys 2 blank))) =
      some (a (cons false (xs n L)) (xs 2 (ys 4 blank))) := by
  rw [run_add, ax_sweep]; exact aterm2_core n L

theorem aterm0 (k : Nat) (L : Stream) :
    run (4*k+3) (a L (xs k blank)) =
      some (b L (ys (2*k+2) blank)) := by
  rw [show 4*k+3=2*k+3+2*k by omega, run_add, run_add, ax_sweep]
  change (run 3 (a (xs k L) blank)).bind (run (2*k)) = _
  rw [aempty]
  change run (2*k) (b (xs k L) (ys 2 blank)) = _
  rw [bx_sweep, ys_add]

theorem b3_evenY (L W : Stream) :
    run 16 (b (bits [false,false,false,true] L) (ys 2 W)) =
      some (b L (xs 3 W)) := rfl

theorem b3_zero (L W : Stream) :
    run 14 (b (bits [false,false,false,true] L) (cons false W)) =
      some (b L (xs 2 (cons false W))) := rfl

#print axioms a3
#print axioms a1
#print axioms a2
#print axioms aterm0
#print axioms aterm2
#print axioms b3_evenY
#print axioms b3_zero

-- Pair removal is source-exact for arbitrary left and right infinite tails.
def G2 (s : Stream) : Stream := bits [false,false,true] s
def g2s : Nat → Stream → Stream
  | 0,s => s
  | n+1,s => G2 (g2s n s)
def outPair (s : Stream) : Stream := ys 2 (xs 2 s)
def outs : Nat → Stream → Stream
  | 0,s => s
  | n+1,s => outPair (outs n s)

theorem g2s_comm (n : Nat) (s : Stream) :
    g2s n (G2 s) = G2 (g2s n s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [g2s]; rw [ih]

theorem outs_comm (n : Nat) (s : Stream) :
    outs n (outPair s) = outPair (outs n s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [outs]; rw [ih]

theorem b22 (L R : Stream) :
    run 6 (b (G2 (G2 L)) R) = some (b L (outPair R)) := rfl

theorem b22_sweep (h : Nat) (L R : Stream) :
    run (6*h) (b (g2s (2*h) L) R) = some (b L (outs h R)) := by
  induction h generalizing R with
  | zero => rfl
  | succ h ih =>
    rw [show 6*(h+1)=6+6*h by omega, show 2*(h+1)=2*h+2 by omega, run_add]
    change (run 6 (b (G2 (G2 (g2s (2*h) L))) R)).bind (run (6*h)) = _
    rw [b22]
    change run (6*h) (b (g2s (2*h) L) (outPair R)) = _
    rw [ih, outs_comm]; rfl

theorem remove_even_deposit (h p : Nat) (L R : Stream) :
    run (6*h+2*p) (b (g2s (2*h) (xs p L)) R) =
      some (b L (ys (2*p) (outs h R))) := by
  rw [run_add, b22_sweep]; exact bx_sweep p L (outs h R)

theorem remove_odd_deposit (h : Nat) (L R : Stream) :
    run (6*h+4) (b (g2s (2*h) (G2 (cons false L))) R) =
      some (b L (xs 2 (outs h R))) := by
  rw [run_add, b22_sweep]
  rfl

-- A sequence of 3-contractions with effective leading X run 3.
theorem triple_sweep (q : Nat) (L W : Stream) :
    run (15*q) (a L (xs 3 (ys (3*q) W))) =
      some (a (g2s q L) (xs 3 W)) := by
  induction q generalizing L with
  | zero => rfl
  | succ q ih =>
    rw [show 15*(q+1)=15+15*q by omega, show 3*(q+1)=3+3*q by omega,
      ← ys_add, run_add]
    change (run 15 (a L (xs 3 (ys 3 (ys (3*q) W))))).bind (run (15*q)) = _
    rw [a3 1]
    change run (15*q) (a (G2 L) (xs 3 (ys (3*q) W))) = _
    rw [ih, g2s_comm]; rfl

theorem even_deposit_count (q r m : Nat) (hr : r < 3)
    (hm : m = 3*q+r) (he : m%2=0) :
    (q + if r=1 then 1 else 0)%2=0 := by
  by_cases h : r=1
  · simp [h]; omega
  · simp [h]; omega

#print axioms remove_even_deposit
#print axioms remove_odd_deposit
#print axioms triple_sweep
#print axioms even_deposit_count

end H231
