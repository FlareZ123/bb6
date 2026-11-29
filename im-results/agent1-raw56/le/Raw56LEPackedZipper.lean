import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent11Raw56.Packed
open BB6Coverage BB6Coverage.Agent31Pump

def enc : List Bool → Nat
  | [] => 1
  | b::bs => 2*enc bs + b.toNat

theorem enc_pos (l : List Bool) : 0 < enc l := by
  induction l with
  | nil => decide
  | cons b l ih => simp only [enc]; omega

def head (n : Nat) : Bool := n != 1 && n % 2 == 1
def tail (n : Nat) : Nat := if n = 1 then 1 else n / 2
def push (b : Bool) (n : Nat) := 2*n+b.toNat

theorem head_enc (l : List Bool) : head (enc l) = l.headD false := by
  cases l with
  | nil => rfl
  | cons b l =>
    have hp := enc_pos l
    cases b <;> simp [head,enc,Bool.toNat] <;> omega

theorem tail_enc (l : List Bool) : tail (enc l) = enc l.tail := by
  cases l with
  | nil => rfl
  | cons b l =>
    have hp := enc_pos l
    have h0 : 2*enc l ≠ 0 := by omega
    cases b <;> simp [tail,enc,Bool.toNat,h0] <;> omega

theorem push_enc (b : Bool) (l : List Bool) : push b (enc l) = enc (b::l) := rfl

structure PZ where
  q : Fin 6
  l : Nat
  r : Nat
  deriving DecidableEq, Repr

def pack (z : Z0) : PZ := ⟨z.q,enc z.l,enc z.r⟩
def pmove (m : Move) (z : PZ) : PZ :=
  if m.right then ⟨m.next,push (head z.r) (push m.write (tail z.l)),tail z.r⟩
  else ⟨m.next,tail z.l,push m.write z.r⟩
def pstep (p : PartialMachine) (z : PZ) : Option PZ :=
  ((p (z.q,head z.l)).bind id).map (fun m => pmove m z)
def prun (p : PartialMachine) : Nat → PZ → Option PZ
  | 0,z => some z
  | n+1,z => (pstep p z).bind (prun p n)

theorem pack_move (m : Move) (z : Z0) : pmove m (pack z) = pack (move0 m z) := by
  cases h : m.right <;> simp [pmove,pack,move0,head_enc,tail_enc,push_enc,h]

theorem pack_step (p : PartialMachine) (z : Z0) : pstep p (pack z) = (step0 p z).map pack := by
  simp only [pstep,pack,head_enc,step0]
  cases (p (z.q,z.l.headD false)).bind id with
  | none => rfl
  | some m => exact congrArg some (pack_move m z)

theorem pack_run (p : PartialMachine) (n : Nat) (z : Z0) : prun p n (pack z) = (run0 p n z).map pack := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [prun,run0,pack_step]
    cases step0 p z with
    | none => rfl
    | some w => exact ih w

theorem prun_add (p : PartialMachine) (n k : Nat) (z : PZ) : prun p (n+k) z = (prun p n z).bind (prun p k) := by
  induction n generalizing z with
  | zero => simp [prun]
  | succ n ih =>
    rw [Nat.succ_add,prun,prun]
    cases pstep p z <;> simp [ih]
theorem pjoin {p : PartialMachine} {n k : Nat} {a b c : PZ} (h : prun p n a = some b) (g : prun p k b = some c) : prun p (n+k) a = some c := by
  rw [prun_add,h]; exact g

#print axioms pack_run
end BB6.Agent11Raw56.Packed
