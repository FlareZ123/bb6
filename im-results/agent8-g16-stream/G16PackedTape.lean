import G16TapeKernel
import Init.Data.Nat.Bitwise.Lemmas

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace G16PackedTape
open BB6Coverage G16TapeKernel

def side (n : Nat) : Side := n.testBit

def packPush (b : Bool) (n : Nat) : Nat := 2*n+(if b then 1 else 0)

@[simp] theorem side_zero : side 0=zero := by funext i; simp [side,zero]

@[simp] theorem side_push (b : Bool) (n : Nat) : side (packPush b n)=push b (side n) := by
  funext i
  cases i with
  | zero => cases b <;> simp [side,packPush] <;> omega
  | succ i =>
    simp only [side,push,Nat.testBit_succ]
    have h : packPush b n/2=n := by cases b <;> simp [packPush] <;> omega
    rw [h]

@[simp] theorem side_pop (n : Nat) : side (n/2)=pop (side n) := by
  funext i
  exact Nat.testBit_div_two n i

structure P where
  q : Fin 6
  l : Nat
  r : Nat
  deriving DecidableEq, Repr

def unpack (p : P) : Z := ⟨p.q,side p.l,side p.r⟩

def moveP (v : Move) (p : P) : P :=
  if v.right then ⟨v.next,packPush v.write p.l,p.r/2⟩
  else ⟨v.next,p.l/2,packPush (p.l.testBit 0) (packPush v.write (p.r/2))⟩

theorem move_sound (v : Move) (p : P) : unpack (moveP v p)=move v (unpack p) := by
  cases v with
  | mk b d q =>
    cases d <;> simp only [moveP,move,Bool.false_eq_true,if_false,if_true,unpack,side_push,side_pop] <;> rfl

def stepP (m : Machine) (p : P) : Option P :=
  (m (p.q,p.r.testBit 0)).map (fun v => moveP v p)

def runP (m : Machine) : Nat → P → Option P
  | 0,p => some p
  | n+1,p => (stepP m p).bind (runP m n)

theorem step_sound (m : Machine) (p : P) :
    (stepP m p).map unpack=step m (unpack p) := by
  unfold stepP step
  change (Option.map (fun v => moveP v p) (m (p.q,p.r.testBit 0))).map unpack =
    Option.map (fun v => move v (unpack p)) (m (p.q,p.r.testBit 0))
  cases m (p.q,p.r.testBit 0) with
  | none => rfl
  | some v => exact congrArg some (move_sound v p)

theorem run_sound (m : Machine) (n : Nat) (p : P) :
    (runP m n p).map unpack=zrun m n (unpack p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [runP,zrun,← step_sound]
    cases h : stepP m p with
    | none => rfl
    | some q => exact ih q

theorem run_of_eq {m : Machine} {n : Nat} {p q : P}
    (h : runP m n p=some q) : zrun m n (unpack p)=some (unpack q) := by
  rw [← run_sound,h]; rfl

def packRep (b : Bool) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => packPush b (packRep b n x)

@[simp] theorem side_rep (b : Bool) (n x : Nat) :
    side (packRep b n x)=rep b n (side x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [packRep,rep_succ,ih]

/-- The blank-root target common to the sixteen G16 machines. -/
def startTarget (q : Fin 6) (fam : Bool) : P :=
  ⟨q,packRep true (if fam then 1 else 2) (packRep false 1
    (packRep true 4 (packRep false 1 (packRep true 6 (packRep false 1
    (packRep true 9 (packRep false 1 (packRep true 10 0)))))))),0⟩

theorem start_checked (m : Machine) (n : Nat) (q : Fin 6) (fam : Bool)
    (h : runP m n ⟨0,0,0⟩=some (startTarget q fam)) :
    zrun m n ⟨0,zero,zero⟩=some ⟨q,rep true (if fam then 1 else 2) (rep false 1
    (rep true 4 (rep false 1 (rep true 6 (rep false 1 (rep true 9
    (rep false 1 (rep true 10 zero)))))))),zero⟩ := by
  have hr := run_of_eq h
  simpa only [unpack,startTarget,side_rep,side_zero] using hr

#print axioms start_checked
#print axioms run_sound
end G16PackedTape
