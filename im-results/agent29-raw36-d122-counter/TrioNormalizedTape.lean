import SweepPumping
import TrioMacroModel

/-! Literal source transitions for the three D122 recursive evaluators.
The arbitrary-context windows clear the local boundary 1 before returning,
so every H call has one uniform state and head convention. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent7TrioTape
open BB6.Agent7TrioMacro
open BB6Coverage BB6Coverage.Agent31Pump
open Lean

syntax "bw" str : term
macro_rules
  | `(bw $s:str) => do
    let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else `(false)
    `([$xs.toArray,*])

inductive Variant where
  | i | ii | iii
  deriving DecidableEq, Repr

/-- Exact literals:
    I 1RB0LF_1RC0RB_0RD0RF_0LD1RE_1LA---_1LA0LF
    II 1RB0LF_1RC0RB_0RD0RF_0LD1RE_1LF---_1LA0LF
    III 1RB0LE_1RC0RB_0RD0RE_0LD1RE_1LA1RF_0LA---
    The outer none is the sole unassigned transition. -/
def table (v : Variant) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => match v with | .i => some (some ⟨false,false,5⟩) | .ii => some (some ⟨false,false,5⟩) | .iii => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => match v with | .i => some (some ⟨false,true,5⟩) | .ii => some (some ⟨false,true,5⟩) | .iii => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => match v with | .i => some (some ⟨true,false,0⟩) | .ii => some (some ⟨true,false,5⟩) | .iii => some (some ⟨true,false,0⟩)
  | 4,true => match v with | .i => none | .ii => none | .iii => some (some ⟨true,true,5⟩)
  | 5,false => match v with | .i => some (some ⟨true,false,0⟩) | .ii => some (some ⟨true,false,0⟩) | .iii => some (some ⟨false,false,0⟩)
  | 5,true => match v with | .i => some (some ⟨false,false,5⟩) | .ii => some (some ⟨false,false,5⟩) | .iii => none
  | _,_ => none

def f : Variant → Fin 6
  | .i | .ii => 5
  | .iii => 4

def cost : Variant → Nat → Nat → Nat
  | .i, a, _ | .ii, a, _ => a
  | .iii, _, b => b

abbrev Ray := Nat → Bool

structure Tape where
  q : Fin 6
  l : Ray
  r : Ray

def lCfg (q : Fin 6) (L R : Ray) : Tape := ⟨q,L,R⟩
def rCfg (q : Fin 6) (L R : Ray) : Tape := ⟨q,push (R 0) L,tail R⟩

def move (mv : Move) (z : Tape) : Tape :=
  if mv.right then ⟨mv.next,push (z.r 0) (push mv.write (tail z.l)),tail z.r⟩
  else ⟨mv.next,tail z.l,push mv.write z.r⟩

def step (v : Variant) (z : Tape) : Option Tape :=
  ((table v (z.q,z.l 0)).bind id).map (fun mv => move mv z)

def run (v : Variant) : Nat → Tape → Option Tape
  | 0,z => some z
  | n+1,z => (step v z).bind (run v n)

theorem run_add (v : Variant) (n k : Nat) (z : Tape) :
    run v (n+k) z = (run v n z).bind (run v k) := by
  induction n generalizing z with
  | zero => simp [run]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [run]
    cases step v z with
    | none => rfl
    | some z => exact ih z

theorem join {v : Variant} {a b c : Tape} {n k : Nat}
    (h : run v n a = some b) (g : run v k b = some c) :
    run v (n+k) a = some c := by rw [run_add,h]; exact g

def Live (v : Variant) (a b : Tape) : Prop :=
  ∃ n, 0 < n ∧ run v n a = some b

theorem live_join {v : Variant} {a b c : Tape}
    (h : Live v a b) (g : Live v b c) : Live v a c := by
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨k,hk,g⟩ := g
  exact ⟨n+k,by omega,join h g⟩

theorem base00 (v : Variant) (L R : Ray) :
    run v 6 (rCfg 2 (prepend (bw "1") L) (prepend (bw "00") R)) =
      some (lCfg (f v) L (prepend (bw "010") R)) := by cases v <;> rfl

theorem base010 (v : Variant) (L R : Ray) :
    run v 6 (rCfg 2 (prepend (bw "1") L) (prepend (bw "010") R)) =
      some (lCfg (f v) L (prepend (bw "0101") R)) := by cases v <;> rfl

theorem base110 (v : Variant) (L R : Ray) :
    run v (cost v 4 6) (rCfg 2 (prepend (bw "1") L) (prepend (bw "110") R)) =
      some (lCfg (f v) L (prepend (bw "0100") R)) := by cases v <;> rfl

theorem enter0 (v : Variant) (L R : Ray) :
    run v 5 (rCfg 2 (prepend (bw "1") L) (prepend (bw "100") R)) =
      some (rCfg 2 (prepend (bw "1011") L) R) := by cases v <;> rfl

theorem enter1 (v : Variant) (L R : Ray) :
    run v 6 (rCfg 2 (prepend (bw "1") L) (prepend (bw "1010") R)) =
      some (rCfg 2 (prepend (bw "10011") L) R) := by cases v <;> rfl

theorem enter2 (v : Variant) (L R : Ray) :
    run v 7 (rCfg 2 (prepend (bw "1") L) (prepend (bw "10110") R)) =
      some (rCfg 2 (prepend (bw "100011") L) R) := by cases v <;> rfl

theorem exit0 (v : Variant) (L R : Ray) :
    run v (cost v 3 5) (lCfg (f v) (prepend (bw "011") L) (prepend (bw "0") R)) =
      some (lCfg (f v) L (prepend (bw "0010") R)) := by cases v <;> rfl

theorem reenter1 (v : Variant) (L R : Ray) :
    run v 4 (lCfg (f v) (prepend (bw "0011") L) (prepend (bw "0") R)) =
      some (rCfg 2 (prepend (bw "10111") L) R) := by cases v <;> rfl

theorem reenter2 (v : Variant) (L R : Ray) :
    run v 4 (lCfg (f v) (prepend (bw "00011") L) (prepend (bw "0") R)) =
      some (rCfg 2 (prepend (bw "101011") L) R) := by cases v <;> rfl

theorem exit1 (v : Variant) (L R : Ray) :
    run v (cost v 4 8) (lCfg (f v) (prepend (bw "0111") L) (prepend (bw "0") R)) =
      some (lCfg (f v) L (prepend (bw "00010") R)) := by cases v <;> rfl

theorem exit2 (v : Variant) (L R : Ray) :
    run v (cost v 5 7) (lCfg (f v) (prepend (bw "01011") L) (prepend (bw "0") R)) =
      some (lCfg (f v) L (prepend (bw "001010") R)) := by cases v <;> rfl

theorem rootEnter (v : Variant) (L R : Ray) :
    run v 3 (lCfg 0 (prepend (bw "0") L) (prepend (bw "10") R)) =
      some (rCfg 2 (prepend (bw "101") L) R) := by cases v <;> rfl

theorem frameEnter (v : Variant) (L R : Ray) :
    run v 5 (rCfg 2 L (prepend (bw "100") R)) =
      some (rCfg 2 (prepend (bw "101") L) R) := by cases v <;> rfl

theorem frameExit0 (v : Variant) (L R : Ray) :
    run v 2 (lCfg (f v) (prepend (bw "01") L) (prepend (bw "0") R)) =
      some (lCfg (f v) L (prepend (bw "010") R)) := by cases v <;> rfl

theorem frameExit (v : Variant) (L R : Ray) :
    run v (cost v 3 5) (lCfg (f v) (prepend (bw "101") L) (prepend (bw "0") R)) =
      some (lCfg (f v) L (prepend (bw "0100") R)) := by cases v <;> rfl

theorem rootExit (v : Variant) (L R : Ray) :
    run v 1 (lCfg (f v) (prepend (bw "0") L) R) =
      some (lCfg 0 L (prepend (bw "1") R)) := by cases v <;> rfl

/-- Normalized local call: starting C on the right suffix with boundary 1,
    return in f on the first cell of the arbitrary left ray after clearing
    that boundary. -/
def HCall (v : Variant) (s t : Ray) : Prop :=
  ∀ L, Live v (rCfg 2 (push true L) s) (lCfg (f v) L (push false t))

theorem h00 (v : Variant) (R : Ray) :
    HCall v (prepend (bw "00") R) (prepend (bw "10") R) := by
  intro L
  exact ⟨6,by decide,base00 v L R⟩

theorem h010 (v : Variant) (R : Ray) :
    HCall v (prepend (bw "010") R) (prepend (bw "101") R) := by
  intro L
  exact ⟨6,by decide,base010 v L R⟩

theorem h110 (v : Variant) (R : Ray) :
    HCall v (prepend (bw "110") R) (prepend (bw "100") R) := by
  intro L
  exact ⟨cost v 4 6,by cases v <;> decide,base110 v L R⟩

theorem h100 (v : Variant) (R S : Ray) (h : HCall v R S) :
    HCall v (prepend (bw "100") R) (prepend (bw "010") S) := by
  intro L
  obtain ⟨n,hn,hh⟩ := h (prepend (bw "011") L)
  exact ⟨5+n+cost v 3 5,by omega,join (join (enter0 v L R) hh) (exit0 v L S)⟩

theorem h1010 (v : Variant) (R S T : Ray) (h : HCall v R S) (g : HCall v S T) :
    HCall v (prepend (bw "1010") R) (prepend (bw "0010") T) := by
  intro L
  obtain ⟨n,hn,hh⟩ := h (prepend (bw "0011") L)
  obtain ⟨k,hk,gg⟩ := g (prepend (bw "0111") L)
  exact ⟨6+n+4+k+cost v 4 8,by omega,
    join (join (join (join (enter1 v L R) hh) (reenter1 v L S)) gg) (exit1 v L T)⟩

theorem h10110 (v : Variant) (R S T : Ray) (h : HCall v R S) (g : HCall v S T) :
    HCall v (prepend (bw "10110") R) (prepend (bw "01010") T) := by
  intro L
  obtain ⟨n,hn,hh⟩ := h (prepend (bw "00011") L)
  obtain ⟨k,hk,gg⟩ := g (prepend (bw "01011") L)
  exact ⟨7+n+4+k+cost v 5 7,by omega,
    join (join (join (join (enter2 v L R) hh) (reenter2 v L S)) gg) (exit2 v L T)⟩

theorem prepend_append {α : Type} (u w : List α) (s : Nat → α) :
    prepend (u++w) s = prepend u (prepend w s) := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,prepend,ih]

def tokenBits : Digit → List Bool
  | .zero => bw "0"
  | .one => bw "10"
  | .two => bw "110"

def bitAt : Nat → Stream → Bool
  | 0,s => match s 0 with | .zero => false | _ => true
  | n+1,s => match s 0 with
    | .zero => bitAt n (tail s)
    | .one => match n with | 0 => false | j+1 => bitAt j (tail s)
    | .two => match n with | 0 => true | 1 => false | j+2 => bitAt j (tail s)

def bits (s : Stream) : Ray := fun n => bitAt n s

theorem bits_push (x : Digit) (s : Stream) :
    bits (push x s) = prepend (tokenBits x) (bits s) := by
  funext n
  cases x <;> cases n <;> try rfl
  all_goals rename_i n; cases n <;> try rfl
  all_goals rename_i n; cases n <;> rfl

theorem bits_prepend (w : List Digit) (s : Stream) :
    bits (prepend w s) = prepend (w.flatMap tokenBits) (bits s) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [prepend,List.flatMap_cons,bits_push,ih,prepend_append]

def raise : Digit → Digit
  | .zero => .one
  | .one | .two => .two

def up (s : Stream) : Stream := push (raise (s 0)) (tail s)
def Leading (s : Stream) : Prop := s 0 ≠ .two

theorem bits_up (s : Stream) (hs : Leading s) :
    bits (up s) = push true (bits s) := by
  have e : bits s = prepend (tokenBits (s 0)) (bits (tail s)) := by
    rw [← bits_push,push_tail]
  unfold up
  rw [bits_push,e]
  cases h : s 0 with
  | zero => rfl
  | one => rfl
  | two => exact False.elim (hs h)

def zeros : Ray := fun _ => false

theorem push_zero_ray : push false zeros = zeros := by
  funext n
  cases n <;> rfl

theorem bits_zero : bits zeroStream = zeros := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def repeatWord (w : List Bool) : Nat → Ray → Ray
  | 0,R => R
  | n+1,R => prepend w (repeatWord w n R)

theorem repeat_snoc (w : List Bool) (n : Nat) (R : Ray) :
    repeatWord w n (prepend w R) = repeatWord w (n+1) R := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [repeatWord,ih]

theorem enter_frames (v : Variant) (p : Nat) (L R : Ray) :
    run v (5*p) (rCfg 2 L (repeatWord (bw "100") p R)) =
      some (rCfg 2 (repeatWord (bw "101") p L) R) := by
  induction p generalizing L with
  | zero => rfl
  | succ p ih =>
    have h := frameEnter v L (repeatWord (bw "100") p R)
    have g := ih (prepend (bw "101") L)
    have H := join h g
    rw [repeat_snoc] at H
    rw [show 5*(p+1)=5+5*p by omega]
    exact H

theorem exit_frames (v : Variant) (p : Nat) (L R : Ray) :
    run v (cost v 3 5*p) (lCfg (f v) (repeatWord (bw "101") p L) (push false R)) =
      some (lCfg (f v) L (repeatWord (bw "010") p (push false R))) := by
  induction p generalizing R with
  | zero => rfl
  | succ p ih =>
    have h := frameExit v (repeatWord (bw "101") p L) R
    have g := ih (prepend (bw "100") R)
    have H := join h g
    change run v (cost v 3 5+cost v 3 5*p) _ =
      some (lCfg (f v) L (repeatWord (bw "010") p (prepend (bw "010") (push false R)))) at H
    rw [repeat_snoc] at H
    rw [Nat.mul_succ,Nat.add_comm (cost v 3 5*p)]
    exact H

theorem rotate10 (p : Nat) (R : Ray) :
    prepend (bw "10") (repeatWord (bw "010") p R) =
      repeatWord (bw "100") p (prepend (bw "10") R) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change prepend (bw "100") (prepend (bw "10") (repeatWord (bw "010") p R)) =
      prepend (bw "100") (repeatWord (bw "100") p (prepend (bw "10") R))
    rw [ih]

def rootCore (p : Nat) (s : Ray) : Tape :=
  lCfg 0 zeros (prepend (bw "10") (repeatWord (bw "100") p s))

/-- A successful normalized H call advances the exact original root by
    one complete return. No bounded orbit premise. -/
theorem root_return (v : Variant) (p : Nat) (s t : Ray) (h : HCall v s t) :
    Live v (rootCore p s) (rootCore p (prepend (bw "10") t)) := by
  have h0 := rootEnter v zeros (repeatWord (bw "100") p s)
  change run v 3 (lCfg 0 (push false zeros) _) = _ at h0
  rw [push_zero_ray] at h0
  have h1 := enter_frames v p (prepend (bw "101") zeros) s
  rw [repeat_snoc] at h1
  obtain ⟨n,hn,h2⟩ := h (prepend (bw "01") (repeatWord (bw "101") p zeros))
  have h3 := frameExit0 v (repeatWord (bw "101") p zeros) t
  have h4 := exit_frames v p zeros (prepend (bw "10") t)
  change run v (cost v 3 5*p) _ =
    some (lCfg (f v) zeros (repeatWord (bw "010") p (prepend (bw "010") t))) at h4
  rw [repeat_snoc] at h4
  have h5 := rootExit v zeros (repeatWord (bw "010") (p+1) t)
  change run v 1 (lCfg (f v) (push false zeros) _) = _ at h5
  rw [push_zero_ray] at h5
  have H := join (join (join (join (join h0 h1) h2) h3) h4) h5
  have eq : push true (repeatWord (bw "010") (p+1) t) =
      prepend (bw "10") (repeatWord (bw "100") p (prepend (bw "10") t)) := by
    change prepend (bw "10") (prepend (bw "10") (repeatWord (bw "010") p t)) = _
    rw [rotate10]
  rw [eq] at H
  exact ⟨_,by omega,H⟩

def root (p : Nat) (s : Stream) : Tape := rootCore p (prepend (bw "010") (bits s))

/-- Two authentic root returns realize G=K∘up. -/
theorem two_returns (v : Variant) (p : Nat) (s mid t : Stream)
    (hs : Leading s)
    (h1 : HCall v (bits (up s)) (bits mid))
    (h2 : HCall v (bits mid) (bits t)) :
    Live v (root p s) (root (p+1) t) := by
  have a := root_return v p _ _ (h010 v (bits s))
  rw [bits_up s hs] at h1
  have b := root_return v p _ _ (h1010 v (push true (bits s)) (bits mid) (bits t) h1 h2)
  have H := live_join a b
  change Live v (root p s)
    (lCfg 0 zeros (prepend (bw "10") (repeatWord (bw "100") p
      (prepend (bw "100") (prepend (bw "010") (bits t)))))) at H
  rw [repeat_snoc] at H
  exact H

def blankRay : Tape := lCfg 0 zeros zeros

theorem seed (v : Variant) :
    run v (cost v 10 12) blankRay = some (root 0 zeroStream) := by
  unfold root rootCore
  rw [bits_zero]
  cases v <;> rfl

-- The exact ray runner is a quotient of the original zipper, not a copied
-- machine assumption. All compatible completions agree on every defined step.
def ray (l : List Bool) : Ray := fun n => l.getD n false
def liftZ (z : Z0) : Tape := ⟨z.q,ray z.l,ray z.r⟩

theorem ray_cons (b : Bool) (l : List Bool) : ray (b::l) = push b (ray l) := by
  funext n
  cases n <;> rfl

theorem ray_tail (l : List Bool) : ray l.tail = tail (ray l) := by
  funext n
  exact Agent50Zipper.getD_tail l n

theorem ray_head (l : List Bool) : ray l 0 = l.headD false := by cases l <;> rfl

theorem lift_move (mv : Move) (z : Z0) : liftZ (move0 mv z) = move mv (liftZ z) := by
  cases hr : mv.right <;> simp [liftZ,move0,move,hr,ray_cons,ray_tail,ray_head]

theorem lift_step (v : Variant) (z : Z0) :
    (step0 (table v) z).map liftZ = step v (liftZ z) := by
  unfold step0 step
  change (((table v (z.q,z.l.headD false)).bind id).map (fun mv => move0 mv z)).map liftZ =
    ((table v (z.q,ray z.l 0)).bind id).map (fun mv => move mv (liftZ z))
  rw [ray_head]
  cases h : (table v (z.q,z.l.headD false)).bind id with
  | none => rfl
  | some mv => simp [lift_move]

theorem lift_run (v : Variant) (n : Nat) (z : Z0) :
    (run0 (table v) n z).map liftZ = run v n (liftZ z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [run0,run,← lift_step]
    cases h : step0 (table v) z with
    | none => rfl
    | some zz => exact ih zz

theorem lift_blank : liftZ ⟨0,[],[]⟩ = blankRay := rfl

theorem never_of_ray (v : Variant) (h : ∀ n, ∃ z, run v n blankRay = some z)
    (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro n
  obtain ⟨z,hz⟩ := h n
  have H : ((Agent50Zipper.zrun (table v) n start).map project).map liftZ = some z := by
    rw [run_project,lift_run,lift_blank]
    exact hz
  cases hr : Agent50Zipper.zrun (table v) n start with
  | none => simp [hr] at H
  | some zz =>
    have H' := Agent50Zipper.zrun_sound (table v) m hm n start zz hr
    rw [start_embed] at H'
    simp [H']

#print axioms h1010
#print axioms h10110
#print axioms two_returns
#print axioms never_of_ray
end BB6.Agent7TrioTape
