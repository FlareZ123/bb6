import SweepPumping
import Lean.Elab.Tactic.Omega
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent40GenericNestedDrain
open BB6Coverage BB6Coverage.Agent31Pump

/-- A recursive block word terminated by a zero, above an arbitrary frame. -/
def blocks (P : List Bool) : Nat → List Bool → List Bool
  | 0,L => false::L
  | n+1,L => P++blocks P n L

/-- The recursive call occurs twice exactly when the returned marker is zero. -/
def clock (d f r a : Nat) (e : Bool) : Nat → Nat
  | 0 => a
  | n+1 => d+clock d f r a e n+(if e then 0 else f+clock d f r a e n)+r

structure Atoms (p : PartialMachine) (qC qD : Fin 6) (P Z : List Bool)
    (e : Bool) (d f r a : Nat) : Prop where
  descend : ∀ L R, run0 p d ⟨qC,P++L,R⟩ = some ⟨qC,L,e::(Z++R)⟩
  base : ∀ L R, run0 p a ⟨qC,false::L,R⟩ = some ⟨qD,R.headD false::false::L,R.tail⟩
  fill : ∀ L R, run0 p f ⟨qD,false::L,R⟩ = some ⟨qC,L,true::R⟩
  restore : ∀ L R, run0 p r ⟨qD,true::L,Z++R⟩ = some ⟨qD,R.headD false::(P++L),R.tail⟩

/-- The arbitrary-frame recursive grammar is a consequence of four finite
    local transition identities, not a sample of large configurations. -/
theorem drain {p qC qD P Z e d f r a} (h : Atoms p qC qD P Z e d f r a)
    (n : Nat) (L R : List Bool) :
    run0 p (clock d f r a e n) ⟨qC,blocks P n L,R⟩ =
      some ⟨qD,R.headD false::blocks P n L,R.tail⟩ := by
  induction n generalizing R with
  | zero => exact h.base L R
  | succ n ih =>
    cases e with
    | true =>
      have x := h.descend (blocks P n L) R
      have y := ih (true::(Z++R))
      have z := h.restore (blocks P n L) R
      have H := join0 (join0 x y) z
      rw [show clock d f r a true (n+1)=d+clock d f r a true n+r by simp [clock]]
      exact H
    | false =>
      have x := h.descend (blocks P n L) R
      have y := ih (false::(Z++R))
      have v := h.fill (blocks P n L) (Z++R)
      have w := ih (true::(Z++R))
      have z := h.restore (blocks P n L) R
      have H := join0 (join0 (join0 (join0 x y) v) w) z
      rw [show clock d f r a false (n+1)=d+clock d f r a false n+f+clock d f r a false n+r by simp [clock]; omega]
      exact H

def family (qD : Fin 6) (P L : List Bool) (n : Nat) : Z0 := ⟨qD,false::blocks P (n+1) L,[]⟩

def epochCost (d f r a x : Nat) (e : Bool) (n : Nat) : Nat := f+clock d f r a e (n+1)+x

theorem epoch {p qC qD P Z e d f r a} (h : Atoms p qC qD P Z e d f r a)
    (x : Nat) (extend : ∀ L, run0 p x ⟨qD,true::L,[]⟩ = some ⟨qD,false::(P++L),[]⟩)
    (L : List Bool) (n : Nat) :
    run0 p (epochCost d f r a x e n) (family qD P L n) = some (family qD P L (n+1)) := by
  exact join0 (join0 (h.fill (blocks P (n+1) L) []) (drain h (n+1) L [true])) (extend (blocks P (n+1) L))

theorem neverOfAtoms {p qC qD P Z e d f r a} (h : Atoms p qC qD P Z e d f r a)
    (entry x : Nat) (hf : 0 < f)
    (extend : ∀ L, run0 p x ⟨qD,true::L,[]⟩ = some ⟨qD,false::(P++L),[]⟩)
    (L : List Bool) (first : run0 p entry ⟨0,[],[]⟩ = some (family qD P L 0))
    (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p (family qD P L) entry (epochCost d f r a x e) first
    (by intro n; unfold epochCost; omega) (epoch h x extend L) m hm

/-- Closed form independent of the tape symbols and control labels. -/
theorem clock_linear (d f r a n : Nat) : clock d f r a true n = a+(d+r)*n := by
  induction n with
  | zero => simp [clock]
  | succ n ih => simp only [clock,ite_true,Nat.add_zero,ih,Nat.mul_succ]; omega

theorem clock_exponential (d f r a n : Nat) :
    clock d f r a false n+(d+f+r) = (a+d+f+r)*2^n := by
  induction n with
  | zero => simp [clock]; omega
  | succ n ih =>
    simp only [clock,Bool.false_eq_true,ite_false,Nat.pow_succ,← Nat.mul_assoc]
    omega

#print axioms drain
#print axioms neverOfAtoms
#print axioms clock_linear
#print axioms clock_exponential
end BB6.Agent40GenericNestedDrain
