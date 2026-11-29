import SweepPumping
set_option maxRecDepth 100000
namespace BB6.Agent24Raw45CounterPump
open BB6Coverage BB6Coverage.Agent31Pump

/-- Framed binary counter: a zero block resets the consumed unary prefix,
    and a one block extends it. Induction counts the entire binary traversal. -/
def cost (resetCost : Nat → Nat) (putCost : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2*cost resetCost putCost n+resetCost n+putCost

theorem counter (p : PartialMachine) (A : Nat → List Bool → Z0) (Z I : List Bool)
    (resetCost : Nat → Nat) (putCost : Nat)
    (reset : ∀ n R, run0 p (resetCost n) (A n (Z++R)) = some (A 0 (rep Z n++I++R)))
    (put1 : ∀ n R, run0 p putCost (A n (I++R)) = some (A (n+1) R))
    (n : Nat) (R : List Bool) :
    run0 p (cost resetCost putCost n) (A 0 (rep Z n++R)) = some (A n R) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (Z++R)
    have e : rep Z (n+1)++R = rep Z n++(Z++R) := by
      rw [← List.append_assoc,rep_snoc];rfl
    rw [← e] at h1
    have h2 := reset n R
    have h3 : run0 p (cost resetCost putCost n) (A 0 (rep Z n++I++R)) = some (A n (I++R)) := by
      simpa only [List.append_assoc] using ih (I++R)
    have h4 := put1 n R
    have H := join0 (join0 (join0 h1 h2) h3) h4
    have t : cost resetCost putCost n+resetCost n+cost resetCost putCost n+putCost=cost resetCost putCost (n+1) := by simp only [cost];omega
    simpa only [t] using H
#print axioms counter
end BB6.Agent24Raw45CounterPump
