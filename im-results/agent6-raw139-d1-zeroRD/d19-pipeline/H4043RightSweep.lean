import SweepPumping
import FARCheck

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H4043
open BB6Coverage BB6Coverage.Agent31Pump

def p : PartialMachine := FAR.fromCodes [7,22,11,3,14,24,19,13,2,14,16,20]

abbrev cfg (q : Fin 6) (l r : List Bool) : Z0 := ⟨q,l,r⟩

/-- Exact token grammar: any sequence of 1 and 01 blocks, i.e. a
word with no 00 ending in 1 (or empty). -/
inductive Token : List Bool → Prop where
  | nil : Token []
  | one {w} : Token w → Token (true::w)
  | zeroOne {w} : Token w → Token (false::true::w)

def scanCost : List Bool → Nat
  | [] => 0
  | true::w => 1 + scanCost w
  | false::w => 3 + scanCost w

/-- From D1, scan a token to the right, clearing the traversed cells;
the final cell is still 1. The two fixed blank cells have not yet
been traversed. The equality is uniform in both untouched tails. -/
theorem scan_token {w : List Bool} (hw : Token w) (L R : List Bool) :
    run0 p (scanCost w) (cfg 3 (true::L) (w++R)) =
      some (cfg 3 (true::List.replicate w.length false++L) R) := by
  induction hw generalizing L with
  | nil => rfl
  | @one w hw ih =>
    have h : run0 p 1 (cfg 3 (true::L) (true::(w++R))) =
      some (cfg 3 (true::false::L) (w++R)) := rfl
    have H := join0 h (ih (false::L))
    simpa only [scanCost,List.cons_append,List.length_cons,List.replicate_succ,
      List.replicate_add,List.append_assoc,List.singleton_append,
      Nat.add_comm w.length 1] using H
  | @zeroOne w hw ih =>
    have h : run0 p 4 (cfg 3 (true::L) (false::true::(w++R))) =
      some (cfg 3 (true::false::false::L) (w++R)) := rfl
    have H := join0 h (ih (false::false::L))
    simpa only [scanCost,List.cons_append,List.length_cons,List.replicate_succ,
      List.replicate_add,List.append_assoc,List.singleton_append,
      Nat.add_comm w.length 1,Nat.add_assoc] using H

/-- Complete fixed right turnaround after a token has been cleared. -/
theorem right_turn (L R : List Bool) :
    run0 p 21 (cfg 3 (true::false::false::false::false::false::L)
      (false::false::R)) =
      some (cfg 2 (false::true::true::true::true::L) (false::false::true::R)) := by
  rfl

/-- Any token of length k+4 is converted to a unary gap of length k.
Its internal arrangement influences only the exact running time.
This consumes the first double zero; the arbitrary right tail is
preserved, and an arbitrary left tail remains behind the gap. -/
theorem right_token {w : List Bool} (hw : Token w) (k : Nat)
    (hlen : w.length = k+4) (L R : List Bool) :
    run0 p (2 + scanCost w + 21)
      (cfg 2 (false::true::L) (w++false::false::R)) =
      some (cfg 2 (false::true::true::true::true::List.replicate k false++L)
        (false::false::true::R)) := by
  have h0 : run0 p 2 (cfg 2 (false::true::L) (w++false::false::R)) =
    some (cfg 3 (true::false::L) (w++false::false::R)) := rfl
  have h1 := scan_token hw (false::L) (false::false::R)
  have h2 := join0 h0 h1
  have he : List.replicate w.length false ++ false::L =
    false::false::false::false::false::(List.replicate k false++L) := by
    rw [hlen, Nat.add_comm k 4,List.replicate_add]
    simp only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append]
    -- Move the final zero past a unary word.
    induction k with
    | zero => rfl
    | succ k ih =>
      simpa only [List.replicate_succ,List.cons_append,List.cons.injEq] using ih
  rw [he] at h2
  exact join0 h2 (right_turn (List.replicate k false++L) R)

/-- Short left step consumes three zero cells and prepares the next
rightward token. -/
theorem left17 (L R : List Bool) :
    run0 p 17
      (cfg 2 (false::true::true::true::true::false::false::false::L)
        (false::false::R)) =
      some (cfg 2 (false::true::true::true::true::L)
        (true::true::false::true::true::R)) := rfl

#print axioms scan_token
#print axioms right_token
#print axioms left17
end BB6.Agent6H4043
