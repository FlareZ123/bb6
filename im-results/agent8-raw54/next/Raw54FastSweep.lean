import Raw54FastStack
import Raw54SymbolicSweep
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent8Raw54.FastStack
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.SymbolicSweep

def unpack (n : Nat) : List Bool :=
  if n = 0 then [] else (n % 2 == 1) :: unpack (n/2)
termination_by n
decreasing_by omega

theorem pack_unpack (n : Nat) : pack (unpack n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [unpack]
    split
    · next h => simp [h,pack]
    · next h =>
      simp only [pack,ih (n/2) (by omega)]
      by_cases h₂ : n%2=1 <;> simp [h₂,Bool.toNat] <;> omega

def prepend (p : List Bool) (n : Nat) := pack p + 2^p.length*n

theorem pack_append (p t : List Bool) : pack (p++t) = prepend p (pack t) := by
  induction p with
  | nil => simp [pack,prepend]
  | cons b p ih => simp only [List.cons_append, pack, ih, prepend,List.length_cons,Nat.pow_succ,Nat.mul_add,Nat.mul_assoc]; rw [Nat.mul_left_comm 2 (2 ^ p.length) (pack t)]; omega

def repeatPrepend (p : List Bool) : Nat → Nat → Nat
  | 0,n => n
  | k+1,n => prepend p (repeatPrepend p k n)

theorem pack_rep_append (p t : List Bool) (k : Nat) : pack (rep p k ++ t) = repeatPrepend p k (pack t) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rep,List.append_assoc,pack_append,repeatPrepend,ih]

theorem prepend_rep (p : List Bool) (k n : Nat) : prepend (rep p k) n = repeatPrepend p k n := by
  have h := pack_rep_append p (unpack n) k
  simpa [pack_append,pack_unpack] using h

structure Transfer where
  right : Bool
  q : Fin 6
  lp : List Bool
  rp : List Bool
  I : List Bool
  O : List Bool
  n : Nat

def Transfer.sweep (d : Transfer) : Sweep := ⟨d.right,d.q,d.lp,d.rp,d.I,d.O,[.tailL],[.tailR],d.n⟩
def Transfer.src (d : Transfer) (k l r : Nat) : Cfg :=
  if d.right then ⟨d.q,prepend d.lp l,prepend d.rp (repeatPrepend d.I k r)⟩
  else ⟨d.q,prepend d.lp (repeatPrepend d.I k l),prepend d.rp r⟩
def Transfer.dst (d : Transfer) (k l r : Nat) : Cfg :=
  if d.right then ⟨d.q,prepend d.lp (repeatPrepend d.O k l),prepend d.rp r⟩
  else ⟨d.q,prepend d.lp l,prepend d.rp (repeatPrepend d.O k r)⟩

theorem fastSweep (p : PartialMachine) (d : Transfer)
    (h : symRun p d.n d.sweep.oneSrc = some d.sweep.oneDst) (k l r : Nat) :
    run p (d.n*k) (d.src k l r) = some (d.dst k l r) := by
  have h0 := Sweep.sound p d.sweep h k (unpack l) (unpack r)
  have h1 := (run_encode p (d.n*k) (eval k (unpack l) (unpack r) d.sweep.src)).symm.trans (congrArg (Option.map encode) h0)
  cases hd : d.right <;>
    simpa [Transfer.src,Transfer.dst,Transfer.sweep,Sweep.src,Sweep.dst,hd,encode,eval,eval_append,eval_bits,evalWord,List.append_assoc,pack_append,pack_rep_append,pack_unpack,prepend_rep] using h1

#print axioms fastSweep
end BB6.Agent8Raw54.FastStack
