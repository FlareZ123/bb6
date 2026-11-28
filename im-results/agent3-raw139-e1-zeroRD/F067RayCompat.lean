import F067RayAtoms
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent3F067
open BB6BlockFAR
local notation "ℕ" => Nat
abbrev cfg_F := F
abbrev cfg_AR := AR
abbrev target_tm := machine
abbrev bumpHead := bump
abbrev step := primStep
abbrev rule_F_nil := f_nil
abbrev rule_F_zero_nil := f_zero_nil
abbrev rule_F_zero_zero := f_zero_zero
abbrev rule_F_zero_one := f_zero_one
abbrev rule_F_zero_add_two := f_zero_big
abbrev rule_F_two := f_two
abbrev rule_F_add_three := f_big
abbrev rule_AR_nil := ar_nil
abbrev rule_AR_nil_zero := ar_nil_zero
abbrev rule_AR_zero_zero := ar_zero_zero
abbrev rule_AR_one_zero := ar_one_zero
abbrev rule_AR_add_two_zero := ar_big_zero
abbrev rule_AR_one_nil := ar_one_nil
abbrev rule_AR_one_cons := ar_one_cons
abbrev rule_AR_add_two := ar_big
abbrev ReachesIn (M : Table) (n : Nat) (s t : Prim) := run M n s = some t
notation:50 s " [" m "]⊢^{" n "}" t:51 => ReachesIn m n s t
namespace ReachesIn
theorem zero (M : Table) (s : Prim) : ReachesIn M 0 s s := rfl
theorem trans {M : Table} {s t u : Prim} {n m : Nat} (h : ReachesIn M n s t) (g : ReachesIn M m t u) : ReachesIn M (n+m) s u := by
  unfold ReachesIn at *
  rw [run_add,h]; exact g
end ReachesIn
theorem countedCast {M : Table} {s t : Prim} {n m : Nat} (h : ReachesIn M n s t) (he : n=m) : ReachesIn M m s t := he ▸ h
theorem countedPrepend {M : Table} {s t u : Prim} {n total : Nat} (h : ReachesIn M n s t) (hle : n ≤ total) (hrest : ReachesIn M (total-n) t u) : ReachesIn M total s u := countedCast (ReachesIn.trans h hrest) (by omega)
macro "exact_counted" h:term : tactic => `(tactic| first | exact $h | (refine countedCast $h ?_; omega))
inductive StackMode where
 | F | AR
 deriving DecidableEq, Repr
def evalStackCfg : StackMode → List Nat → List Nat → Prim
 | .F,L,R => F L R
 | .AR,L,R => AR L R
@[simp] theorem evalStackCfg_F (L R : List Nat) : evalStackCfg .F L R = F L R := rfl
@[simp] theorem evalStackCfg_AR (L R : List Nat) : evalStackCfg .AR L R = AR L R := rfl
theorem rule_F_one_halt (L R : List Nat) : ∃ cfg, (cfg_F (1::L) R) [target_tm]⊢^{3} cfg ∧ (step target_tm cfg).isNone := ⟨halt L R, f_one L R, rfl⟩
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0,x => x
  | n+1,x => iter f n (f x)
notation:max f:arg "^[" n "]" => iter f n
namespace Function
@[simp] theorem iterate_zero_apply {α : Type} (f : α → α) (x : α) : f^[0] x = x := rfl
theorem iterate_zero {α : Type} (f : α → α) : f^[0] = id := rfl
theorem iterate_succ_apply {α : Type} (f : α → α) (n : Nat) (x : α) : f^[n+1] x = f^[n] (f x) := rfl
theorem iterate_succ_apply' {α : Type} (f : α → α) (n : Nat) (x : α) : f^[n+1] x = f (f^[n] x) := by
 induction n generalizing x with
 | zero => rfl
 | succ n ih => exact ih (f x)
theorem iterate_add_apply {α : Type} (f : α → α) (m n : Nat) (x : α) : f^[m+n] x = f^[m] (f^[n] x) := by
 induction n generalizing x with
 | zero => rfl
 | succ n ih => exact ih (f x)
end Function
end BB6.Agent3F067
namespace List
theorem replicate_add {α : Type} (a : α) (m n : Nat) : replicate (m+n) a = replicate m a ++ replicate n a := by
 induction m with
 | zero => simp
 | succ m ih => rw [Nat.succ_add,replicate_succ,ih,replicate_succ];rfl
end List
