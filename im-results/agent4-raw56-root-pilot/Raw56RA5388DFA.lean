import Std

namespace BB6.Agent4Raw56.RA5388DFA
abbrev S := Fin 33
abbrev R := Fin 6

def z : S → S := fun s => (#[0,3,5,4,4,7,9,11,4,14,15,17,19,4,4,21,19,4,13,11,24,17,25,4,4,11,24,29,30,4,11,32,11] : Array S)[s.val]!
def o : S → S := fun s => (#[2,4,6,4,4,8,10,12,13,4,16,18,8,20,4,22,23,4,4,12,4,18,8,26,27,28,20,4,8,18,31,8,22] : Array S)[s.val]!
def acc (r : R) (s : S) : Bool :=
  match s.val with
  | 0 => r == 1 || r == 2 || r == 4
  | 1 | 11 | 29 | 30 => r == 4
  | 3 => r == 1 || r == 2
  | 6 => r == 4
  | 7 => r == 0 || r == 1
  | 8 | 16 | 23 => r == 3
  | 14 => r == 0 || r == 5
  | 17 => r == 5
  | 21 => r == 4 || r == 5
  | _ => false

def pair (s : S) : S := z (o s)
def it (f : S → S) : Nat → S → S
  | 0,s => s
  | n+1,s => f (it f n s)
def read : List Bool → S
  | [] => 0
  | false::L => z (read L)
  | true::L => o (read L)
def good (r : R) (L : List Bool) : Prop := acc r (read L) = true

def residue (n : Nat) : R := ⟨n % 6, Nat.mod_lt _ (by decide)⟩
def growR (k : Nat) (odd : Bool) : R := residue (2*k+2+odd.toNat)
def finish (odd : Bool) (s : S) := if odd then s else z (z (o s))

theorem pair_period : ∀ s : S, it pair 5 s = it pair 2 s := by decide
theorem zero_period : ∀ s : S, it z 11 s = it z 5 s := by decide

theorem pair_period_all (k : Nat) (s : S) : it pair (k+5) s = it pair (k+2) s := by
  induction k with
  | zero => exact pair_period s
  | succ k ih => simpa only [Nat.succ_add,it] using congrArg pair ih

theorem zero_period_all (k : Nat) (s : S) : it z (k+11) s = it z (k+5) s := by
  induction k with
  | zero => exact zero_period s
  | succ k ih => simpa only [Nat.succ_add,it] using congrArg z ih

theorem growR_period (k : Nat) (b : Bool) : growR (k+3) b = growR k b := by
  apply Fin.ext
  simp [growR,residue]
  omega

theorem scanR_period (r : R) (k : Nat) : residue (r.val+5+(k+6)) = residue (r.val+5+k) := by
  apply Fin.ext
  simp [residue]
  omega

def grow0 (k : Nat) (b : Bool) (s : S) : Prop :=
  acc (growR k b) (z (z (z s))) = true →
  acc 4 (finish b (it pair k (z (o (o (o s)))))) = true
instance (k : Nat) (b : Bool) (s : S) : Decidable (grow0 k b s) := by unfold grow0; infer_instance

def grow1 (k : Nat) (b : Bool) (s : S) : Prop :=
  acc (growR k b) (o s) = true →
  acc 4 (finish b (it pair k (z (z s)))) = true
instance (k : Nat) (b : Bool) (s : S) : Decidable (grow1 k b s) := by unfold grow1; infer_instance

def scan (r : R) (k : Nat) (s : S) : Prop :=
  acc r (pair (pair (it z k (o s)))) = true → acc (residue (r.val+5+k)) s = true
instance (r : R) (k : Nat) (s : S) : Decidable (scan r k s) := by unfold scan; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem grow0_small : ∀ (k : Fin 5) (b : Bool) (s : S), grow0 k.val b s := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem grow1_small : ∀ (k : Fin 5) (b : Bool) (s : S), grow1 k.val b s := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem scan_small : ∀ (r : R) (k : Fin 11) (s : S), scan r k.val s := by decide

theorem grow0_all (k : Nat) (b : Bool) (s : S) : grow0 k b s := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < 5
    · exact grow0_small ⟨k,h⟩ b s
    · have hk : k = (k-5)+5 := by omega
      have hp : k-3 = (k-5)+2 := by omega
      have he : growR k b = growR (k-3) b := by
        rw [← growR_period (k-3) b,show k-3+3=k by omega]
      have hf : it pair k (z (o (o (o s)))) = it pair (k-3) (z (o (o (o s)))) := by
        have h0 := pair_period_all (k-5) (z (o (o (o s))))
        rw [← hk,← hp] at h0
        exact h0
      unfold grow0 at *
      rw [he,hf]
      exact ih (k-3) (by omega)

theorem grow1_all (k : Nat) (b : Bool) (s : S) : grow1 k b s := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < 5
    · exact grow1_small ⟨k,h⟩ b s
    · have hk : k = (k-5)+5 := by omega
      have hp : k-3 = (k-5)+2 := by omega
      have he : growR k b = growR (k-3) b := by
        rw [← growR_period (k-3) b,show k-3+3=k by omega]
      have hf : it pair k (z (z s)) = it pair (k-3) (z (z s)) := by
        have h0 := pair_period_all (k-5) (z (z s))
        rw [← hk,← hp] at h0
        exact h0
      unfold grow1 at *
      rw [he,hf]
      exact ih (k-3) (by omega)

theorem scan_all (r : R) (k : Nat) (s : S) : scan r k s := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < 11
    · exact scan_small r ⟨k,h⟩ s
    · have hk : k = (k-11)+11 := by omega
      have hp : k-6 = (k-11)+5 := by omega
      have he : residue (r.val+5+k) = residue (r.val+5+(k-6)) := by
        rw [← scanR_period r (k-6),show k-6+6=k by omega]
      have hf : it z k (o s) = it z (k-6) (o s) := by
        have h0 := zero_period_all (k-11) (o s)
        rw [← hk,← hp] at h0
        exact h0
      unfold scan at *
      rw [he,hf]
      exact ih (k-6) (by omega)

set_option maxRecDepth 10000 in
theorem inc : ∀ (r : R) (s : S), acc r (z (z (o s))) = true → acc (r+1) (z (z s)) = true := by decide
set_option maxRecDepth 10000 in
theorem bad011 : ∀ (r : R) (s : S), acc r (z (o (o s))) = false := by decide
set_option maxRecDepth 10000 in
theorem bad0100 : ∀ (r : R) (s : S), acc r (z (o (z (z s)))) = false := by decide

theorem blank_zero : read [false] = read [] := by rfl

theorem entry : good 4 [false,false] := by rfl

#print axioms grow0_all
#print axioms grow1_all
#print axioms scan_all
#print axioms inc
#print axioms bad011
#print axioms bad0100
#print axioms entry
end BB6.Agent4Raw56.RA5388DFA
