import PairedGapSweep
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

def bitN (b : Bool) : Nat := if b then 1 else 0
def packBits : List Bool → Nat
  | [] => 0
  | b::bs => bitN b + 2 * packBits bs
structure Packed where
  q : Q
  l : Nat
  r : Nat
deriving Repr, DecidableEq

def packCfg (c : Cfg) : Packed :=
  ⟨c.q,packBits c.l,bitN c.s + 2*packBits c.r⟩

def packedStep (v : Variant) (c : Packed) : Option Packed :=
  (table v c.q (c.r % 2 == 1)).map fun (w,d,q) =>
    if d then ⟨q,bitN w + 2*c.l,c.r/2⟩
    else ⟨q,c.l/2,c.l%2+2*(bitN w+2*(c.r/2))⟩

theorem packBits_head (L : List Bool) :
    packBits L % 2 = bitN (L.headD false) := by
  cases L with
  | nil => rfl
  | cons b bs => cases b <;> simp only [packBits,bitN,Bool.false_eq_true,ite_true,ite_false,List.headD_cons] <;> omega
theorem packBits_tail (L : List Bool) :
    packBits L / 2 = packBits L.tail := by
  cases L with
  | nil => rfl
  | cons b bs => cases b <;> simp only [packBits,bitN,Bool.false_eq_true,ite_true,ite_false,List.tail_cons] <;> omega
theorem packBits_decompose (L : List Bool) :
    bitN (L.headD false) + 2*packBits L.tail = packBits L := by
  cases L <;> rfl
theorem bitN_add_mod (b : Bool) (n : Nat) :
    (bitN b+2*n)%2 = bitN b := by
  cases b <;> simp [bitN] <;> omega
theorem bitN_add_div (b : Bool) (n : Nat) :
    (bitN b+2*n)/2 = n := by
  cases b <;> simp [bitN] <;> omega
theorem bitN_bool (b : Bool) : (bitN b == 1) = b := by cases b <;> rfl

theorem packed_step (v : Variant) (c : Cfg) :
    packedStep v (packCfg c) = (step v c).map packCfg := by
  rcases c with ⟨q,l,s,r⟩
  simp only [packedStep,packCfg,bitN_add_mod,bitN_add_div,bitN_bool,
    packBits_head,packBits_tail,step,stepWith]
  cases h : table v q s with
  | none => rfl
  | some z =>
    rcases z with ⟨w,d,q'⟩
    cases d <;> simp only [Option.map_some,ite_true,ite_false,Bool.false_eq_true,
      packCfg,packBits,packBits_decompose]

def pRun (v : Variant) : Nat → Packed → Option Packed
  | 0,c => some c
  | n+1,c => (packedStep v c).bind (pRun v n)

theorem packed_run (v : Variant) (n : Nat) (c : Cfg) :
    pRun v n (packCfg c) = (run v n c).map packCfg := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [pRun,packed_step]
    change ((step v c).map packCfg).bind (pRun v n) =
      ((step v c).bind (run v n)).map packCfg
    cases h : step v c with
    | none => rfl
    | some c' => exact ih c'

theorem pRun_add (v : Variant) (n m : Nat) (c : Packed) :
    pRun v (n+m) c = (pRun v n c).bind (pRun v m) := by
  induction n generalizing c with
  | zero => simp [pRun]
  | succ n ih =>
    rw [Nat.succ_add,pRun,pRun]
    cases h : packedStep v c with
    | none => rfl
    | some c' => exact ih c'

theorem pRun_chain (v : Variant) {n m : Nat} {c d : Packed} {e : Option Packed}
    (h₁ : pRun v n c = some d) (h₂ : pRun v m d = e) :
    pRun v (n+m) c = e := by
  rw [pRun_add,h₁]
  exact h₂

theorem packed_none (v : Variant) (n : Nat) (c : Cfg)
    (h : pRun v n (packCfg c) = none) : run v n c = none := by
  rw [packed_run] at h
  cases he : run v n c with
  | none => rfl
  | some d => simp [he] at h

#print axioms packed_step
#print axioms packed_run
#print axioms packed_none
end BB6.Agent43.PairedGapSweep
