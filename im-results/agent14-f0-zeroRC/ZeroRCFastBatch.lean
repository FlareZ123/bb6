import ZeroRCBatch
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent14F0ZeroRCRecursive
open BB6Coverage BB6Coverage.Agent31Pump

inductive Sym where
  | o | z | q | s
  deriving DecidableEq, Repr

def Sym.bits : Sym → List Bool
  | .o => O | .z => Z | .q => Q | .s => S

def wordBits : List Sym → List Bool
  | [] => []
  | a::w => a.bits ++ wordBits w

/-- A structurally recursive exact-cost evaluator. true requests E; false requests OE.
    Recursion is on the token suffix, never on the number of counter calls. -/
def batch : (w : List Sym) → Bool → Nat → Option (Nat × List Sym)
  | w, _, 0 => some (0,w)
  | [], _, _+1 => none
  | .q::w, true, n+1 => (batch w true (4*(n+1))).map fun (t,u) => (t+54*(n+1), .q::u)
  | .o::w, true, n+1 => (batch w false (n+1)).map fun (t,u) => (t,.o::u)
  | .z::_, true, _+1 => none
  | .s::_, true, _+1 => none
  | .q::w, false, n+1 => (batch w true (2*(n+1))).map fun (t,u) => (t+46*(n+1), .q::u)
  | .s::_, false, _+1 => none
  | .z::w, false, n+1 =>
      let k := (n+1)/2
      let odd := (n+1)%2 == 1
      (batch w false k).map fun (t,u) =>
        (t+38*k+(if odd then 26 else 0), (if odd then .o else .z)::u)
  | .o::w, false, n+1 =>
      let k := (n+1)/2
      let odd := (n+1)%2 == 1
      (batch w false (k+(if odd then 1 else 0))).map fun (t,u) =>
        (t+38*k+(if odd then 12 else 0), (if odd then .z else .o)::u)

def Rel (mode : Bool) : Nat → List Bool → List Bool → Prop := if mode then E else OE

theorem batch_sound (w : List Sym) (mode : Bool) (n t : Nat) (u : List Sym)
    (h : batch w mode n = some (t,u)) : Chain (Rel mode) n t (wordBits w) (wordBits u) := by
  induction w generalizing mode n t u with
  | nil =>
    cases n with
    | zero => simp [batch] at h; rcases h with ⟨rfl,rfl⟩; exact .nil _
    | succ n => simp [batch] at h
  | cons a w ih =>
    cases n with
    | zero => simp [batch] at h; rcases h with ⟨rfl,rfl⟩; exact .nil _
    | succ n =>
      cases mode <;> cases a <;> simp only [batch] at h
      case true.q =>
        cases he : batch w true (4*(n+1)) with
        | none => simp [he] at h
        | some v =>
          rcases v with ⟨s,v⟩
          simp [he] at h
          rcases h with ⟨rfl,rfl⟩
          exact Chain.quad (ih true _ _ _ he)
      case true.o =>
        cases he : batch w false (n+1) with
        | none => simp [he] at h
        | some v =>
          rcases v with ⟨s,v⟩
          simp [he] at h
          rcases h with ⟨rfl,rfl⟩
          exact Chain.liftE (ih false _ _ _ he)
      case true.z => contradiction
      case true.s => contradiction
      case false.q =>
        cases he : batch w true (2*(n+1)) with
        | none => simp [he] at h
        | some v =>
          rcases v with ⟨s,v⟩
          simp [he] at h
          rcases h with ⟨rfl,rfl⟩
          exact Chain.pairQ (ih true _ _ _ he)
      case false.s => contradiction
      case false.z =>
        let k := (n+1)/2
        have hk : n+1 = 2*k ∨ n+1 = 2*k+1 := by dsimp [k]; omega
        change (batch w false k).map (fun (t,u) =>
          (t+38*k+(if (n+1)%2 == 1 then 26 else 0), (if (n+1)%2 == 1 then Sym.o else Sym.z)::u)) = some (t,u) at h
        rcases hk with hEven | hOdd
        · have hb : ((n+1)%2 == 1) = false := by apply Bool.eq_false_iff.mpr; simp; omega
          rw [hb] at h
          cases he : batch w false k with
          | none => simp [he] at h
          | some v =>
            rcases v with ⟨s,v⟩
            simp [he] at h
            rcases h with ⟨rfl,rfl⟩
            exact Chain.cast (Chain.evenZ (ih false _ _ _ he)) hEven.symm rfl
        · have hb : ((n+1)%2 == 1) = true := by simp; omega
          rw [hb] at h
          cases he : batch w false k with
          | none => simp [he] at h
          | some v =>
            rcases v with ⟨s,v⟩
            simp [he] at h
            rcases h with ⟨rfl,rfl⟩
            exact Chain.cast (Chain.oddZ (ih false _ _ _ he)) hOdd.symm rfl
      case false.o =>
        let k := (n+1)/2
        have hk : n+1 = 2*k ∨ n+1 = 2*k+1 := by dsimp [k]; omega
        change (batch w false (k+(if (n+1)%2 == 1 then 1 else 0))).map (fun (t,u) =>
          (t+38*k+(if (n+1)%2 == 1 then 12 else 0), (if (n+1)%2 == 1 then Sym.z else Sym.o)::u)) = some (t,u) at h
        rcases hk with hEven | hOdd
        · have hb : ((n+1)%2 == 1) = false := by apply Bool.eq_false_iff.mpr; simp; omega
          rw [hb] at h
          simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h
          cases he : batch w false k with
          | none => simp [he] at h
          | some v =>
            rcases v with ⟨s,v⟩
            simp [he] at h
            rcases h with ⟨rfl,rfl⟩
            exact Chain.cast (Chain.evenO (ih false _ _ _ he)) hEven.symm rfl
        · have hb : ((n+1)%2 == 1) = true := by simp; omega
          rw [hb] at h
          simp only [ite_true] at h
          cases he : batch w false (k+1) with
          | none => simp [he] at h
          | some v =>
            rcases v with ⟨s,v⟩
            simp [he] at h
            rcases h with ⟨rfl,rfl⟩
            exact Chain.cast (Chain.oddO (ih false _ _ _ he)) hOdd.symm rfl

/-- These tokens are an untrusted serialization; soundness is in batch_sound. -/
def tokens (s : String) : List Sym := s.toList.map fun c =>
  if c == 'O' then .o else if c == 'Z' then .z else if c == 'Q' then .q else .s

theorem checkedE (w u : List Sym) (t : Nat) (h : batch w true 1 = some (t,u)) (R : List Bool) :
    run0 ctr t (D (wordBits w) R) = some (F (wordBits u) R) :=
  (Chain.one (batch_sound w true 1 t u h)) R

#print axioms batch_sound
#print axioms checkedE
end BB6.Agent14F0ZeroRCRecursive
