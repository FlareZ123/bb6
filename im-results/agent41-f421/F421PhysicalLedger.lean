import Std

set_option linter.unusedSimpArgs false

/-! Physical-coordinate event ledger for F421's normalized secondary recurrence.
The core result is independent of source-word definitions; a source adapter
must identify the normalized transition with F421CreditLedger.tagNext. -/
namespace F421PhysicalLedger

abbrev Tag := Nat × Nat

/-- The second coordinate is an immutable label, e.g. cumulative Q credit. -/
def sweep (d : Nat) : List Tag → List Tag × Nat
  | [] => ([], d)
  | (l,q)::ts => if l = 1 then sweep (d+1) ts
    else let (ys,D) := sweep d ts
         (((l-1)*2^d,q)::ys,D)

def lastCredit (prev : Nat) : List Tag → Nat
  | [] => prev
  | (_,q)::ts => lastCredit q ts

def next (ts : List Tag) : List Tag :=
  let (ys,D) := sweep 0 ts
  ys ++ [(2^(D+1), lastCredit 0 ts + (16*2^ts.length-1))]

/-- Encode normalized lifetime as the physical P-run length. -/
def physical (B : Nat) : List Tag → List Tag
  | [] => []
  | (l,q)::ts => (2*B*l,q)::physical (2*B) ts

/-- Physical runs only decrease by the *old* positional budget, regardless
of the number of deletions earlier in the same sweep. -/
def physicalSweep (B : Nat) : List Tag → List Tag
  | [] => []
  | (p,q)::ts => if p = 2*B then physicalSweep (2*B) ts
    else (p-2*B,q)::physicalSweep (2*B) ts

theorem physical_length (B : Nat) (ts : List Tag) :
    (physical B ts).length = ts.length := by
  induction ts generalizing B with
  | nil => rfl
  | cons t ts ih => rcases t with ⟨l,q⟩; simp [physical,ih]

theorem physical_last (B prev : Nat) (ts : List Tag) :
    lastCredit prev (physical B ts) = lastCredit prev ts := by
  induction ts generalizing B prev with
  | nil => rfl
  | cons t ts ih => rcases t with ⟨l,q⟩; simp [physical,lastCredit,ih]

theorem physical_append (B : Nat) (xs ys : List Tag) :
    physical B (xs++ys) = physical B xs ++ physical (B*2^xs.length) ys := by
  induction xs generalizing B with
  | nil => simp [physical]
  | cons x xs ih =>
    rcases x with ⟨l,q⟩
    simp only [List.cons_append,physical,List.length_cons,ih,Nat.pow_succ]
    congr 2
    ac_rfl

theorem sweep_length (d : Nat) (ts : List Tag) :
    (sweep d ts).1.length + (sweep d ts).2 = ts.length+d := by
  induction ts generalizing d with
  | nil => simp [sweep]
  | cons t ts ih =>
    rcases t with ⟨l,q⟩
    by_cases h : l=1
    · simp only [sweep,ite_eq_left h,List.length_cons]
      have hh := ih (d+1)
      omega
    · rcases he : sweep d ts with ⟨ys,D⟩
      have hh:=ih d
      rw [he] at hh
      simp only [sweep,ite_eq_right h,he,Prod.fst,Prod.snd,List.length_cons] at *
      omega

/-- Normalization and physical budget sweeps commute, with the scale change
    due to earlier deletions carried explicitly by d. -/
theorem physical_sweep (B C d : Nat) (ts : List Tag)
    (hB : 0<B) (hscale : B=C*2^d) :
    physicalSweep B (physical B ts) = physical C (sweep d ts).1 := by
  induction ts generalizing B C d with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨l,q⟩
    have hnonzero : 0<2*B := by omega
    have htest : 2*B*l = 2*B ↔ l=1 := by
      constructor
      · intro h; apply Nat.eq_of_mul_eq_mul_left hnonzero; simpa using h
      · intro h; simp [h]
    by_cases h : l=1
    · have hscale' : 2*B=C*2^(d+1) := by rw [hscale,Nat.pow_succ]; ac_rfl
      simp only [physical,physicalSweep,htest,ite_eq_left h,sweep]
      exact ih (2*B) C (d+1) (by omega) hscale'
    · have hscale' : 2*B=(2*C)*2^d := by rw [hscale]; ac_rfl
      have hh:=ih (2*B) (2*C) d (by omega) hscale'
      rcases he : sweep d ts with ⟨ys,D⟩
      rw [he] at hh
      simp only [physical,physicalSweep,htest,ite_eq_right h,sweep,he,Prod.fst,hh]
      congr 2
      calc
        2*B*l-2*B = 2*B*(l-1) := by simp [Nat.mul_sub]
        _ = 2*C*((l-1)*2^d) := by rw [hscale]; ac_rfl

/-- The newborn P length is independent of the number of deletions in its
    birth cycle; for B=4 it is precisely the Q-credit increment plus one. -/
def physicalNext (B : Nat) (ts : List Tag) : List Tag :=
  physicalSweep B ts ++ [(4*B*2^ts.length,lastCredit 0 ts+(16*2^ts.length-1))]

theorem physical_next (B : Nat) (ts : List Tag) (hB : 0<B) :
    physicalNext B (physical B ts) = physical B (next ts) := by
  have H := physical_sweep B B 0 ts hB (by simp)
  rcases he : sweep 0 ts with ⟨ys,D⟩
  rw [he] at H
  have HL:=sweep_length 0 ts
  rw [he] at HL
  simp only [Prod.fst,Prod.snd,Nat.add_zero] at H HL
  simp only [physicalNext,physical_length,physical_last,H,next,he,physical_append,physical]
  congr 3
  have hp : 2^ys.length*2^(D+1)=2^(ts.length+1) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  calc
    4*B*2^ts.length = 2*B*2^(ts.length+1) := by
      rw [Nat.pow_succ]
      calc
        4*B*2^ts.length = (2*2)*B*2^ts.length := by rfl
        _ = 2*B*(2^ts.length*2) := by ac_rfl
    _ = 2*(B*2^ys.length)*2^(D+1) := by rw [←hp]; ac_rfl

def iterate : Nat → List Tag → List Tag
  | 0,ts => ts
  | k+1,ts => iterate k (next ts)

def physicalIterate (B : Nat) : Nat → List Tag → List Tag
  | 0,ts => ts
  | k+1,ts => physicalIterate B k (physicalNext B ts)

theorem physical_iterate (B k : Nat) (ts : List Tag) (hB : 0<B) :
    physicalIterate B k (physical B ts) = physical B (iterate k ts) := by
  induction k generalizing ts with
  | zero => rfl
  | succ k ih => simp only [physicalIterate,iterate,physical_next B ts hB,ih]

/-- Surviving a single cycle decreases a row by exactly its OLD rank budget.
    This is the local identity underlying an interval-based event replay. -/
theorem physical_sweep_append (B : Nat) (xs ys : List Tag) :
    physicalSweep B (xs++ys) = physicalSweep B xs ++ physicalSweep (B*2^xs.length) ys := by
  induction xs generalizing B with
  | nil => simp [physicalSweep]
  | cons x xs ih =>
    rcases x with ⟨p,q⟩
    have he : 2*B*2^xs.length=B*2^(xs.length+1) := by rw [Nat.pow_succ]; simp only [← Nat.mul_assoc]; ac_rfl
    by_cases h : p=2*B
    · simp only [List.cons_append,physicalSweep,ite_eq_left h,ih,List.length_cons,he]
    · simp only [List.cons_append,physicalSweep,ite_eq_right h,ih,List.length_cons,he]

theorem survivor_budget (B p q : Nat) (xs ys : List Tag)
    (hs : p≠2*(B*2^xs.length)) :
    physicalNext B (xs++(p,q)::ys) =
      physicalSweep B xs ++
        (p-2*(B*2^xs.length),q)::
        (physicalSweep (2*(B*2^xs.length)) ys ++
          [(4*B*2^(xs++(p,q)::ys).length,
            lastCredit 0 (xs++(p,q)::ys)+(16*2^(xs++(p,q)::ys).length-1))]) := by
  simp only [physicalNext,physical_sweep_append,physicalSweep,ite_eq_right hs,List.append_assoc,List.cons_append]

#print axioms physical_sweep
#print axioms physical_next
#print axioms physical_iterate
#print axioms survivor_budget
end F421PhysicalLedger
