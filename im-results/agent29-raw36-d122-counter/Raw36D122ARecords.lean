import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent29D122ARecords
open BB6Coverage BB6Coverage.Agent31Pump

/-- Exact nine residual partial tables in the authenticated D122 census. -/
inductive V where | v4 | v5 | v6 | v7 | v8 | v9 | v10 | v11 | v12

def p (v : V) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => match v with
    | .v4 | .v5 | .v6 | .v7 | .v8 | .v9 => none
    | .v10 | .v11 => some (some ⟨false,true,2⟩)
    | .v12 => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => match v with
    | .v4 => some (some ⟨true,false,3⟩)
    | .v5 | .v6 | .v7 | .v8 | .v9 => some (some ⟨true,true,5⟩)
    | .v10 | .v11 | .v12 => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => match v with
    | .v4 | .v5 | .v6 | .v7 | .v10 | .v11 | .v12 => some (some ⟨true,false,0⟩)
    | .v8 => some (some ⟨true,false,3⟩)
    | .v9 => some (some ⟨true,false,4⟩)
  | 4,true => match v with
    | .v4 | .v10 | .v11 => some (some ⟨true,true,5⟩)
    | .v5 => none
    | .v6 => some (some ⟨false,true,0⟩)
    | .v7 => some (some ⟨false,true,2⟩)
    | .v8 => some (some ⟨true,false,0⟩)
    | .v9 => some (some ⟨false,false,0⟩)
    | .v12 => some (some ⟨true,true,1⟩)
  | 5,false => match v with
    | .v4 | .v5 | .v6 | .v8 | .v9 => some (some ⟨false,true,2⟩)
    | .v7 => some (some ⟨true,false,3⟩)
    | .v10 => some (some ⟨true,true,3⟩)
    | .v11 => some (some ⟨true,true,4⟩)
    | .v12 => some (some ⟨false,true,3⟩)
  | 5,true => match v with
    | .v4 | .v5 | .v7 | .v8 | .v9 => some (some ⟨false,true,0⟩)
    | .v6 => some (some ⟨true,false,3⟩)
    | .v10 | .v11 | .v12 => none
  | _,_ => none

def width : V → Nat
  | .v4 | .v5 | .v6 | .v7 | .v8 | .v9 => 5
  | .v10 | .v11 | .v12 => 4

def pushCost : V → Nat
  | .v4 | .v5 | .v6 | .v7 | .v9 | .v10 | .v11 | .v12 => 9
  | .v8 => 11

def enterCost : V → Nat
  | .v4 | .v5 | .v6 | .v7 | .v9 | .v10 | .v11 | .v12 => 8
  | .v8 => 10

def blockCost : V → Nat
  | .v4 | .v7 | .v8 | .v10 | .v11 | .v12 => 10
  | .v5 | .v6 | .v9 => 8

def oneCost : V → Nat
  | .v4 | .v6 => 21
  | .v5 | .v7 | .v9 => 19
  | .v8 => 23
  | .v10 => 16
  | .v11 => 14
  | .v12 => 18

def zeroCost : V → Nat
  | .v4 => 36
  | .v5 | .v9 | .v12 => 32
  | .v6 | .v7 => 34
  | .v8 => 38
  | .v10 => 30
  | .v11 => 28

def entryCost : V → Nat
  | .v4 | .v7 | .v10 | .v11 | .v12 => 155
  | .v5 | .v6 | .v9 => 143
  | .v8 => 173

def U (n : Nat) := rep [true] n
def Z (n : Nat) := rep [false] n
def P : List Bool := [false,false,true,false]
def Q : List Bool := [true,true,true,false]
def A (L R : List Bool) : Z0 := ⟨0,L,R⟩
def C (L R : List Bool) : Z0 := ⟨2,L,R⟩
def Live (v : V) (a b : Z0) : Prop := ∃ t, 0 < t ∧ run0 (p v) t a = some b

theorem live_run {v : V} {a b : Z0} {t : Nat} (ht : 0 < t) (h : run0 (p v) t a = some b) : Live v a b := ⟨t,ht,h⟩
theorem live_join {v : V} {a b c : Z0} (h : Live v a b) (g : Live v b c) : Live v a c := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨u,hu,g⟩ := g
  exact ⟨t+u,by omega,join0 h g⟩

theorem push (v : V) (R : List Bool) :
    run0 (p v) (pushCost v) (A [] (Z 3++R)) = some (A [] (P++R)) := by cases v <;> rfl

theorem enter (v : V) (R : List Bool) :
    run0 (p v) (enterCost v) (A [] (P++R)) = some (C (U 5) R) := by cases v <;> rfl

theorem block (v : V) (L R : List Bool) :
    run0 (p v) (blockCost v) (C (U 3++L) (P++R)) = some (C (Q++U 3++L) R) := by cases v <;> rfl

theorem reset (v : V) (L R : List Bool) :
    run0 (p v) (blockCost v+1) (C (U 3++L) (Z 3++R)) = some (A (U 2++L) ([false,true,false,false]++R)) := by cases v <;> rfl

theorem pop (v : V) (L R : List Bool) :
    run0 (p v) (pushCost v+3) (A (Q++L) R) = some (A L (P++R)) := by cases v <;> rfl

theorem poptail (v : V) (L R : List Bool) :
    run0 (p v) (pushCost v+2) (A ([true,true,false]++L) (false::R)) = some (A L (P++R)) := by cases v <;> rfl

theorem erase_one (v : V) (L R : List Bool) :
    run0 (p v) 1 (A (true::L) R) = some (A L (false::R)) := by cases v <;> rfl

theorem erase (v : V) (n : Nat) (L R : List Bool) :
    run0 (p v) n (A (U n++L) R) = some (A L (Z n++R)) := by
  simpa only [A,U,Z,Nat.one_mul,List.nil_append] using
    sweepL (p v) 0 [] [] [true] [false] 1 (erase_one v) n L R

def digit (v : V) (b : Bool) : List Bool := Z (width v-1)++[b]
def enc (v : V) : List Bool → List Bool
  | [] => [false,false]
  | b::bs => digit v b++enc v bs

def inc : List Bool → List Bool
  | [] => [true]
  | false::bs => true::bs
  | true::bs => false::inc bs

theorem enc_two (v : V) (bs : List Bool) : ∃ R, enc v bs = [false,false]++R := by
  cases bs with
  | nil => exact ⟨[],rfl⟩
  | cons b bs => cases v <;> exact ⟨_,rfl⟩

theorem binary_one (v : V) (L R : List Bool) :
    run0 (p v) (oneCost v) (C (U 3++L) (true::(digit v true++R))) =
    some (C (U 3++U (width v)++L) (true::R)) := by cases v <;> rfl

theorem binary_zero (v : V) (L R : List Bool) :
    run0 (p v) (zeroCost v) (C (U 3++L) (true::(digit v false++[false,false]++R))) =
    some (A (U 3++L) (false::(digit v true++[false,false]++R))) := by cases v <;> rfl

theorem binary_end (v : V) (L : List Bool) :
    run0 (p v) (zeroCost v) (C (U 3++L) [true,false,false]) =
    some (A (U 3++L) (false::enc v [true])) := by cases v <;> rfl

theorem binary (v : V) (bs : List Bool) (L : List Bool) :
    Live v (C (U 3++L) (true::enc v bs)) (A (U 3++L) (false::enc v (inc bs))) := by
  induction bs generalizing L with
  | nil => exact live_run (by cases v <;> decide) (binary_end v L)
  | cons b bs ih =>
    cases b with
    | false =>
      obtain ⟨R,hR⟩ := enc_two v bs
      have h := binary_zero v L R
      -- The finite digit test needs the two leading zeros of the next digit.
      simp only [enc,inc,hR]
      exact live_run (t := zeroCost v) (by cases v <;> decide) (by simpa only [List.append_assoc] using h)
    | true =>
      have h := binary_one v L (enc v bs)
      have g := ih (U (width v)++L)
      have h' : Live v (C (U 3++L) (true::enc v (true::bs)))
          (A (U 3++U (width v)++L) (false::enc v (inc bs))) :=
        live_join (live_run (by cases v <;> decide) h) (by simpa only [List.append_assoc] using g)
      have e := erase v (width v) (U 3++L) (false::enc v (inc bs))
      have e' : Live v (A (U 3++U (width v)++L) (false::enc v (inc bs)))
          (A (U 3++L) (false::enc v (inc (true::bs)))) := by
        apply live_run (t := width v) (by cases v <;> decide)
        cases v <;> exact e
      exact live_join h' e'

/-- The stack is (1110)^k 11111, written with a fixed three-one head. -/
def stackTail : Nat → List Bool
  | 0 => [true,true]
  | k+1 => [false,true,true,true]++stackTail k

def stack (k : Nat) : List Bool := U 3++stackTail k
def K (k : Nat) (R : List Bool) : Z0 := C (stack k) R

theorem stack_succ (k : Nat) : stack (k+1) = Q++stack k := by rfl

theorem scan (v : V) (k n : Nat) (R : List Bool) :
    run0 (p v) (blockCost v*n) (K k (rep P n++R)) = some (K (k+n) R) := by
  induction n generalizing k with
  | zero => simp [rep,run0]
  | succ n ih =>
    have h := block v (stackTail k) (rep P n++R)
    have h' : run0 (p v) (blockCost v) (K k (rep P (n+1)++R)) = some (K (k+1) (rep P n++R)) := by
      unfold K
      rw [stack_succ]
      simpa only [stack,rep,List.append_assoc] using h
    have g := ih (k+1)
    rw [Nat.mul_succ,Nat.add_comm (blockCost v*n) (blockCost v)]
    simpa only [show k+1+n=k+(n+1) by omega] using join0 h' g

theorem enter_scan (v : V) (k : Nat) (R : List Bool) :
    Live v (A [] (rep P (k+1)++R)) (K k R) := by
  have h := enter v (rep P k++R)
  have g := scan v 0 k R
  have H := join0 h g
  have hp : 0 < enterCost v := by cases v <;> decide
  exact live_run (t := enterCost v + blockCost v*k) (by omega)
    (by simpa only [rep,List.append_assoc,Nat.zero_add] using H)

theorem flush (v : V) (k : Nat) (R : List Bool) :
    Live v (A (stack k) R) (A [] (Z 5++rep P k++R)) := by
  induction k generalizing R with
  | zero => exact live_run (by omega) (erase v 5 [] R)
  | succ k ih =>
    have h := pop v (stack k) R
    have g := ih (P++R)
    have H := live_join (live_run (by omega) h) g
    simpa only [stack_succ,rep,List.append_assoc,← List.append_assoc (rep P k) P R,rep_snoc P k] using H

theorem flush_tail (v : V) (k : Nat) (R : List Bool) :
    Live v (A ((stack k).tail) (false::R)) (A [] (Z 5++rep P k++R)) := by
  cases k with
  | zero => exact live_run (by omega) (erase v 4 [] (false::R))
  | succ k =>
    have h := poptail v (stack k) R
    have g := flush v k (P++R)
    have H := live_join (live_run (by omega) h) g
    rw [stack_succ]
    change Live v (A ([true,true,false]++stack k) (false::R)) _
    simpa only [rep,List.append_assoc,← List.append_assoc (rep P k) P R,rep_snoc P k] using H

theorem normal (v : V) (k : Nat) (R : List Bool) :
    Live v (K k (Z 3++R)) (A [] (Z 5++rep P k++[true,false,false]++R)) := by
  have h := reset v (stackTail k) R
  have g := flush_tail v k ([true,false,false]++R)
  have H := live_join (live_run (by omega) h) g
  simpa only [K,stack,List.append_assoc] using H

/-- Three finite A-section returns insert two 0010 blocks. -/
theorem promote (v : V) (k : Nat) (Y : List Bool) :
    Live v (A [] (Z 5++rep P (k+1)++Y)) (A [] (rep P (k+3)++Y)) := by
  have h := push v (Z 2++rep P (k+1)++Y)
  have g := enter v (Z 2++rep P (k+1)++Y)
  have e := normal v 0 ([false,true,false]++rep P k++Y)
  have j := push v (Z 2++[true,false,false,false,true,false]++rep P k++Y)
  have H1 : Live v (A [] (Z 5++rep P (k+1)++Y))
      (A [] (P++Z 2++rep P (k+1)++Y)) := live_run (by cases v <;> decide) h
  have H2 : Live v (A [] (P++Z 2++rep P (k+1)++Y))
      (K 0 (Z 3++([false,true,false]++rep P k++Y))) := live_run (by cases v <;> decide) g
  have H3 : Live v (A [] (Z 5++[true,false,false,false,true,false]++rep P k++Y))
      (A [] (rep P (k+3)++Y)) := live_run (by cases v <;> decide) j
  exact live_join H1 (live_join H2 (live_join e H3))

def phase (v : V) (k : Nat) (bs : List Bool) := K (k+1) (true::enc v bs)

/-- Exact arbitrary-parameter epoch: two more stack blocks and binary successor. -/
theorem closed (v : V) (k : Nat) (bs : List Bool) :
    Live v (phase v k bs) (phase v (k+2) (inc bs)) := by
  have h := binary v bs (stackTail (k+1))
  have g := flush v (k+1) (false::enc v (inc bs))
  have j := promote v k (false::enc v (inc bs))
  have a := enter_scan v (k+2) (false::enc v (inc bs))
  obtain ⟨R,hR⟩ := enc_two v (inc bs)
  have b := normal v (k+2) R
  have c := promote v (k+1) (true::enc v (inc bs))
  have d := enter_scan v (k+3) (true::enc v (inc bs))
  have H : Live v (K (k+2) (false::enc v (inc bs)))
      (A [] (Z 5++rep P (k+2)++true::enc v (inc bs))) := by
    simpa only [hR,Z,rep,List.cons_append,List.nil_append,List.append_assoc] using b
  exact live_join h (live_join g (live_join j (live_join a (live_join H (live_join c d)))))

theorem entry (v : V) : run0 (p v) (entryCost v) ⟨0,[],[]⟩ = some (phase v 1 []) := by cases v <;> rfl

theorem arbitrary (v : V) (n : Nat) : ∃ t k bs, n ≤ t ∧ run0 (p v) t ⟨0,[],[]⟩ = some (phase v k bs) := by
  induction n with
  | zero => exact ⟨entryCost v,1,[],by omega,entry v⟩
  | succ n ih =>
    obtain ⟨t,k,bs,ht,h⟩ := ih
    obtain ⟨u,hu,g⟩ := closed v k bs
    exact ⟨t+u,k+2,inc bs,by omega,join0 h g⟩

theorem never (v : V) (m : Machine) (hm : compatible (p v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,k,bs,ht,h⟩ := arbitrary v n
  have hz : (Agent50Zipper.zrun (p v) t start).map project = some (phase v k bs) := (run_project (p v) t start).trans h
  cases he : Agent50Zipper.zrun (p v) t start with
  | none => simp [he] at hz
  | some w =>
    have H := Agent50Zipper.zrun_sound (p v) m hm t start w he
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he' : run m n blank with
    | none => simp [he'] at H
    | some c => rfl
namespace V4
def table := p .v4
theorem never (m : Machine) (h : compatible table m) : NeverHalts m := BB6.Agent29D122ARecords.never .v4 m h
end V4
namespace V5
def table := p .v5
theorem never (m : Machine) (h : compatible table m) : NeverHalts m := BB6.Agent29D122ARecords.never .v5 m h
end V5
namespace V6
def table := p .v6
theorem never (m : Machine) (h : compatible table m) : NeverHalts m := BB6.Agent29D122ARecords.never .v6 m h
end V6
namespace V7
def table := p .v7
theorem never (m : Machine) (h : compatible table m) : NeverHalts m := BB6.Agent29D122ARecords.never .v7 m h
end V7
namespace V8
def table := p .v8
theorem never (m : Machine) (h : compatible table m) : NeverHalts m := BB6.Agent29D122ARecords.never .v8 m h
end V8
namespace V9
def table := p .v9
theorem never (m : Machine) (h : compatible table m) : NeverHalts m := BB6.Agent29D122ARecords.never .v9 m h
end V9
namespace V10
def table := p .v10
theorem never (m : Machine) (h : compatible table m) : NeverHalts m := BB6.Agent29D122ARecords.never .v10 m h
end V10
namespace V11
def table := p .v11
theorem never (m : Machine) (h : compatible table m) : NeverHalts m := BB6.Agent29D122ARecords.never .v11 m h
end V11
namespace V12
def table := p .v12
theorem never (m : Machine) (h : compatible table m) : NeverHalts m := BB6.Agent29D122ARecords.never .v12 m h
end V12
#print axioms closed
#print axioms never
end BB6.Agent29D122ARecords
