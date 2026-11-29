import Std

/-! A full-domain transition normalization for six working states and two symbols.
    A halting transition may carry arbitrary write/move flags in the raw format.
    Those flags cannot affect the first halting time. -/
namespace BB6.Coverage

structure RawInstruction where
  write : Bool
  moveRight : Bool
  next : Option (Fin 6)
  deriving DecidableEq, Repr

abbrev RawMachine := Fin 6 → Bool → RawInstruction
abbrev SimpleInstruction := Option (Bool × Bool × Fin 6)
abbrev SimpleMachine := Fin 6 → Bool → SimpleInstruction
abbrev CodeMachine := Fin 6 → Bool → Fin 25

def normalizeInstruction (i : RawInstruction) : SimpleInstruction :=
  i.next.map (fun s => (i.write, i.moveRight, s))

def normalize (m : RawMachine) : SimpleMachine :=
  fun q b => normalizeInstruction (m q b)

-- Symbol 0 is blank. A is represented by 0 : Fin 6.
structure Config where
  state : Fin 6
  head : Int
  tape : Int → Bool

-- The final transition to halt counts as one step; its post-halt tape is irrelevant.
def tick (m : SimpleMachine) (c : Config) : Option Config :=
  match m c.state (c.tape c.head) with
  | none => none
  | some (write, moveRight, q) =>
      some { state := q,
             head := if moveRight then c.head + 1 else c.head - 1,
             tape := (fun p => if p = c.head then write else c.tape p) }

def tickRaw (m : RawMachine) : Config → Option Config := tick (normalize m)

def blank : Config := { state := 0, head := 0, tape := fun _ => false }

def run (step : Config → Option Config) : Nat → Option Config
  | 0 => some blank
  | k+1 => (run step k).bind step

-- True precisely when the *first* halting transition is the n-th transition.
def HaltsAt (step : Config → Option Config) (n : Nat) : Prop :=
  (run step n).isNone = true ∧ ∀ k < n, (run step k).isSome = true

-- Halt, or one of 24 write/move/next-state choices.
def encodeInstruction : SimpleInstruction → Fin 25
  | none => 0
  | some (w, d, q) =>
    ⟨1 + 12 * w.toNat + 6 * d.toNat + q.val, by
      have hq := q.isLt
      cases w <;> cases d <;> simp [Bool.toNat] <;> omega⟩

def decodeInstruction (i : Fin 25) : SimpleInstruction :=
  if i.val = 0 then none
  else some (i.val > 12, (i.val-1)%12 >= 6, ⟨(i.val-1)%6, by omega⟩)

-- Exhaustive 25-way local transition encoder.
theorem decode_encode_instruction (x : SimpleInstruction) :
    decodeInstruction (encodeInstruction x) = x := by
  cases x with
  | none => rfl
  | some t =>
      rcases t with ⟨w, d, q⟩
      cases w <;> cases d <;>
        (simp [encodeInstruction, decodeInstruction, Bool.toNat];
         constructor <;> try omega;
         constructor <;> try omega;
         apply Fin.ext; dsimp; omega)

-- No spurious local codes: decoding then encoding is the identity.
theorem encode_decode_instruction (i : Fin 25) :
    encodeInstruction (decodeInstruction i) = i := by
  have h : ∀ j : Fin 25, encodeInstruction (decodeInstruction j) = j := by decide
  exact h i

-- All 12 entries of every six-state binary raw machine are representable.
def encodeMachine (m : RawMachine) : CodeMachine :=
  fun q b => encodeInstruction (normalizeInstruction (m q b))

def decodeMachine (m : CodeMachine) : SimpleMachine :=
  fun q b => decodeInstruction (m q b)

theorem decode_encode_machine (m : RawMachine) :
    decodeMachine (encodeMachine m) = normalize m := by
  funext q b
  exact decode_encode_instruction (normalizeInstruction (m q b))

theorem normalized_run_iff_code (m : RawMachine) (n : Nat) :
    run (tickRaw m) n = run (tick (decodeMachine (encodeMachine m))) n := by
  rw [decode_encode_machine]
  rfl

theorem normalized_haltsAt_iff_code (m : RawMachine) (n : Nat) :
    HaltsAt (tickRaw m) n ↔
      HaltsAt (tick (decodeMachine (encodeMachine m))) n := by
  rw [decode_encode_machine]
  rfl

-- Conversely, every code determines an actual raw machine.
def liftInstruction : SimpleInstruction → RawInstruction
  | none => ⟨false, false, none⟩
  | some (w, d, q) => ⟨w, d, some q⟩

def liftMachine (m : CodeMachine) : RawMachine :=
  fun q b => liftInstruction (decodeInstruction (m q b))

theorem normalize_liftInstruction (i : SimpleInstruction) :
    normalizeInstruction (liftInstruction i) = i := by
  cases i with
  | none => rfl
  | some t => rcases t with ⟨w,d,q⟩; rfl

theorem normalize_liftMachine (m : CodeMachine) :
    normalize (liftMachine m) = decodeMachine m := by
  funext q b
  exact normalize_liftInstruction (decodeInstruction (m q b))

theorem encode_liftMachine (m : CodeMachine) :
    encodeMachine (liftMachine m) = m := by
  funext q b
  simp [encodeMachine, liftMachine, normalize_liftInstruction, encode_decode_instruction]

theorem raw_code_halting_iff (m : RawMachine) (n : Nat) :
    HaltsAt (tickRaw m) n ↔
    HaltsAt (tick (decodeMachine (encodeMachine m))) n :=
  normalized_haltsAt_iff_code m n

theorem code_raw_halting_iff (m : CodeMachine) (n : Nat) :
    HaltsAt (tick (decodeMachine m)) n ↔
    HaltsAt (tickRaw (liftMachine m)) n := by
  simpa only [tickRaw, normalize_liftMachine]

-- Six rows times two input symbols correspond bijectively to twelve slots.
def slot (q : Fin 6) (b : Bool) : Fin 12 :=
  Fin.ofNat 12 (2*q.val + b.toNat)

def unslot (i : Fin 12) : Fin 6 × Bool :=
  (Fin.ofNat 6 (i.val / 2), decide (i.val % 2 = 1))

theorem slot_unslot (i : Fin 12) :
    slot (unslot i).1 (unslot i).2 = i := by
  have h : ∀ j : Fin 12, slot (unslot j).1 (unslot j).2 = j := by decide
  exact h i

theorem unslot_slot (q : Fin 6) (b : Bool) :
    unslot (slot q b) = (q, b) := by
  have h : ∀ j : Fin 6, ∀ d : Bool, unslot (slot j d) = (j, d) := by decide
  exact h q b

def flatten (m : CodeMachine) (i : Fin 12) : Fin 25 :=
  m (unslot i).1 (unslot i).2

def unflatten (v : Fin 12 → Fin 25) (q : Fin 6) (b : Bool) : Fin 25 :=
  v (slot q b)

theorem flatten_unflatten (v : Fin 12 → Fin 25) :
    flatten (unflatten v) = v := by
  funext i
  simp [flatten, unflatten, slot_unslot]

theorem unflatten_flatten (m : CodeMachine) :
    unflatten (flatten m) = m := by
  funext q b
  have h := unslot_slot q b
  simpa [unflatten, flatten] using congrArg (fun p : Fin 6 × Bool => m p.1 p.2) h

theorem raw_choice_count : 28 ^ 12 = 232218265089212416 := by decide
theorem simple_choice_count : 25 ^ 12 = 59604644775390625 := by decide

-- A proposed universal bound on all 25-choice tables transfers without loss
-- to ALL 28-choice raw six-state tables, and conversely.
theorem universal_bound_iff (B : Nat) :
    (∀ m : RawMachine, ∀ n : Nat, HaltsAt (tickRaw m) n → n ≤ B) ↔
    (∀ m : CodeMachine, ∀ n : Nat,
       HaltsAt (tick (decodeMachine m)) n → n ≤ B) := by
  constructor
  · intro h m n hn
    exact h (liftMachine m) n ((code_raw_halting_iff m n).mp hn)
  · intro h m n hn
    exact h (encodeMachine m) n ((raw_code_halting_iff m n).mp hn)

-- An exact BB(6) claim is therefore reduced to:
-- a genuine halter at B, and a certificate covering every 25-choice table.
def ExactBB6 (B : Nat) : Prop :=
  (∃ m : RawMachine, HaltsAt (tickRaw m) B) ∧
  ∀ m : RawMachine, ∀ n : Nat, HaltsAt (tickRaw m) n → n ≤ B

theorem code_upper_bound_and_raw_witness (B : Nat)
    (upper : ∀ m : CodeMachine, ∀ n : Nat,
      HaltsAt (tick (decodeMachine m)) n → n ≤ B)
    (witness : ∃ m : RawMachine, HaltsAt (tickRaw m) B) : ExactBB6 B := by
  refine ⟨witness, ?_⟩
  exact (universal_bound_iff B).mpr upper

-- Soundness kernel for sparse enumeration: only transitions actually visited
-- in the first n attempted steps can affect those steps.
def TraceAgrees (f g : Config → Option Config) (n : Nat) : Prop :=
  ∀ k < n, ∀ c : Config, run f k = some c → f c = g c

theorem run_eq_of_trace_agreement (f g : Config → Option Config) (n : Nat)
    (h : TraceAgrees f g n) :
    ∀ k ≤ n, run f k = run g k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
      have hkn : k < n := Nat.lt_of_succ_le hk
      have hkle : k ≤ n := Nat.le_of_lt hkn
      calc
        run f (k+1) = (run f k).bind f := rfl
        _ = (run f k).bind g := by
          cases hs : run f k with
          | none => rfl
          | some c => simpa using h k hkn c hs
        _ = (run g k).bind g := by rw [ih hkle]
        _ = run g (k+1) := rfl

def TableAgreesOnTrace (m1 m2 : SimpleMachine) (n : Nat) : Prop :=
  ∀ k < n, ∀ c : Config, run (tick m1) k = some c →
    m1 c.state (c.tape c.head) = m2 c.state (c.tape c.head)

theorem table_trace_preserves_run (m1 m2 : SimpleMachine) (n : Nat)
    (h : TableAgreesOnTrace m1 m2 n) :
    ∀ k ≤ n, run (tick m1) k = run (tick m2) k := by
  apply run_eq_of_trace_agreement (tick m1) (tick m2) n
  intro k hk c hc
  simp only [tick]
  rw [h k hk c hc]

theorem table_trace_preserves_halting_time (m1 m2 : SimpleMachine) (n : Nat)
    (h : TableAgreesOnTrace m1 m2 n) :
    HaltsAt (tick m1) n ↔ HaltsAt (tick m2) n := by
  have heq := table_trace_preserves_run m1 m2 n h
  constructor
  · intro ⟨hn, hp⟩
    constructor
    · rw [← heq n (Nat.le_refl n)]
      exact hn
    · intro k hk
      rw [← heq k (Nat.le_of_lt hk)]
      exact hp k hk
  · intro ⟨hn, hp⟩
    constructor
    · rw [heq n (Nat.le_refl n)]
      exact hn
    · intro k hk
      rw [heq k (Nat.le_of_lt hk)]
      exact hp k hk

-- The blank initial configuration cannot already be halted before a transition.
theorem haltsAt_zero_impossible (step : Config → Option Config) :
    ¬ HaltsAt step 0 := by
  simp [HaltsAt, run]

-- Exact runtimes, when they exist, are unique for any step relation.
theorem haltsAt_unique (step : Config → Option Config) {a b : Nat}
    (ha : HaltsAt step a) (hb : HaltsAt step b) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · have hp := hb.2 a h
    cases hx : run step a <;> simp_all [HaltsAt]
  · exact h
  · have hp := ha.2 b h
    cases hx : run step b <;> simp_all [HaltsAt]

#print axioms BB6.Coverage.decode_encode_instruction
#print axioms BB6.Coverage.encode_decode_instruction
#print axioms BB6.Coverage.normalized_haltsAt_iff_code
#print axioms BB6.Coverage.encode_liftMachine
#print axioms BB6.Coverage.flatten_unflatten
#print axioms BB6.Coverage.unflatten_flatten
#print axioms BB6.Coverage.universal_bound_iff
#print axioms BB6.Coverage.code_upper_bound_and_raw_witness
#print axioms BB6.Coverage.table_trace_preserves_halting_time
#print axioms BB6.Coverage.haltsAt_unique
end BB6.Coverage
