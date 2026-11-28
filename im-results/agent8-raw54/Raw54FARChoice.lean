import Raw54OneRDGraft

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent8Raw54.FARChoice
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay

/-- Code 24 denotes either kind of unavailable ordinary transition. Their FAR
    rules coincide, although exact residual keys distinguish them. -/
def choiceCode (t : Option Transition) : Nat :=
  match t with
  | some (some mv) => 12*mv.write.toNat + 6*mv.right.toNat + mv.next.val
  | _ => 24

def decodeChoice (i : Nat) : Option Transition :=
  if i < 24 then some (some ⟨decide (12 ≤ i),decide (6 ≤ i%12),⟨i%6,by omega⟩⟩) else none

def choiceTable (i : Nat) : PartialMachine := fun _ => decodeChoice i

def slotIndex (s : Slot) : Nat := 2*s.1.val+s.2.toNat

def accepts (allowed : List Nat) (p : PartialMachine) : Bool :=
  (List.finRange 6).all fun q => [false,true].all fun a =>
    (allowed[slotIndex (q,a)]?.getD 0).testBit (choiceCode (p (q,a)))

theorem choiceCode_lt (t : Option Transition) : choiceCode t < 25 := by
  rcases t with _|(_|mv)
  · decide
  · decide
  · rcases mv with ⟨w,r,q⟩
    have hq := q.isLt
    cases w <;> cases r <;> simp [choiceCode,Bool.toNat] <;> omega

theorem decodeChoice_ordinary (mv : Move) : decodeChoice (choiceCode (some (some mv))) = some (some mv) := by
  rcases mv with ⟨w,r,q⟩
  have hq : q.val < 6 := q.isLt
  have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl <;> cases w <;> cases r <;> decide

theorem ruleChoice {d : Nat} (C : Data d) (p : PartialMachine) (l : Fin d) (q : Fin 6) (a : Bool) :
    C.rule (choiceTable (choiceCode (p (q,a)))) l q a ↔ C.rule p l q a := by
  cases ht : p (q,a) with
  | none => simp [Data.rule,choiceTable,choiceCode,decodeChoice,ht]
  | some t =>
    cases t with
    | none => simp [Data.rule,choiceTable,choiceCode,decodeChoice,ht]
    | some mv => simp only [Data.rule,choiceTable,ht,decodeChoice_ordinary]

/-- In the certificate's own orientation, verify the base facts once and all
    individually allowed ordinary/unknown choices at every slot. -/
def envelopeCheck {d : Nat} (C : Data d) (allowed : List Nat) : Bool :=
  decide (C.push C.start false = C.start ∧ C.zero none ∧
    (∀ s, C.zero s ↔ ∃ t, C.edge false s t ∧ C.zero t) ∧
    (∀ a, C.edge a none none) ∧ ¬ C.zero (some (C.start,0))) &&
  (List.finRange 6).all (fun q => [false,true].all fun a =>
    (List.range 25).all fun i =>
      if (allowed[slotIndex (q,a)]?.getD 0).testBit i then
        (List.finRange d).all fun l => C.fastRule (choiceTable i) l q a
      else true)

theorem envelope_sound {d : Nat} (C : Data d) (allowed : List Nat)
    (hc : envelopeCheck C allowed = true) (p : PartialMachine)
    (hp : accepts allowed p = true) : C.valid p := by
  have hc := (Bool.and_eq_true _ _).mp hc
  have hb := of_decide_eq_true hc.1
  refine ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2,?_⟩
  intro l q a
  have ha := List.all_eq_true.mp (List.all_eq_true.mp hp q (List.mem_finRange q)) a (by cases a <;> simp)
  have hq := List.all_eq_true.mp hc.2 q (List.mem_finRange q)
  have hs := List.all_eq_true.mp hq a (by cases a <;> simp)
  have hi := List.all_eq_true.mp hs (choiceCode (p (q,a))) (List.mem_range.mpr (choiceCode_lt _))
  simp only [ha,ite_true] at hi
  exact (ruleChoice C p l q a).mp (C.fastRule_sound _ l q a (List.all_eq_true.mp hi l (List.mem_finRange l)))

structure Envelope where
  rev : Bool
  dim : Nat
  data : FAR.Data dim
  allowed : List Nat

def Envelope.check (e : Envelope) : Bool := envelopeCheck e.data e.allowed

def Envelope.accepts (e : Envelope) (p : PartialMachine) : Bool :=
  FARChoice.accepts e.allowed (if e.rev then reflectPartial p else p)

theorem Envelope.never (e : Envelope) (hc : e.check = true) (p : PartialMachine)
    (hp : e.accepts p = true) (m : Machine) (hm : compatible p m) : NeverHalts m := by
  cases hr : e.rev
  · have h := envelope_sound e.data e.allowed hc p (by simpa [Envelope.accepts,hr] using hp)
    exact e.data.sound p h m hm
  · have h := envelope_sound e.data e.allowed hc (reflectPartial p) (by simpa [Envelope.accepts,hr] using hp)
    exact reflectNever m (e.data.sound _ h _ (reflectCompatible p m hm))

#print axioms envelope_sound
#print axioms Envelope.never
end BB6.Agent8Raw54.FARChoice
