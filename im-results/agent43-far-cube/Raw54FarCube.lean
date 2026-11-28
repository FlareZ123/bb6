import FastFAR
import WeightedTNF

/- A reusable FAR certificate for a product of allowed slot values. The
   checker validates each permitted local instruction once; thereafter a
   concrete partial table is tested by twelve bit lookups. -/
namespace BB6Coverage.FAR.Cube
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def moveCode : Option Move → Nat
  | none => 24
  | some m => 4*m.next.val+2*m.write.toNat+m.right.toNat

def decodeMove (n : Nat) : Option Move :=
  if n < 24 then some ⟨(n/2)%2=1,n%2=1,⟨n/4%6,by omega⟩⟩ else none

theorem moveCode_lt (m : Option Move) : moveCode m < 25 := by
  cases m with
  | none => decide
  | some m =>
    rcases m with ⟨w,r,q⟩
    cases w <;> cases r <;> simp [moveCode,Bool.toNat] <;> omega

theorem decode_moveCode (m : Option Move) : decodeMove (moveCode m) = m := by
  cases m with
  | none => rfl
  | some m =>
    rcases m with ⟨w,r,q⟩
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases w <;> cases r <;> decide

def maskAt (masks : Array Nat) (q : Fin 6) (a : Bool) : Nat :=
  masks[2*q.val+a.toNat]?.getD 0

def baseCheck {d} (C : Data d) : Bool :=
  decide (C.push C.start false = C.start ∧ C.zero none ∧
    (∀ s, C.zero s ↔ ∃ t, C.edge false s t ∧ C.zero t) ∧
    (∀ a, C.edge a none none) ∧ ¬ C.zero (some (C.start,0)))

def localCheck {d} (C : Data d) (q : Fin 6) (a : Bool) (n : Nat) : Bool :=
  (List.finRange d).all fun l => C.fastRule (fun _ => some (decodeMove n)) l q a

def cubeCheck {d} (C : Data d) (masks : Array Nat) : Bool :=
  baseCheck C && (List.finRange 6).all (fun q => [false,true].all fun a =>
    (List.range 25).all fun n => !((maskAt masks q a).testBit n) || localCheck C q a n)

def inCube (masks : Array Nat) (p : PartialMachine) : Bool :=
  (List.finRange 6).all fun q => [false,true].all fun a =>
    (maskAt masks q a).testBit (moveCode ((p (q,a)).join))

theorem fastRule_local {d} (C : Data d) (p : PartialMachine) (l : Fin d) (q : Fin 6) (a : Bool) :
    C.fastRule p l q a = C.fastRule (fun _ => some ((p (q,a)).join)) l q a := by
  unfold Data.fastRule
  cases hp : p (q,a) with
  | none => rfl
  | some v => cases v <;> rfl

theorem cubeCheck_valid {d} (C : Data d) (masks : Array Nat) (p : PartialMachine)
    (hc : cubeCheck C masks = true) (hp : inCube masks p = true) : C.fastValid p = true := by
  have h := (Bool.and_eq_true _ _).mp hc
  unfold Data.fastValid
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨h.1,?_⟩
  apply List.all_eq_true.mpr
  intro l hl
  apply List.all_eq_true.mpr
  intro q hq
  apply List.all_eq_true.mpr
  intro a ha
  let n := moveCode ((p (q,a)).join)
  have hm := List.all_eq_true.mp (List.all_eq_true.mp hp q hq) a ha
  have hr := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h.2 q hq) a ha) n
    (List.mem_range.mpr (moveCode_lt _))
  change (maskAt masks q a).testBit n = true at hm
  simp only [hm,Bool.not_true,Bool.false_or] at hr
  have hlc := List.all_eq_true.mp hr l hl
  rw [fastRule_local]
  unfold localCheck at hlc
  simpa only [n,decode_moveCode] using hlc

theorem cube_never {d} (C : Data d) (masks : Array Nat) (p : PartialMachine)
    (hc : cubeCheck C masks = true) (hp : inCube masks p = true)
    (m : Machine) (hm : compatible p m) : NeverHalts m :=
  C.sound p (C.fastValid_sound p (cubeCheck_valid C masks p hc hp)) m hm

#print axioms cube_never
end BB6Coverage.FAR.Cube
