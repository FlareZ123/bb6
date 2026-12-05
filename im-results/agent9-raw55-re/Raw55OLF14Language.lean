import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9OLF14Language
/-- Packet `p_n` encodes `0^n101`. -/
inductive Pkt where
  | p0 | p2 | p3 | p5
  deriving DecidableEq, Repr
open Pkt

def letters : List Pkt := [p0,p2,p3,p5]

def index : Pkt → Nat
  | p0 => 0
  | p2 => 1
  | p3 => 2
  | p5 => 3

def packet : Pkt → List Bool
  | p0 => [true,false,true]
  | p2 => [false,false,true,false,true]
  | p3 => [false,false,false,true,false,true]
  | p5 => [false,false,false,false,false,true,false,true]

def word : List Pkt → List Bool
  | [] => []
  | a::as => packet a ++ word as

theorem word_append (a b : List Pkt) : word (a++b) = word a ++ word b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,word,ih,List.append_assoc]

inductive Mode where
  | x | y | z | w | copy
  deriving DecidableEq, Repr
open Mode

/-- The two omitted entries would create packet indices 1 and 4.
They are forbidden by the inductive language below, not assumed away. -/
def trans : Mode → Pkt → Option (Mode × List Pkt)
  | x,p0 => some (y,[])
  | x,p2 => some (z,[p0])
  | x,p3 => some (w,[p0,p0])
  | x,p5 => some (copy,[p2,p0])
  | y,p0 => some (x,[p3])
  | y,p2 => some (w,[p5])
  | y,p3 => some (copy,[p3,p0])
  | y,p5 => some (copy,[p3,p2])
  | z,p0 => some (w,[p2])
  | z,p2 => none
  | z,p3 => some (copy,[p0,p2])
  | z,p5 => none
  | w,p0 => some (x,[p0])
  | w,p2 => some (w,[p2])
  | w,p3 => some (copy,[p0,p0])
  | w,p5 => some (copy,[p0,p2])
  | copy,a => some (copy,[a])

def finish : Mode → List Pkt
  | x => [p2]
  | y => [p3]
  | z | w => [p0]
  | copy => []

def scan (q : Mode) : List Pkt → Option (List Pkt)
  | [] => some (finish q)
  | a::as => do
    let (r,out) ← trans q a
    let tail ← scan r as
    pure (out++tail)

theorem scan_copy (as : List Pkt) : scan copy as = some as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [scan,trans,ih]

/-- Minimized inductive packet language (18 live states and one dead sink).
Rows are in alphabet order 0,2,3,5. -/
def rows : Array (Array Nat) := #[
  #[1,2,3,18], #[4,18,18,18], #[18,18,18,18], #[5,2,6,18],
  #[7,8,18,18], #[18,8,18,18], #[9,10,18,11], #[12,18,18,18],
  #[2,18,18,18], #[18,13,18,18], #[11,18,18,18], #[14,18,18,18],
  #[9,15,18,11], #[16,18,18,18], #[18,2,3,18], #[17,18,18,18],
  #[1,18,18,18], #[14,18,18,18], #[18,18,18,18]]

def delta (s : Nat) (a : Pkt) : Nat := (rows[s]?.getD #[])[index a]?.getD 18

def final (s : Nat) : Bool := [0,2,4,16,17].contains s

def runD (s : Nat) : List Pkt → Nat
  | [] => s
  | a::as => runD (delta s a) as

def accept (as : List Pkt) : Bool := final (runD 0 as)

theorem runD_append (s : Nat) (a b : List Pkt) :
    runD s (a++b) = runD (runD s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem sink (as : List Pkt) : runD 18 as = 18 := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> exact ih

abbrev Product := Nat × Nat × Mode

/-- Reachable product states after dropping transitions into the dead sink.
This certificate is closed for all word lengths. -/
def cert : List Product := [
  (0,0,x),(1,0,y),(1,1,copy),(1,14,y),(2,1,z),(2,2,copy),(2,8,w),
  (2,15,w),(3,3,copy),(3,4,w),(4,3,x),(4,4,copy),(5,5,copy),
  (5,7,x),(6,6,copy),(6,12,copy),(7,3,y),(7,7,copy),(8,5,z),
  (8,8,copy),(8,12,z),(9,6,y),(9,9,copy),(10,10,copy),(10,15,copy),
  (11,11,copy),(11,17,copy),(12,6,x),(12,12,copy),(13,11,w),
  (13,13,copy),(14,14,copy),(14,16,x),(15,9,z),(15,15,copy),
  (16,14,x),(16,16,copy),(17,13,w),(17,17,copy)]

def edgeOK (p o : Nat) (q : Mode) (a : Pkt) : Bool :=
  if delta p a == 18 then true
  else match trans q a with
    | none => false
    | some (r,out) => cert.contains (delta p a,runD o out,r)

def rowOK (t : Product) : Bool :=
  let (p,o,q) := t
  (!final p || final (runD o (finish q))) &&
    letters.all (edgeOK p o q)

theorem certOK : cert.all rowOK = true := by decide

theorem from_product (p o : Nat) (q : Mode) (as : List Pkt)
    (h : (p,o,q) ∈ cert) (ha : final (runD p as) = true) :
    ∃ bs, scan q as = some bs ∧ final (runD o bs) = true := by
  induction as generalizing p o q with
  | nil =>
    have hc := List.all_eq_true.mp certOK (p,o,q) h
    have hh : (!final p || final (runD o (finish q))) = true ∧
        letters.all (edgeOK p o q) = true := by
      simpa only [rowOK,Bool.and_eq_true] using hc
    refine ⟨finish q,rfl,?_⟩
    change final p = true at ha
    simpa [ha] using hh.1
  | cons a as ih =>
    have hc := List.all_eq_true.mp certOK (p,o,q) h
    have hh : (!final p || final (runD o (finish q))) = true ∧
        letters.all (edgeOK p o q) = true := by
      simpa only [rowOK,Bool.and_eq_true] using hc
    have ha' : final (runD (delta p a) as) = true := ha
    have hne : delta p a ≠ 18 := by
      intro he
      rw [he,sink] at ha'
      contradiction
    have hletter : a ∈ letters := by cases a <;> decide
    have he := List.all_eq_true.mp hh.2 a hletter
    simp only [edgeOK,beq_iff_eq,hne,ite_false] at he
    cases ht : trans q a with
    | none => simp [ht] at he
    | some t =>
      rcases t with ⟨r,out⟩
      have hm : (delta p a,runD o out,r) ∈ cert := by
        simpa [ht,List.contains_iff_mem] using he
      obtain ⟨bs,hs,hb⟩ := ih _ _ _ hm ha'
      refine ⟨out++bs,?_,?_⟩
      · simp [scan,ht,hs]
      · rw [runD_append]
        exact hb

theorem closed (as : List Pkt) (ha : accept as = true) :
    ∃ bs, scan x as = some bs ∧ accept bs = true :=
  from_product 0 0 x as (by decide) ha

theorem seed : accept [] = true := by decide

#print axioms certOK
#print axioms closed
end BB6.Agent9OLF14Language
