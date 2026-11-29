import F412Partition
import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412F1BinaryPair
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump

/-- Four variants differ only in E1 and the symbol written by F0. -/
def p (e f : Bool) : PartialMachine :=
  refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,2⟩) (1,true) (some ⟨true,false,3⟩)) (4,true) (some (if e then ⟨true,true,5⟩ else ⟨false,true,4⟩))) (5,false) (some ⟨f,true,0⟩)
def O : List Bool := [true,true]
def suffix (e : Bool) : List Bool := if e then [true,true,false] else [true,false,false,false]
def encode (f : Bool) : List Bool → List Bool
  | [] => [f]
  | b::bs => true :: b :: encode f bs

def ones : Nat → List Bool → List Bool
  | 0,bs => bs
  | n+1,bs => true :: ones n bs

def C (e f : Bool) (j : Nat) (bs : List Bool) : Z0 := ⟨2,[false] ++ rep O j ++ suffix e,encode f bs⟩
def M (e : Bool) (j : Nat) (r : List Bool) : Z0 := ⟨1,[true] ++ rep O j ++ suffix e,[true] ++ r⟩
def K (e : Bool) : Nat := if e then 12 else 24

theorem encode_ones (f : Bool) (j : Nat) (bs : List Bool) : encode f (ones j bs) = rep O j ++ encode f bs := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [ones,encode,rep,ih,O,List.cons_append,List.nil_append]

theorem carry (e f : Bool) (j : Nat) (bs : List Bool) :
    run0 (p e f) 2 (C e f j (false::bs)) = some (C e f (j+1) bs) := by cases e <;> cases f <;> rfl

theorem reset_first (e f : Bool) (j : Nat) (bs : List Bool) :
    run0 (p e f) 4 (C e f j (true::bs)) = some (M e j ([false] ++ encode f bs)) := by cases e <;> cases f <;> rfl

theorem transfer (e f : Bool) (j : Nat) (r : List Bool) :
    run0 (p e f) (2*j) (M e j r) = some ⟨1,[true] ++ suffix e,[true] ++ rep O j ++ r⟩ := by
  have h := sweepL (p e f) 1 [true] [true] O O 2 (by intro l r; cases e <;> cases f <;> rfl) j (suffix e) r
  simpa only [M,List.append_assoc,List.cons_append,List.nil_append] using h

theorem finish (e f : Bool) (r : List Bool) :
    run0 (p e f) (K e) ⟨1,[true] ++ suffix e,[true] ++ r⟩ = some ⟨2,[false] ++ suffix e,[true] ++ r⟩ := by cases e <;> cases f <;> rfl

theorem reset_tail (e f : Bool) (j : Nat) (r : List Bool) :
    run0 (p e f) (2*j + K e) (M e j r) = some ⟨2,[false] ++ suffix e,[true] ++ rep O j ++ r⟩ :=
  join0 (transfer e f j r) (finish e f (rep O j ++ r))

theorem one_comm (j : Nat) (r : List Bool) : [true] ++ rep O j ++ r = rep O j ++ [true] ++ r := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [rep,O,List.append_assoc,List.cons_append,List.nil_append] at ih ⊢
    exact congrArg (fun l => true :: true :: l) ih

theorem reset (e f : Bool) (j : Nat) (bs : List Bool) :
    run0 (p e f) (4+(2*j+K e)) (C e f j (true::bs)) = some (C e f 0 (ones j (false::bs))) := by
  have h := join0 (reset_first e f j bs) (reset_tail e f j ([false] ++ encode f bs))
  rw [one_comm] at h
  simpa only [C,encode_ones,encode,rep,List.nil_append,List.append_assoc,List.cons_append] using h

theorem overflow_false_zero (e : Bool) :
    run0 (p e false) (if e then 16 else 22) (C e false 0 []) = some (C e false 0 [true]) := by cases e <;> decide

theorem overflow_false_first (e : Bool) (j : Nat) :
    run0 (p e false) 12 (C e false (j+1) []) = some (M e j [false,true,true,false]) := by cases e <;> rfl

theorem overflow_false_more (e : Bool) (j : Nat) :
    run0 (p e false) (12+(2*j+K e)) (C e false (j+1) []) = some (C e false 0 (ones j [false,true])) := by
  have h := join0 (overflow_false_first e j) (reset_tail e false j [false,true,true,false])
  rw [one_comm] at h
  simpa only [C,encode_ones,encode,rep,List.nil_append,List.append_assoc,List.cons_append] using h

theorem overflow_true_first (e : Bool) (j : Nat) :
    run0 (p e true) 8 (C e true j []) = some (M e (j+1) [false,true]) := by cases e <;> rfl

theorem overflow_true (e : Bool) (j : Nat) :
    run0 (p e true) (8+(2*(j+1)+K e)) (C e true j []) = some (C e true 0 (ones (j+1) [false])) := by
  have h := join0 (overflow_true_first e j) (reset_tail e true (j+1) [false,true])
  rw [one_comm] at h
  simpa only [C,encode_ones,encode,rep,List.nil_append,List.append_assoc,List.cons_append] using h

def next (f : Bool) (j : Nat) : List Bool → List Bool
  | [] => if f then ones (j+1) [false] else match j with | 0 => [true] | j+1 => ones j [false,true]
  | false::bs => next f (j+1) bs
  | true::bs => ones j (false::bs)
def count (e f : Bool) (j : Nat) : List Bool → Nat
  | [] => if f then 8+(2*(j+1)+K e) else match j with | 0 => if e then 16 else 22 | j+1 => 12+(2*j+K e)
  | false::bs => 2+count e f (j+1) bs
  | true::bs => 4+(2*j+K e)

theorem count_pos (e f : Bool) (j : Nat) (bs : List Bool) : 0 < count e f j bs := by
  cases bs with
  | nil => cases e <;> cases f <;> cases j <;> simp only [count,K,ite_true,ite_false,Bool.false_eq_true] <;> omega
  | cons b bs => cases b <;> simp only [count] <;> omega

theorem advance (e f : Bool) (j : Nat) (bs : List Bool) :
    run0 (p e f) (count e f j bs) (C e f j bs) = some (C e f 0 (next f j bs)) := by
  induction bs generalizing j with
  | nil =>
    cases f with
    | false => cases j with
      | zero => exact overflow_false_zero e
      | succ j => exact overflow_false_more e j
    | true => exact overflow_true e j
  | cons b bs ih => cases b with
    | false => exact join0 (carry e f j bs) (ih (j+1))
    | true => exact reset e f j bs

def digits (f : Bool) : Nat → List Bool
  | 0 => [!f]
  | n+1 => next f 0 (digits f n)
def entryTime (e f : Bool) : Nat := if e then if f then 34 else 32 else if f then 47 else 39

theorem entry (e f : Bool) : run0 (p e f) (entryTime e f) ⟨0,[],[]⟩ = some (C e f 0 (digits f 0)) := by cases e <;> cases f <;> decide

theorem never (e f : Bool) (m : Machine) (hm : compatible (p e f) m) : NeverHalts m :=
  never_of_growth (p e f) (fun n => C e f 0 (digits f n)) (entryTime e f) (fun n => count e f 0 (digits f n)) (entry e f) (by intro n; exact count_pos e f 0 (digits f n)) (by intro n; exact advance e f 0 (digits f n)) m hm
#print axioms never
end BB6.Agent26F412F1BinaryPair
