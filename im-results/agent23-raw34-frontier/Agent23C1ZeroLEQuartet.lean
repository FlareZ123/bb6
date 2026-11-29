import SweepPumping
import Raw34Plan
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1ZeroLE.Quartet

def p (e f : Bool) : PartialMachine := table [21,if f then 25 else 13,22,20,11,6,16,23,if e then 5 else 16,14,0,if f then 22 else 2]
abbrev ones (n : Nat) : List Bool := rep [true] n
theorem ones_succ (n : Nat) : ones (n+1) = true::ones n := rfl
theorem ones_add (m n : Nat) : ones (m+n) = ones m ++ ones n := by
  induction m with
  | zero => simp [ones,rep]
  | succ m ih => rw [show m+1+n=m+n+1 by omega,ones_succ,ih,ones_succ]; rfl

def A (L R : List Bool) : Z0 := ⟨0,L,R⟩
def P (L R : List Bool) : Z0 := A L (true::false::true::false::R)
def gate (n : Nat) : Z0 := A (false::ones (2*n+6)) []
def mid (a b : Nat) : Z0 := A (ones (8*a+7)) (ones (2*b+1))
def c (e f : Bool) : Nat := (if f then 9 else 11)+(if e then 2 else 0)
def g (e : Bool) : Nat := 11+(if e then 2 else 0)
def prep (f : Bool) : Nat := if f then 4 else 6
def toD (f : Bool) : Nat := if f then 3 else 5

theorem stepP (e f : Bool) (L R : List Bool) : run0 (p e f) (c e f) (P (true::L) R) = some (P L (true::R)) := by cases e <;> cases f <;> rfl

theorem sweepP (e f : Bool) (n : Nat) (L R : List Bool) :
    run0 (p e f) (c e f*n) (P (ones n++L) R) = some (P L (ones n++R)) := by
  exact sweepL (p e f) 0 [] [true,false,true,false] [true] [true] (c e f) (stepP e f) n L R

theorem afterPNil (e f : Bool) (R : List Bool) : run0 (p e f) 6 (P [] (true::true::R)) = some (A (ones 7) R) := by cases e <;> cases f <;> rfl

theorem afterPZero (e f : Bool) (L R : List Bool) : run0 (p e f) 6 (P (false::L) (true::true::R)) = some (A (ones 7++L) R) := by cases e <;> cases f <;> rfl

theorem afterPLast (e f : Bool) (L : List Bool) : run0 (p e f) 6 (P (false::L) [true]) = some (A (false::(ones 6++L)) []) := by cases e <;> cases f <;> rfl

theorem enterGate (e f : Bool) (L : List Bool) : run0 (p e f) (g e) (A (false::L) []) = some (P L [true]) := by cases e <;> cases f <;> rfl

theorem gateStep (e f : Bool) (n : Nat) :
    run0 (p e f) (g e+c e f*(2*n+6)+6) (gate n) = some (mid 0 (n+2)) := by
  have h1 := enterGate e f (ones (2*n+6))
  have h2 := sweepP e f (2*n+6) [] [true]
  rw [List.append_nil,show [true]=ones 1 by rfl,← ones_add] at h2
  rw [show 2*n+6+1=2*(n+2)+1+1+1 by omega,ones_succ,ones_succ] at h2
  exact join0 (join0 h1 h2) (afterPNil e f (ones (2*(n+2)+1)))

theorem prepare (e f : Bool) (L R : List Bool) :
    run0 (p e f) (prep f) (A (true::L) (true::true::R)) = some (A (true::L) (true::false::R)) := by cases e <;> cases f <;> rfl

theorem enterD (e f : Bool) (L R : List Bool) :
    run0 (p e f) (toD f) (A (true::L) (true::false::true::R)) = some ⟨3,true::false::true::true::L,R⟩ := by cases e <;> cases f <;> rfl

theorem sweepD (e f : Bool) (n : Nat) (L R : List Bool) :
    run0 (p e f) n ⟨3,true::L,ones n++R⟩ = some ⟨3,true::(ones n++L),R⟩ := by
  simpa only [List.nil_append,List.cons_append,Nat.one_mul] using
    sweepR (p e f) 3 [true] [] [true] [true] 1 (by intro L R; cases e <;> cases f <;> rfl) n L R

theorem finishD (e f : Bool) (L : List Bool) : run0 (p e f) 4 ⟨3,true::true::true::L,[]⟩ = some (A (true::L) [true,false,true]) := by cases e <;> cases f <;> rfl

theorem prime (e f : Bool) (L : List Bool) : run0 (p e f) (c e f) (A (true::L) [true,false,true]) = some (P L [true]) := by cases e <;> cases f <;> rfl

def middleCost (e f : Bool) (j : Nat) : Nat := prep f+toD f+(2*j+2)+4+c e f

theorem middle (e f : Bool) (a j : Nat) : run0 (p e f) (middleCost e f j) (mid a (j+2)) =
    some (P (ones (2*j)++false::ones (8*a+8)) [true]) := by
  have h1 := prepare e f (ones (8*a+6)) (true::ones (2*j+2))
  have h2 := enterD e f (ones (8*a+6)) (ones (2*j+2))
  have h3 := sweepD e f (2*j+2) (false::true::true::ones (8*a+6)) []
  rw [List.append_nil,show 2*j+2=2*j+1+1 by omega,ones_succ (2*j+1),ones_succ (2*j),List.cons_append,List.cons_append] at h3
  have h4 := finishD e f (ones (2*j)++false::ones (8*a+8))
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) (prime e f (ones (2*j)++false::ones (8*a+8)))
  unfold mid middleCost
  rw [show 8*a+7=8*a+6+1 by omega,show 2*(j+2)+1=2*j+2+1+1+1 by omega]
  simp only [ones_succ]
  exact H

theorem advance (e f : Bool) (a j : Nat) :
    run0 (p e f) (middleCost e f (j+1)+c e f*(2*(j+1))+6) (mid a (j+3)) = some (mid (a+1) j) := by
  have h1 := middle e f a (j+1)
  have h2 := sweepP e f (2*(j+1)) (false::ones (8*a+8)) [true]
  rw [show [true]=ones 1 by rfl,← ones_add,show 2*(j+1)+1=2*j+1+1+1 by omega,ones_succ,ones_succ] at h2
  have h3 := afterPZero e f (ones (8*a+8)) (ones (2*j+1))
  rw [← ones_add,show 7+(8*a+8)=8*(a+1)+7 by omega] at h3
  exact join0 (join0 h1 h2) h3

theorem finish (e f : Bool) (a : Nat) : run0 (p e f) (middleCost e f 0+6) (mid a 2) = some (gate (4*a+4)) := by
  have h1 := middle e f a 0
  have h2 := afterPLast e f (ones (8*a+8))
  rw [← ones_add,show 6+(8*a+8)=2*(4*a+4)+6 by omega] at h2
  exact join0 h1 h2

theorem shortPrime (e f : Bool) (L : List Bool) : run0 (p e f) (c e f+2) (A (true::L) [true]) = some (P L [true]) := by cases e <;> cases f <;> rfl

theorem resetEnd (e f : Bool) (a : Nat) : run0 (p e f) (c e f*(8*a+6)+6) (P (ones (8*a+6)) [true]) = some (mid 0 (4*a+2)) := by
  have h1 := sweepP e f (8*a+6) [] [true]
  rw [List.append_nil,show [true]=ones 1 by rfl,← ones_add,show 8*a+6+1=2*(4*a+2)+1+1+1 by omega,ones_succ,ones_succ] at h1
  exact join0 h1 (afterPNil e f (ones (2*(4*a+2)+1)))

theorem resetZero (e f : Bool) (a : Nat) : run0 (p e f) (c e f+2+(c e f*(8*a+6)+6)) (mid a 0) = some (mid 0 (4*a+2)) :=
  join0 (shortPrime e f (ones (8*a+6))) (resetEnd e f a)

theorem resetOne (e f : Bool) (a : Nat) : run0 (p e f) (prep f+c e f+(c e f*(8*a+6)+6)) (mid a 1) = some (mid 0 (4*a+2)) :=
  join0 (join0 (prepare e f (ones (8*a+6)) [true]) (prime e f (ones (8*a+6)))) (resetEnd e f a)

inductive Mode where
  | outer (n : Nat)
  | inner (a b : Nat)

def conf : Mode → Z0
  | .outer n => gate n
  | .inner a b => mid a b

def next : Mode → Mode
  | .outer n => .inner 0 (n+2)
  | .inner a 0 => .inner 0 (4*a+2)
  | .inner a 1 => .inner 0 (4*a+2)
  | .inner a 2 => .outer (4*a+4)
  | .inner a (j+3) => .inner (a+1) j

def cost (e f : Bool) : Mode → Nat
  | .outer n => g e+c e f*(2*n+6)+6
  | .inner a 0 => c e f+2+(c e f*(8*a+6)+6)
  | .inner a 1 => prep f+c e f+(c e f*(8*a+6)+6)
  | .inner _ 2 => middleCost e f 0+6
  | .inner _ (j+3) => middleCost e f (j+1)+c e f*(2*(j+1))+6

theorem stepMode (e f : Bool) (s : Mode) : run0 (p e f) (cost e f s) (conf s) = some (conf (next s)) := by
  cases s with
  | outer n => exact gateStep e f n
  | inner a b =>
    cases b with
    | zero => exact resetZero e f a
    | succ b =>
      cases b with
      | zero => exact resetOne e f a
      | succ b =>
        cases b with
        | zero => exact finish e f a
        | succ j => exact advance e f a j

theorem positive (e f : Bool) (s : Mode) : 0 < cost e f s := by
  cases s with
  | outer n => simp [cost] <;> omega
  | inner a b =>
    cases b with
    | zero => simp [cost] <;> omega
    | succ b =>
      cases b with
      | zero => simp [cost] <;> omega
      | succ b =>
        cases b with
        | zero => simp [cost,middleCost] <;> omega
        | succ j => simp [cost,middleCost] <;> omega

def mode : Nat → Mode
  | 0 => .outer 0
  | n+1 => next (mode n)
def family (n : Nat) : Z0 := conf (mode n)
def period (e f : Bool) (n : Nat) : Nat := cost e f (mode n)

theorem growth (e f : Bool) (n : Nat) : run0 (p e f) (period e f n) (family n) = some (family (n+1)) := stepMode e f (mode n)
theorem first (e f : Bool) : run0 (p e f) (if e then 19 else 17) ⟨0,[],[]⟩ = some (family 0) := by cases e <;> cases f <;> rfl

theorem never (e f : Bool) (m : Machine) (hm : compatible (p e f) m) : NeverHalts m :=
  never_of_growth (p e f) family (if e then 19 else 17) (period e f) (first e f)
    (fun n => positive e f (mode n)) (growth e f) m hm

#print axioms first
#print axioms growth
#print axioms positive
#print axioms never
end BB6.Agent23C1ZeroLE.Quartet
