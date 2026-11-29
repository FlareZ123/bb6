import SweepPumping
import Raw34Plan
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan BB6Coverage.Agent50Zipper
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1ZeroLE.Growth11809

def p : PartialMachine := table [21,19,22,0,11,6,16,23,18,20,8,7]
abbrev ones (n : Nat) := rep [true] n
abbrev zeros (n : Nat) := rep [false] n

def block (n : Nat) : List Bool := zeros (4*n+1) ++ [true,false,true]
def word : List Nat → List Bool
  | [] => []
  | n::xs => block n ++ word xs

def gate (n : Nat) (xs : List Nat) : Z0 := ⟨0,false::(ones (4*n)++[false]),word xs⟩
def mid (n : Nat) (R : List Bool) : Z0 := ⟨0,ones (4*n+3)++[false],false::true::R⟩

theorem pair (n : Nat) (xs : List Nat) : run0 p 8 (gate n (0::xs)) = some (gate (n+1) xs) := by rfl

theorem empty (n : Nat) : run0 p 10 (gate n []) = some (mid n []) := by rfl

theorem long (n k : Nat) (xs : List Nat) : run0 p 10 (gate n ((k+1)::xs)) = some (mid n (word (k::xs))) := by rfl

theorem sweepF (n : Nat) (L R : List Bool) : run0 p n ⟨5,ones n++L,R⟩ = some ⟨5,L,zeros n++R⟩ := by
  simpa only [List.nil_append,Nat.one_mul] using sweepL p 5 [] [] [true] [false] 1 (by intro L R; rfl) n L R

theorem reset (n : Nat) (xs : List Nat) : run0 p (4*n+4) (mid n (word xs)) = some (gate 0 (n::xs)) := by
  have h1 : run0 p 1 (mid n (word xs)) = some ⟨5,ones (4*n+2)++[false],true::false::true::word xs⟩ := by rfl
  have h2 := sweepF (4*n+2) [false] (true::false::true::word xs)
  have h3 : run0 p 1 ⟨5,[false],zeros (4*n+2)++true::false::true::word xs⟩ = some (gate 0 (n::xs)) := by
    change run0 p 1 ⟨5,[false],zeros (4*n+2)++true::false::true::word xs⟩ = some ⟨0,[false,false],(zeros (4*n+1)++[true,false,true])++word xs⟩
    rw [List.append_assoc]
    rfl
  have H := join0 (join0 h1 h2) h3
  simpa only [show 1+(4*n+2)+1=4*n+4 by omega] using H

def next (n : Nat) : List Nat → Nat × List Nat
  | [] => (0,[n])
  | 0::xs => (n+1,xs)
  | (k+1)::xs => (0,n::k::xs)
def cost (n : Nat) : List Nat → Nat
  | 0::_ => 8
  | _ => 10+(4*n+4)

theorem step (n : Nat) (xs : List Nat) : run0 p (cost n xs) (gate n xs) = some (gate (next n xs).1 (next n xs).2) := by
  cases xs with
  | nil => exact join0 (empty n) (reset n [])
  | cons k xs =>
    cases k with
    | zero => exact pair n xs
    | succ k => exact join0 (long n k xs) (reset n (k::xs))

def iter : Nat → Nat × List Nat | 0 => (0,[0]) | n+1 => next (iter n).1 (iter n).2
def family (n : Nat) := gate (iter n).1 (iter n).2
def period (n : Nat) := cost (iter n).1 (iter n).2
theorem growth (n : Nat) : run0 p (period n) (family n) = some (family (n+1)) := step (iter n).1 (iter n).2
theorem first : run0 p 14 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 14 period first (by intro n; unfold period cost; split <;> omega) growth m hm
#print axioms growth
#print axioms never
end BB6.Agent23C1ZeroLE.Growth11809
