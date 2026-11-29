import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent29D122GapCounterPair
open BB6Coverage BB6Coverage.Agent31Pump
open Lean

syntax "w" str : term
macro_rules
  | `(w $s:str) => do
    let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else `(false)
    `([$xs.toArray,*])

/-- A1 is the only hole; v=false is E1=1LB, v=true is E1=1RF. -/
def table (v : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,0⟩)
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨true,v,if v then 5 else 1⟩)
  | 5,false => some (some ⟨true,false,1⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

def A (l r : List Bool) : Z0 := ⟨0,l,r⟩
def F (l r : List Bool) : Z0 := ⟨5,l,r⟩
abbrev U (n : Nat) := rep [true] n
abbrev Z (n : Nat) := rep [false] n

private theorem rep_add (P : List Bool) (n k : Nat) :
    rep P n ++ rep P k = rep P (n+k) := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [show n+1+k = n+k+1 by omega]
    simp only [rep,List.append_assoc,ih]

/-- A right gap word: terminal gap 1; a gap ≥3; or a pair (2,k) with k≥1. -/
inductive G where
  | last
  | wide (n : Nat) (tail : G)
  | pair (n : Nat) (tail : G)
  deriving Repr

def body : G → List Bool
  | .last => w "10"
  | .wide n t => w "00" ++ Z n ++ w "10" ++ body t
  | .pair n t => w "01" ++ Z (n+1) ++ w "10" ++ body t

def enc (g : G) : List Bool := false :: body g

/-- The exact gap-list transducer. -/
def next : G → G
  | .last => .wide 0 .last
  | .wide n t => .pair n t
  | .pair n t => .wide (n+1) (next t)

def pushCost (v : Bool) : Nat := if v then 14 else 10

private theorem read_one (v : Bool) (L R : List Bool) :
    run0 (table v) 15 (A (w "001"++L) (w "0010"++R)) =
      some (A (w "0011"++L) (w "001"++R)) := by cases v <;> rfl

private theorem read_n (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) (15*n) (A (w "001"++L) (w "001"++Z n++R)) =
      some (A (w "001"++U n++L) (w "001"++R)) := by
  exact sweepR (table v) 0 (w "001") (w "001") [false] [true] 15 (read_one v) n L R

private theorem push (v : Bool) (L R : List Bool) :
    run0 (table v) (pushCost v) (A (w "001"++L) (w "00110"++R)) =
      some (A (w "0011101"++L) (w "0"++R)) := by cases v <;> rfl

private theorem prepare (v : Bool) (L R : List Bool) :
    run0 (table v) 9 (A (w "001"++L) (w "000"++R)) =
      some (F (w "01"++L) (w "0010"++R)) := by cases v <;> rfl

private theorem pop_one (v : Bool) (L R : List Bool) :
    run0 (table v) 3 (F (w "01"++L) R) =
      some (F (w "0"++L) (w "0"++R)) := by cases v <;> rfl

private theorem pop_n (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) (3*n) (F (w "0"++U n++L) R) =
      some (F (w "0"++L) (Z n++R)) := by
  simpa only [F,List.nil_append] using
    sweepL (table v) 5 (w "0") [] [true] [false] 3 (pop_one v) n L R

private theorem pop_end (v : Bool) (L R : List Bool) :
    run0 (table v) 3 (F (w "001"++L) (w "0"++R)) =
      some (A (w "0011"++L) R) := by cases v <;> rfl

private theorem flush (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) (15+3*n) (A (w "001"++U n++w "01"++L) (w "000"++R)) =
      some (A (w "0011"++L) (Z (n+2)++w "10"++R)) := by
  have h1 := prepare v (U n++w "01"++L) R
  have h2 := pop_n v (n+1) (w "01"++L) (w "0010"++R)
  have h3 := pop_end v L (Z n++w "0010"++R)
  have h12 := join0 h1 (by
    simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using h2)
  have h123 := join0 h12 (by
    simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using h3)
  have hc : 9+3*(n+1)+3 = 15+3*n := by omega
  rw [hc] at h123
  have hr : Z n++(w "0010"++R) = Z (n+2)++(w "10"++R) := by
    calc
      _ = (Z n++Z 2)++(w "10"++R) := by simp only [List.append_assoc]; rfl
      _ = _ := by rw [rep_add]
  simp only [List.append_assoc] at ⊢
  rw [← hr]
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using h123

private theorem last_step (v : Bool) (L : List Bool) :
    run0 (table v) 45 (A (w "0011101"++L) (enc .last)) =
      some (A (w "0011"++L) (w "00"++enc (.wide 0 .last))) := by cases v <;> rfl

private theorem wide_step (v : Bool) (n : Nat) (L : List Bool) (t : G) :
    run0 (table v) 21 (A (w "0011101"++L) (enc (.wide n t))) =
      some (A (w "0011"++L) (w "00"++enc (.pair n t))) := by
  cases v <;> rfl

private theorem enter (v : Bool) (R : List Bool) :
    run0 (table v) 3 (F (w "0") (w "0001"++R)) =
      some (A (w "001") (w "001"++R)) := by cases v <;> rfl

private theorem finish (v : Bool) (R : List Bool) :
    run0 (table v) 15 (F (w "0") (w "0000"++R)) =
      some (F (w "0") (w "00010"++R)) := by cases v <;> rfl

/-- Read a pair, push its count, and return to the transducer's frame. -/
private theorem read_push (v : Bool) (n : Nat) (L : List Bool) (t : G) :
    run0 (table v) (15*n+pushCost v)
      (A (w "001"++L) (w "001"++Z n++w "1"++enc t)) =
    some (A (w "0011101"++U n++L) (enc t)) := by
  have h1 := read_n v n L (w "1"++enc t)
  have h2 := push v (U n++L) (body t)
  have h := join0 h1 (by simpa only [enc,List.append_assoc,List.cons_append,List.nil_append] using h2)
  simpa only [enc,List.append_assoc,List.cons_append,List.nil_append] using h

private theorem u_two (n : Nat) : U n ++ w "11" = U (n+2) := by
  exact rep_add [true] n 2

/-- Full source-level transducer, with arbitrary untouched left tail.
The frame 0011101L holds the accumulated stack below a three-one guard. -/
def transCost (v : Bool) : G → Nat
  | .last => 45
  | .wide _ _ => 21
  | .pair n t => 15*(n+1)+pushCost v+transCost v t+(15+3*(n+4))

theorem trans (v : Bool) (g : G) (L : List Bool) :
    run0 (table v) (transCost v g) (A (w "0011101"++L) (enc g)) =
      some (A (w "0011"++L) (w "00"++enc (next g))) := by
  induction g generalizing L with
  | last => exact last_step v L
  | wide n t => exact wide_step v n L t
  | pair n t ih =>
    have h1 := read_push v (n+1) (w "1101"++L) t
    have h1' : run0 (table v) (15*(n+1)+pushCost v)
        (A (w "0011101"++L) (enc (.pair n t))) =
        some (A (w "0011101"++U (n+3)++w "01"++L) (enc t)) := by
      rw [← u_two (n+1)]
      simpa only [enc,body,List.append_assoc,List.cons_append,List.nil_append] using h1
    have h2 := ih (U (n+3)++w "01"++L)
    have h12 := join0 h1' (by simpa only [List.append_assoc] using h2)
    have h3 := flush v (n+4) L (body (next t))
    have h3' : run0 (table v) (15+3*(n+4))
        (A (w "0011"++U (n+3)++w "01"++L) (w "00"++enc (next t))) =
        some (A (w "0011"++L) (w "00"++enc (.wide (n+1) (next t)))) := by
      -- left: 0011 U(n+3) = 001 U(n+4)
      -- right: Z(n+6)10 body = 00 ++ enc(wide (n+1) ...)
      simpa only [enc,body,rep,List.append_assoc,List.cons_append,List.nil_append] using h3
    exact join0 h12 (by simpa only [List.append_assoc,next] using h3')

/-- F cfg with a growing distinguished first gap. -/
def cfg (n : Nat) (g : G) : Z0 :=
  F (w "0") (w "0001"++Z (n+1)++w "1"++enc g)

theorem entry (v : Bool) : run0 (table v) 63 ⟨0,[],[]⟩ =
    some (cfg 0 .last) := by cases v <;> rfl

def epochCost (v : Bool) (n : Nat) (g : G) : Nat :=
  3+(15*(n+1)+pushCost v)+transCost v g+9+3*(n+3)+15

theorem epoch (v : Bool) (n : Nat) (g : G) :
    run0 (table v) (epochCost v n g) (cfg n g) =
      some (cfg (n+1) (next g)) := by
  have h1 := enter v (Z (n+1)++w "1"++enc g)
  have h2 := read_push v (n+1) [] g
  have h12 := join0 h1 (by simpa only [List.append_assoc,List.append_nil,List.nil_append] using h2)
  have h3 := trans v g (U (n+1))
  have h123 := join0 h12 (by simpa only [List.append_nil,List.append_assoc] using h3)
  have h4 := prepare v (U (n+2)) (body (next g))
  have h4' : run0 (table v) 9
      (A (w "0011"++U (n+1)) (w "00"++enc (next g))) =
        some (F (w "0"++U (n+3)) (w "0010"++body (next g))) := by
    simpa only [enc,rep,List.append_assoc,List.cons_append,List.nil_append] using h4
  have h1234 := join0 h123 h4'
  have h5 := pop_n v (n+3) [] (w "0010"++body (next g))
  have h12345 := join0 h1234 (by simpa only [List.append_nil] using h5)
  have h6 := finish v (Z n++w "10"++body (next g))
  have h6' : run0 (table v) 15 (F (w "0") (Z (n+3)++w "0010"++body (next g))) =
      some (cfg (n+1) (next g)) := by
    -- Z(n+3) ++ 0010 = 0000 ++ Z(n+1) ++ 10
    -- finish yields 00010 ++ Z(n+1) ++ 10.
    have he : Z (n+3)++w "0010"++body (next g) =
        w "0000"++Z (n+1)++w "10"++body (next g) := by
      calc
        _ = (Z (n+3)++Z 2)++(w "10"++body (next g)) := by simp only [List.append_assoc]; rfl
        _ = Z (n+5)++(w "10"++body (next g)) := by rw [rep_add]
        _ = Z (4+(n+1))++(w "10"++body (next g)) := by rw [show n+5=4+(n+1) by omega]
        _ = (Z 4++Z (n+1))++(w "10"++body (next g)) :=
          congrArg (fun l => l++(w "10"++body (next g))) (rep_add [false] 4 (n+1)).symm
        _ = _ := by simp only [List.append_assoc]; rfl
    rw [he]
    simpa only [cfg,enc,rep,List.append_assoc,List.cons_append,List.nil_append] using
      finish v (Z (n+1)++w "10"++body (next g))
  exact join0 h12345 (by simpa only [List.append_assoc] using h6')

def itinerary : Nat → G
  | 0 => .last
  | n+1 => next (itinerary n)

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (fun n => cfg n (itinerary n)) 63
    (fun n => epochCost v n (itinerary n)) (entry v)
    (by intro n; unfold epochCost; omega)
    (by intro n; exact epoch v n (itinerary n)) m hm

#print axioms trans
#print axioms epoch
#print axioms never

namespace LB
def table := BB6.Agent29D122GapCounterPair.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent29D122GapCounterPair.never false m hm
#print axioms never
end LB
namespace RF
def table := BB6.Agent29D122GapCounterPair.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent29D122GapCounterPair.never true m hm
#print axioms never
end RF
end BB6.Agent29D122GapCounterPair
