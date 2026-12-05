import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent29D116TernaryCounter
open BB6Coverage BB6Coverage.Agent31Pump Lean

syntax "w" str : term
macro_rules
  | `(w $s:str) => do
    let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else `(false)
    `([$xs.toArray,*])

inductive V where
  | lc_la | lc_rb | le_rb | la_rb | ra_rb | lb_rb | ra_la | rb_rb
  deriving DecidableEq, Repr

def table (v : V) : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 0, true => some (some (match v with
      | .lc_la | .lc_rb => ⟨false,false,2⟩
      | .le_rb => ⟨false,false,4⟩
      | .la_rb => ⟨true,false,0⟩
      | .ra_rb | .ra_la => ⟨true,true,0⟩
      | .rb_rb => ⟨true,true,1⟩
      | .lb_rb => ⟨true,false,1⟩))
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some (match v with
      | .lc_la | .ra_la => ⟨false,false,0⟩
      | _ => ⟨true,true,1⟩))
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true => some (some ⟨true,true,5⟩)
  | 3, false => some (some ⟨false,false,3⟩)
  | 3, true => some (some ⟨true,false,4⟩)
  | 4, false => some (some ⟨false,true,5⟩)
  | 4, true => some (some ⟨false,false,4⟩)
  | 5, false => some (some ⟨true,true,0⟩)
  | _, _ => none

def A (l r : List Bool) : Z0 := ⟨0,l,r⟩
def E (l r : List Bool) : Z0 := ⟨4,l,r⟩
abbrev d0 : List Bool := w "0000"
abbrev d1 : List Bool := w "1000"
abbrev d2 : List Bool := w "0100"
abbrev U (n : Nat) : List Bool := rep (w "1111") n
abbrev Z (n : Nat) : List Bool := rep d0 n

/-- Left stack includes the scanned zero and a *retained* zero below the
    unary frame. That bottom zero is essential for literal zipper equality. -/
def P (n : Nat) (L : List Bool) : List Bool :=
  w "01" ++ U n ++ false::L

def pre1 (v : V) : Nat := match v with | .lc_la => 11 | .ra_la => 9 | _ => 7
def i0Cost (n : Nat) : Nat := 6+4*n+4
def i1Cost (v : V) (n : Nat) : Nat := pre1 v+4*n+5

private theorem enter0 (v : V) (L R : List Bool) :
    run0 (table v) 6 (A (w "01"++L) (d0++R)) =
      some (E (w "11"++L) (d1++R)) := by cases v <;> rfl

private theorem enter1 (v : V) (L R : List Bool) :
    run0 (table v) (pre1 v) (A (w "01"++L) (d1++R)) =
      some (E (w "111"++L) (w "100"++R)) := by cases v <;> rfl

private theorem enter0Root (v : V) (L : List Bool) :
    run0 (table v) 6 (A (w "01"++L) []) =
      some (E (w "11"++L) (w "100")) := by cases v <;> rfl

private theorem enter1Root (v : V) (L : List Bool) :
    run0 (table v) (pre1 v) (A (w "01"++L) (w "100")) =
      some (E (w "111"++L) (w "100")) := by cases v <;> rfl

private theorem sweepTwo (v : V) (n : Nat) (L R : List Bool) :
    run0 (table v) (4*n) (E (w "11"++U n++L) R) =
      some (E (w "11"++L) (Z n++R)) := by
  simpa only [E,List.nil_append] using
    sweepL (table v) 4 (w "11") [] (w "1111") d0 4
      (by intro L R; cases v <;> rfl) n L R

private theorem sweepThree (v : V) (n : Nat) (L R : List Bool) :
    run0 (table v) (4*n) (E (w "111"++U n++L) R) =
      some (E (w "111"++L) (Z n++R)) := by
  simpa only [E,List.nil_append] using
    sweepL (table v) 4 (w "111") [] (w "1111") d0 4
      (by intro L R; cases v <;> rfl) n L R

private theorem exit0 (v : V) (L R : List Bool) :
    run0 (table v) 4 (E (w "110"++L) R) =
      some (A (w "010"++L) R) := by cases v <;> rfl

private theorem exit1 (v : V) (L R : List Bool) :
    run0 (table v) 5 (E (w "1110"++L) R) =
      some (A (w "010"++L) (false::R)) := by cases v <;> rfl

private theorem zero_move (n : Nat) (R : List Bool) :
    false::(Z n++R) = Z n++false::R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false::false::false::false::false::(Z n++R) =
      false::false::false::false::(Z n++false::R)
    exact congrArg (fun x => false::false::false::false::x) ih

/-- Reset all n low digits to zero and change the next digit 0→1. -/
theorem init0 (v : V) (n : Nat) (L R : List Bool) :
    run0 (table v) (i0Cost n) (A (P n L) (d0++R)) =
      some (A (P 0 L) (Z n++(d1++R))) := by
  have h1 := enter0 v (U n++false::L) R
  have h2 := sweepTwo v n (false::L) (d1++R)
  have h3 := exit0 v L (Z n++(d1++R))
  exact join0 (join0 h1 h2) h3

/-- Reset all n low digits to zero and change the next digit 1→2. -/
theorem init1 (v : V) (n : Nat) (L R : List Bool) :
    run0 (table v) (i1Cost v n) (A (P n L) (d1++R)) =
      some (A (P 0 L) (Z n++(d2++R))) := by
  have h1 := enter1 v (U n++false::L) R
  have h2 := sweepThree v n (false::L) (w "100"++R)
  have h3 := exit1 v L (Z n++(w "100"++R))
  rw [zero_move n (w "100"++R)] at h3
  exact join0 (join0 h1 h2) h3

/-- Exhausted digit 2 is moved to the unary left stack in four steps. -/
theorem pop (v : V) (n : Nat) (L R : List Bool) :
    run0 (table v) 4 (A (P n L) (d2++R)) =
      some (A (P (n+1) L) R) := by cases v <;> rfl

def drainCost (v : V) : Nat → Nat
  | 0 => 0
  | n+1 => drainCost v n+i0Cost n+drainCost v n+i1Cost v n+drainCost v n+4

/-- Exhaust n zero digits, including all carries, with both tails opaque.
    This is the induction missing from the earlier finite gap-vector trace. -/
theorem drain (v : V) (n : Nat) (L R : List Bool) :
    run0 (table v) (drainCost v n) (A (P 0 L) (Z n++R)) =
      some (A (P n L) R) := by
  induction n generalizing L R with
  | zero => rfl
  | succ n ih =>
    have hz : Z (n+1)++R = Z n++(d0++R) := calc
      _ = (d0++Z n)++R := rfl
      _ = (Z n++d0)++R :=
        congrArg (fun x => x++R) (rep_snoc d0 n).symm
      _ = _ := List.append_assoc _ _ _
    rw [hz]
    exact join0 (join0 (join0 (join0 (join0
      (ih L (d0++R)) (init0 v n L R))
      (ih L (d1++R))) (init1 v n L R))
      (ih L (d2++R))) (pop v n L R)

private theorem init0Root (v : V) (n : Nat) (L : List Bool) :
    run0 (table v) (i0Cost n) (A (P n L) []) =
      some (A (P 0 L) (Z n++w "100")) := by
  have h1 := enter0Root v (U n++false::L)
  have h2 := sweepTwo v n (false::L) (w "100")
  have h3 := exit0 v L (Z n++w "100")
  exact join0 (join0 h1 h2) h3

private theorem init1Root (v : V) (n : Nat) (L : List Bool) :
    run0 (table v) (i1Cost v n) (A (P n L) (w "100")) =
      some (A (P 0 L) (Z n++d2)) := by
  have h1 := enter1Root v (U n++false::L)
  have h2 := sweepThree v n (false::L) (w "100")
  have h3 := exit1 v L (Z n++w "100")
  rw [zero_move n (w "100")] at h3
  exact join0 (join0 h1 h2) h3

def rootCost (v : V) (n : Nat) : Nat :=
  i0Cost n+drainCost v n+i1Cost v n+drainCost v n+4

/-- Complete root epoch, retaining the exact finite zipper lists. -/
theorem root_step (v : V) (n : Nat) (L : List Bool) :
    run0 (table v) (rootCost v n) (A (P n L) []) =
      some (A (P (n+1) L) []) := by
  have h4 := drain v n L d2
  have h5 := pop v n L []
  simp only [List.append_nil] at h5
  exact join0 (join0 (join0 (join0
    (init0Root v n L) (drain v n L (w "100")))
    (init1Root v n L)) h4) h5

theorem rootCost_recurrence (v : V) (n : Nat) :
    rootCost v (n+1) = 3*rootCost v n+8 := by
  simp only [rootCost,drainCost,i0Cost,i1Cost]
  omega

def entry (v : V) : Nat := match v with
  | .lc_la => 27 | .lc_rb => 27 | .le_rb => 39
  | .la_rb => 28 | .ra_rb => 25 | .lb_rb => 37
  | .ra_la => 25 | .rb_rb => 35

private theorem entry_ok (v : V) :
    run0 (table v) (entry v) ⟨0,[],[]⟩ = some (A (P 1 []) []) := by
  cases v <;> rfl

theorem never (v : V) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (fun n => A (P (n+1) []) []) (entry v)
    (fun n => rootCost v (n+1)) (entry_ok v)
    (by intro n; unfold rootCost i0Cost; omega)
    (fun n => root_step v (n+1) []) m hm

#print axioms drain
#print axioms root_step
#print axioms rootCost_recurrence
#print axioms never

namespace LC_LA
def table := BB6.Agent29D116TernaryCounter.table .lc_la
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent29D116TernaryCounter.never .lc_la m hm
#print axioms never
end LC_LA
namespace LC_RB
def table := BB6.Agent29D116TernaryCounter.table .lc_rb
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent29D116TernaryCounter.never .lc_rb m hm
#print axioms never
end LC_RB
namespace LE_RB
def table := BB6.Agent29D116TernaryCounter.table .le_rb
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent29D116TernaryCounter.never .le_rb m hm
#print axioms never
end LE_RB
namespace LA_RB
def table := BB6.Agent29D116TernaryCounter.table .la_rb
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent29D116TernaryCounter.never .la_rb m hm
#print axioms never
end LA_RB
namespace RA_RB
def table := BB6.Agent29D116TernaryCounter.table .ra_rb
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent29D116TernaryCounter.never .ra_rb m hm
#print axioms never
end RA_RB
namespace LB_RB
def table := BB6.Agent29D116TernaryCounter.table .lb_rb
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent29D116TernaryCounter.never .lb_rb m hm
#print axioms never
end LB_RB
namespace RA_LA
def table := BB6.Agent29D116TernaryCounter.table .ra_la
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent29D116TernaryCounter.never .ra_la m hm
#print axioms never
end RA_LA
namespace RB_RB
def table := BB6.Agent29D116TernaryCounter.table .rb_rb
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent29D116TernaryCounter.never .rb_rb m hm
#print axioms never
end RB_RB
end BB6.Agent29D116TernaryCounter
