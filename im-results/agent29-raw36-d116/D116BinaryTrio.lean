import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent29D116BinaryTrio
open BB6Coverage BB6Coverage.Agent31Pump Lean

syntax "w" str : term
macro_rules
  | `(w $s:str) => do
    let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else `(false)
    `([$xs.toArray,*])

inductive V where
  | LC | LD | RD
  deriving DecidableEq, Repr

def table (v : V) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => none
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,false,5⟩)
  | 4,true => some (some ⟨false,false,0⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some (match v with | .LC => ⟨false,false,2⟩ | .LD => ⟨false,false,3⟩ | .RD => ⟨false,true,3⟩))
  | _,_ => none

def B (l r : List Bool) : Z0 := ⟨1,l,r⟩
def C (l r : List Bool) : Z0 := ⟨2,l,r⟩
def F (l r : List Bool) : Z0 := ⟨5,l,r⟩
abbrev U (n : Nat) : List Bool := rep (w "11") n
abbrev Z (n : Nat) : List Bool := rep (w "00") n
abbrev S : List Bool := w "000100100"
def word (n : Nat) (R : List Bool) : List Bool := U n ++ w "111" ++ S ++ R

def baseCost (v : V) : Nat := match v with | .LD => 29 | _ => 31
def pushCost (v : V) : Nat := match v with | .LD => 30 | _ => 32

private theorem base (v : V) (L R : List Bool) :
    run0 (table v) (baseCost v) (F (false::L) (false::word 0 R)) =
      some (C L (word 1 R)) := by cases v <;> rfl

private theorem enter (v : V) (L R : List Bool) :
    run0 (table v) 2 (F (false::L) (w "01"++R)) =
      some (B (w "111"++L) R) := by cases v <;> rfl

private theorem read_one (v : V) (L R : List Bool) :
    run0 (table v) 2 (B (true::L) (w "11"++R)) =
      some (B (w "100"++L) R) := by cases v <;> rfl

private theorem read_n (v : V) (n : Nat) (L R : List Bool) :
    run0 (table v) (2*n) (B (true::L) (U n++R)) =
      some (B (true::Z n++L) R) := by
  simpa only [B,List.nil_append,List.cons_append] using
    sweepR (table v) 1 [true] [] (w "11") (w "00") 2 (read_one v) n L R

private theorem push_end (v : V) (L R : List Bool) :
    run0 (table v) (pushCost v) (B (true::L) (w "1111"++S++R)) =
      some (F (false::L) (false::word 0 R)) := by cases v <;> rfl

private theorem push (v : V) (n : Nat) (L R : List Bool) :
    run0 (table v) (2+2*n+pushCost v) (F (false::L) (false::word (n+1) R)) =
      some (F (false::Z n++w "11"++L) (false::word 0 R)) := by
  have h1 := enter v L (U n++w "1111"++S++R)
  have h1' : run0 (table v) 2 (F (false::L) (false::word (n+1) R)) =
      some (B (w "111"++L) (U n++w "1111"++S++R)) := by
    clear h1
    have hw : U (n+1) ++ w "111" = true :: (U n ++ w "1111") := by
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [rep,List.cons_append,List.nil_append] at *
        exact congrArg (fun l => true :: true :: l) ih
    simpa only [word,hw,List.append_assoc,List.cons_append,List.nil_append] using enter v L (U n++w "1111"++S++R)
  have h2 := read_n v n (w "11"++L) (w "1111"++S++R)
  have h12 := join0 h1' (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2)
  exact join0 h12 (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using push_end v (Z n++w "11"++L) R)

private theorem carry (v : V) (L R : List Bool) :
    run0 (table v) 3 (C (w "00"++L) (true::R)) =
      some (F (false::L) (w "01"++R)) := by cases v <;> rfl

private theorem pop (v : V) (L R : List Bool) :
    run0 (table v) 2 (C (w "11"++L) R) =
      some (C L (w "11"++R)) := by cases v <;> rfl

/-- Exact finite call cost. Each carry stack level doubles the previous
call and adds five primitive transitions. -/
def callCost (v : V) : Nat → Nat
  | 0 => baseCost v
  | n+1 => 2*callCost v n+5

def Call (v : V) (n : Nat) : Prop := ∀ L R : List Bool,
    run0 (table v) (callCost v n) (F (false::L) (false::word n R)) = some (C L (word (n+1) R))

private theorem carry_word (v : V) (k : Nat) (L R : List Bool) :
    run0 (table v) 3 (C (w "00"++L) (word k R)) =
      some (F (false::L) (false::word k R)) := by
  cases v <;> cases k <;> rfl

private theorem pop_word (v : V) (k : Nat) (L R : List Bool) :
    run0 (table v) 2 (C (w "11"++L) (word k R)) =
      some (C L (word (k+1) R)) := by
  simpa only [word,rep,List.append_assoc] using pop v L (word k R)

private def chainCost (v : V) : Nat → Nat → Nat
  | 0,_ => 2
  | j+1,k => 3+callCost v k+chainCost v j (k+1)

private theorem chainCost_id (v : V) (j k : Nat) :
    chainCost v j k+callCost v k+2*j = callCost v (k+j)+2 := by
  induction j generalizing k with
  | zero => simp [chainCost]; omega
  | succ j ih =>
    have h := ih (k+1)
    rw [show k+1+j=k+(j+1) by omega] at h
    rw [callCost] at h
    simp only [chainCost]
    omega

/-- Consume j pairs of zeros using only already established smaller calls,
then consume the pair of ones at the bottom of the recursion frame. -/
private theorem chain (v : V) (N : Nat) (H : ∀ k ≤ N, Call v k)
    (j k : Nat) (hk : k+j ≤ N+1) (L R : List Bool) :
    run0 (table v) (chainCost v j k) (C (Z j++w "11"++L) (word k R)) =
      some (C L (word (k+j+1) R)) := by
  induction j generalizing k with
  | zero =>
    simpa only [chainCost,rep,List.nil_append,Nat.add_zero] using pop_word v k L R
  | succ j ih =>
    have h1 := carry_word v k (Z j++w "11"++L) R
    have h2 := H k (by omega) (Z j++w "11"++L) R
    have h3 := ih (k+1) (by omega)
    have hs := join0 (join0 h1 h2) h3
    rw [show k+1+j+1=k+(j+1)+1 by omega] at hs
    simpa only [chainCost,rep,List.append_assoc] using hs

/-- Induction on the right counter, with a binary carry stack of zero/one pairs. -/
theorem call (v : V) (n : Nat) : Call v n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact base v
    | succ n =>
      intro L R
      have h1 := push v n L R
      have h2 := base v (Z n++w "11"++L) R
      have h3 := chain v n (fun k hk => ih k (by omega)) n 1 (by omega) L R
      have hs := join0 (join0 h1 (by simpa only [List.append_assoc,List.cons_append] using h2)) h3
      rw [show 1+n+1=n+1+1 by omega] at hs
      have hp : pushCost v = baseCost v+1 := by cases v <;> rfl
      have hcost : 2+2*n+pushCost v+baseCost v+chainCost v n 1=callCost v (n+1) := by
        rw [hp]
        -- Keep the recurrence at n+1 folded; unfold only the constant call at 1.
        have hcc := chainCost_id v n 1
        rw [show 1+n=n+1 by omega] at hcc
        change chainCost v n 1+(2*baseCost v+5)+2*n=callCost v (n+1)+2 at hcc
        omega
      rw [hcost] at hs
      exact hs

private theorem root_enter (v : V) (n : Nat) :
    run0 (table v) 3 (C [] (word n [])) = some (F [] (false::word n [])) := by
  cases v <;> cases n <;> rfl

private theorem empty_eq (v : V) (t : Nat) (R : List Bool) (ht : 0 < t) :
    run0 (table v) t (F [] R) = run0 (table v) t (F [false] R) := by
  cases t with
  | zero => omega
  | succ t => cases v <;> rfl

private theorem cost_pos (v : V) (n : Nat) : 0 < callCost v n := by
  cases n with
  | zero => cases v <;> decide
  | succ n => simp only [callCost]; omega

private theorem root_step (v : V) (n : Nat) :
    run0 (table v) (3+callCost v n) (C [] (word n [])) =
      some (C [] (word (n+1) [])) := by
  have h := call v n [] []
  rw [← empty_eq v (callCost v n) _ (cost_pos v n)] at h
  exact join0 (root_enter v n) h

def entry (v : V) : Nat := match v with | .LD => 57 | _ => 63
private theorem entry_ok (v : V) : run0 (table v) (entry v) ⟨0,[],[]⟩ =
    some (C [] (word 0 [])) := by cases v <;> rfl

theorem never (v : V) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (fun n => C [] (word n [])) (entry v)
    (fun n => 3+callCost v n) (entry_ok v)
    (by intro n; omega) (root_step v) m hm

#print axioms call
#print axioms never
namespace LC
 def table := BB6.Agent29D116BinaryTrio.table .LC
 theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
   BB6.Agent29D116BinaryTrio.never .LC m hm
 #print axioms never
end LC
namespace LD
 def table := BB6.Agent29D116BinaryTrio.table .LD
 theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
   BB6.Agent29D116BinaryTrio.never .LD m hm
 #print axioms never
end LD
namespace RD
 def table := BB6.Agent29D116BinaryTrio.table .RD
 theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
   BB6.Agent29D116BinaryTrio.never .RD m hm
 #print axioms never
end RD
end BB6.Agent29D116BinaryTrio
