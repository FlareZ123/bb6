import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E0RFFive
open BB6Coverage BB6Coverage.Agent31Pump

inductive Binary where
  | left | right | d | b
inductive Variant where
  | bin (v : Binary)
  | tern (e : Bool)

def b1 : Variant → Move
  | .bin .left => ⟨true,false,5⟩
  | _ => ⟨true,true,5⟩
def f1 : Variant → Move
  | .bin .left | .bin .right => ⟨true,true,5⟩
  | .bin .d => ⟨false,true,3⟩
  | .bin .b => ⟨true,true,1⟩
  | .tern false => ⟨false,false,0⟩
  | .tern true => ⟨false,false,4⟩

def table (v : Variant) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some (b1 v))
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some (f1 v))
  | _,_ => none

abbrev U (n : Nat) := List.replicate n true
abbrev V (n : Nat) := List.replicate n false
def zeroDigit : List Bool := [false,false,false,false,false]
def oneDigit : List Bool := [true,true,true,false,false]
def twoDigit : List Bool := [false,false,true,false,false]
def scan (n : Nat) (w : List Bool) : Z0 := ⟨0,false::(U (1+5*n)++[false]),w⟩
def home (w : List Bool) : Z0 := ⟨4,[false],[false,false]++w⟩
def clear (n : Nat) (w : List Bool) : Z0 := ⟨0,U (2+5*n)++[false],w⟩

theorem startScan (v : Variant) (w : List Bool) :
    run0 (table v) 2 (home w) = some (scan 0 w) := by rfl

theorem zeroStep (v : Variant) (n : Nat) (R : List Bool) :
    run0 (table v) 6 (scan n (zeroDigit++R)) = some (clear n (oneDigit++R)) := by
  simp only [U,scan,clear,show 2+5*n=1+(1+5*n) by omega,← List.replicate_append_replicate,List.append_assoc]
  rfl

theorem cleanE (v : Variant) (n : Nat) (R : List Bool) :
    run0 (table v) n ⟨4,U n++[false],R⟩ = some ⟨4,[false],V n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h : run0 (table v) 1 ⟨4,true::(U n++[false]),R⟩ =
        some ⟨4,U n++[false],false::R⟩ := by rfl
    have H := join0 h (ih (false::R))
    have e : V (n+1)++R = V n++false::R := by
      simp only [V,← List.replicate_append_replicate,List.append_assoc]; rfl
    rw [e,show n+1=1+n by omega]
    have eL : U (1+n) = true::U n := by
      simp only [U,← List.replicate_append_replicate]; rfl
    rw [eL]
    exact H

theorem cleanA (v : Variant) (n : Nat) (R : List Bool) :
    run0 (table v) (n+1) ⟨0,true::(U n++[false]),R⟩ =
    some ⟨4,[false],V (n+1)++R⟩ := by
  have h : run0 (table v) 1 ⟨0,true::(U n++[false]),R⟩ =
      some ⟨4,U n++[false],false::R⟩ := by rfl
  have H := join0 h (cleanE v n (false::R))
  have e : V (n+1)++R = V n++false::R := by
    simp only [V,← List.replicate_append_replicate,List.append_assoc]; rfl
  rw [e,show n+1=1+n by omega]
  exact H

theorem clearRun (v : Variant) (n : Nat) (R : List Bool) :
    run0 (table v) (2+5*n) (clear n R) = some (home (V (5*n)++R)) := by
  have h := cleanA v (1+5*n) R
  have hL : U (2+5*n)++[false] = true::(U (1+5*n)++[false]) := by
    simp only [U,show 2+5*n=1+(1+5*n) by omega,← List.replicate_append_replicate,List.append_assoc]; rfl
  have hR : V (1+5*n+1)++R = [false,false]++(V (5*n)++R) := by
    simp only [V,show 1+5*n+1=2+5*n by omega,← List.replicate_append_replicate,List.append_assoc]; rfl
  rw [hR,show 1+5*n+1=2+5*n by omega] at h
  unfold clear home
  rw [hL]
  exact h

-- The binary modes use a fixed-width 00000/11100 counter with a
-- small terminal word. The two F1=1RF variants use a three-phase sentinel.
def carryCost : Binary → Nat
  | .left => 7 | .right => 5 | .d => 7 | .b => 5

theorem binCarry (v : Binary) (n : Nat) (R : List Bool) :
    run0 (table (.bin v)) (carryCost v) (scan n (oneDigit++R)) =
    some (scan (n+1) R) := by
  cases v <;> simp only [scan,U,show 1+5*(n+1)=5+(1+5*n) by omega,← List.replicate_append_replicate,List.append_assoc] <;> rfl

inductive Tail : Binary → Type where
  | left0 : Tail .left
  | left1 : Tail .left
  | left2 : Tail .left
  | right0 : Tail .right
  | right1 : Tail .right
  | right2 : Tail .right
  | d : Tail .d
  | b : Tail .b

def tailWord : {v : Binary} → Tail v → List Bool
  | _, .left0 | _, .right0 => [true,true]
  | _, .left1 | _, .right1 => [false,false,false,false,true,true,true]
  | _, .left2 | _, .right2 => [true,true,true,false,true,true,true]
  | _, .d => [true,true,true]
  | _, .b => [false,false,true,true,true]

def binWord {v : Binary} (xs : List Bool) (s : Tail v) : List Bool :=
  match xs with
  | [] => tailWord s
  | false::ys => zeroDigit ++ binWord ys s
  | true::ys => oneDigit ++ binWord ys s

theorem binZeros {v : Binary} (n : Nat) (xs : List Bool) (s : Tail v) :
    binWord (List.replicate n false++xs) s = V (5*n)++binWord xs s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,binWord,ih,zeroDigit]
    simp only [V,show 5*(n+1)=5+5*n by omega,← List.replicate_append_replicate,List.append_assoc]
    rfl

/-- Overflow and sentinel changes, at the current carry depth. -/
def tailNext : {v : Binary} → Tail v → Bool × Tail v
  | _, .left0 => (false,.left1)
  | _, .left1 => (false,.left2)
  | _, .left2 => (true,.left0)
  | _, .right0 => (false,.right1)
  | _, .right1 => (false,.right2)
  | _, .right2 => (true,.right0)
  | _, .d => (true,.d)
  | _, .b => (true,.b)

def tailCost : {v : Binary} → Tail v → Nat
  | _, .left0 => 12 | _, .right0 => 10
  | _, .left1 | _, .right1 => 6
  | _, .left2 => 7 | _, .right2 => 5
  | _, .d => 13 | _, .b => 15

def tailClean : {v : Binary} → Tail v → Nat
  | _, .left0 | _, .right0 => 6
  | _, .left1 | _, .right1 => 2
  | _, .left2 | _, .right2 | _, .d => 7
  | _, .b => 9

def tailR : {v : Binary} → Tail v → List Bool
  | _, .left0 | _, .right0 | _, .d | _, .b => [true,true,true]
  | _, .left1 | _, .right1 => [true,true,true,false,true,true,true]
  | _, .left2 | _, .right2 => [true,true]

theorem tailStep {v : Binary} (s : Tail v) (n : Nat) :
    run0 (table (.bin v)) (tailCost s) (scan n (tailWord s)) =
    some ⟨0,U (tailClean s+5*n)++[false],tailR s⟩ := by
  cases s <;> simp only [tailCost,tailWord,tailClean,tailR,scan,U] <;>
    first
    | (rw [show 6+5*n=5+(1+5*n) by omega]; simp only [← List.replicate_append_replicate,List.append_assoc]; rfl)
    | (rw [show 2+5*n=1+(1+5*n) by omega]; simp only [← List.replicate_append_replicate,List.append_assoc]; rfl)
    | (rw [show 7+5*n=6+(1+5*n) by omega]; simp only [← List.replicate_append_replicate,List.append_assoc]; rfl)
    | (rw [show 9+5*n=8+(1+5*n) by omega]; simp only [← List.replicate_append_replicate,List.append_assoc]; rfl)

theorem tailResume {v : Binary} (s : Tail v) (n : Nat) :
    ∃ (t : Nat) (xs : List Bool) (s' : Tail v), 0<t ∧ run0 (table (.bin v)) t (scan n (tailWord s)) = some (home (binWord xs s')) := by
  let nxt := tailNext s
  have h := tailStep s n
  have hp : 0 < tailClean s := by cases s <;> decide
  have hL : U (tailClean s+5*n)++[false] = true::(U (tailClean s+5*n-1)++[false]) := by
    have he : tailClean s+5*n = (tailClean s+5*n-1)+1 := by omega
    calc
      _ = U ((tailClean s+5*n-1)+1)++[false] := congrArg (fun k => U k ++ [false]) he
      _ = _ := rfl
  rw [hL] at h
  have H := join0 h (cleanA (.bin v) (tailClean s+5*n-1) (tailR s))
  have hcost : tailClean s+5*n-1+1 = tailClean s+5*n := by omega
  rw [hcost] at H
  refine ⟨tailCost s+(tailClean s+5*n),List.replicate (n+if nxt.1 then 1 else 0) false,nxt.2,by omega,?_⟩
  have hR : V (tailClean s+5*n)++tailR s = [false,false]++binWord (List.replicate (n+if nxt.1 then 1 else 0) false) nxt.2 := by
    have hz := binZeros (n+if nxt.1 then 1 else 0) [] nxt.2
    rw [List.append_nil] at hz
    rw [hz]
    cases s <;> simp only [nxt,tailNext,tailClean,tailR,binWord,tailWord,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero, V] <;>
      first
      | (change V (6+5*n)++[true,true,true] = V 2 ++ (V (5*n) ++ (V 4 ++ [true,true,true])); simp only [← List.append_assoc,List.replicate_append_replicate]; rw [show 2+(5*n+4)=6+5*n by omega])
      | (change V (7+5*n)++[true,true] = (V 2 ++ V (5*(n+1)))++[true,true]; simp only [List.replicate_append_replicate]; rw [show 2+5*(n+1)=7+5*n by omega])
      | (change V (7+5*n)++[true,true,true] = (V 2 ++ V (5*(n+1)))++[true,true,true]; simp only [List.replicate_append_replicate]; rw [show 2+5*(n+1)=7+5*n by omega])
      | (change V (9+5*n)++[true,true,true] = V 2 ++ (V (5*(n+1)) ++ (V 2 ++ [true,true,true])); simp only [← List.append_assoc,List.replicate_append_replicate]; rw [show 2+(5*(n+1)+2)=9+5*n by omega])
      | (simp only [← List.replicate_append_replicate,List.append_assoc]; rfl)
  rw [hR] at H
  exact H

theorem binResume {v : Binary} (xs : List Bool) (s : Tail v) (n : Nat) :
    ∃ (t : Nat) (ys : List Bool) (s' : Tail v), 0<t ∧ run0 (table (.bin v)) t (scan n (binWord xs s)) = some (home (binWord ys s')) := by
  induction xs generalizing n with
  | nil => exact tailResume s n
  | cons b xs ih =>
    cases b with
    | false =>
      have h := join0 (zeroStep (.bin v) n (binWord xs s)) (clearRun (.bin v) n (oneDigit++binWord xs s))
      refine ⟨6+(2+5*n),List.replicate n false++true::xs,s,by omega,?_⟩
      rw [binZeros]
      exact h
    | true =>
      obtain ⟨t,ys,s',ht,hr⟩ := ih (n+1)
      exact ⟨carryCost v+t,ys,s',by omega,join0 (binCarry v n (binWord xs s)) hr⟩

def binEntryCost : Binary → Nat
  | .left | .right => 11 | .d => 21 | .b => 25
def binEntryTail : (v : Binary) → Tail v
  | .left => .left0 | .right => .right0 | .d => .d | .b => .b

theorem binEntry (v : Binary) :
    run0 (table (.bin v)) (binEntryCost v) ⟨0,[],[]⟩ = some (home (binWord [] (binEntryTail v))) := by cases v <;> rfl

theorem binArbitrary (v : Binary) (k : Nat) :
    ∃ (t : Nat) (xs : List Bool) (s : Tail v), k≤t ∧ run0 (table (.bin v)) t ⟨0,[],[]⟩ = some (home (binWord xs s)) := by
  induction k with
  | zero => exact ⟨binEntryCost v,[],binEntryTail v,by omega,binEntry v⟩
  | succ k ih =>
    obtain ⟨t,xs,s,ht,hr⟩ := ih
    obtain ⟨d,ys,s',hd,hs⟩ := binResume xs s 0
    exact ⟨t+(2+d),ys,s',by omega,join0 hr (join0 (startScan (.bin v) (binWord xs s)) hs)⟩

-- Two related ternary counters: 00000 -> 11100 -> 00100 -> carry.
inductive Digit where | zero | one | two

def tDigit : Digit → List Bool
  | .zero => zeroDigit | .one => oneDigit | .two => twoDigit

def tTail (s : Bool) : List Bool := if s then [false,false,true] else [true,true,true]
def tWord (xs : List Digit) (s : Bool) : List Bool :=
  match xs with
  | [] => tTail s
  | b::ys => tDigit b ++ tWord ys s

theorem tZeros (n : Nat) (xs : List Digit) (s : Bool) :
    tWord (List.replicate n .zero++xs) s = V (5*n)++tWord xs s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,tWord,ih,tDigit,zeroDigit]
    simp only [V,show 5*(n+1)=5+5*n by omega,← List.replicate_append_replicate,List.append_assoc]
    rfl

theorem tCarry (e : Bool) (n : Nat) (R : List Bool) :
    run0 (table (.tern e)) 7 (scan n (twoDigit++R)) = some (scan (n+1) R) := by
  cases e <;> simp only [scan,U,show 1+5*(n+1)=5+(1+5*n) by omega,← List.replicate_append_replicate,List.append_assoc] <;> rfl

theorem tOne (e : Bool) (n : Nat) (R : List Bool) :
    run0 (table (.tern e)) 4 (scan n (oneDigit++R)) = some ⟨4,U (2+5*n)++[false],twoDigit++R⟩ := by
  cases e <;> simp only [scan,U,show 2+5*n=1+(1+5*n) by omega,← List.replicate_append_replicate,List.append_assoc] <;> rfl

theorem tTailFalse (e : Bool) (n : Nat) :
    run0 (table (.tern e)) 4 (scan n (tTail false)) = some ⟨4,U (2+5*n)++[false],tTail true⟩ := by
  cases e <;> simp only [scan,U,show 2+5*n=1+(1+5*n) by omega,← List.replicate_append_replicate,List.append_assoc] <;> rfl

theorem tTailTrue (e : Bool) (n : Nat) :
    run0 (table (.tern e)) 13 (scan n (tTail true)) = some ⟨0,U (7+5*n)++[false],tTail false⟩ := by
  cases e <;> simp only [scan,U,show 7+5*n=6+(1+5*n) by omega,← List.replicate_append_replicate,List.append_assoc] <;> rfl

theorem tCleanE (e : Bool) (n : Nat) (R : List Bool) :
    run0 (table (.tern e)) (2+5*n) ⟨4,U (2+5*n)++[false],R⟩ = some (home (V (5*n)++R)) := by
  have h := cleanE (.tern e) (2+5*n) R
  have hR : V (2+5*n)++R = [false,false]++(V (5*n)++R) := by
    simp only [V,← List.replicate_append_replicate,List.append_assoc]; rfl
  rw [hR] at h
  exact h

theorem tResume (e : Bool) (xs : List Digit) (s : Bool) (n : Nat) :
    ∃ t ys s', 0<t ∧ run0 (table (.tern e)) t (scan n (tWord xs s)) = some (home (tWord ys s')) := by
  induction xs generalizing n with
  | nil =>
    cases s with
    | false =>
      have h := join0 (tTailFalse e n) (tCleanE e n (tTail true))
      refine ⟨4+(2+5*n),List.replicate n .zero,true,by omega,?_⟩
      have hz := tZeros n [] true
      rw [List.append_nil] at hz
      rw [hz]
      exact h
    | true =>
      have h := tTailTrue e n
      have he : U (7+5*n)++[false] = U (2+5*(n+1))++[false] := by congr 2 <;> omega
      rw [he] at h
      have H := join0 h (clearRun (.tern e) (n+1) (tTail false))
      refine ⟨13+(2+5*(n+1)),List.replicate (n+1) .zero,false,by omega,?_⟩
      have hz := tZeros (n+1) [] false
      rw [List.append_nil] at hz
      rw [hz]
      exact H
  | cons b xs ih =>
    cases b with
    | zero =>
      have h := join0 (zeroStep (.tern e) n (tWord xs s)) (clearRun (.tern e) n (oneDigit++tWord xs s))
      refine ⟨6+(2+5*n),List.replicate n .zero++Digit.one::xs,s,by omega,?_⟩
      rw [tZeros]
      exact h
    | one =>
      have h := join0 (tOne e n (tWord xs s)) (tCleanE e n (twoDigit++tWord xs s))
      refine ⟨4+(2+5*n),List.replicate n .zero++Digit.two::xs,s,by omega,?_⟩
      rw [tZeros]
      exact h
    | two =>
      obtain ⟨t,ys,s',ht,hr⟩ := ih (n+1)
      exact ⟨7+t,ys,s',by omega,join0 (tCarry e n (tWord xs s)) hr⟩

theorem tEntry (e : Bool) :
    run0 (table (.tern e)) 29 ⟨0,[],[]⟩ = some (home (tWord [] false)) := by cases e <;> rfl

theorem tArbitrary (e : Bool) (k : Nat) :
    ∃ t xs s, k≤t ∧ run0 (table (.tern e)) t ⟨0,[],[]⟩ = some (home (tWord xs s)) := by
  induction k with
  | zero => exact ⟨29,[],false,by omega,tEntry e⟩
  | succ k ih =>
    obtain ⟨t,xs,s,ht,hr⟩ := ih
    obtain ⟨d,ys,s',hd,hs⟩ := tResume e xs s 0
    exact ⟨t+(2+d),ys,s',by omega,join0 hr (join0 (startScan (.tern e) (tWord xs s)) hs)⟩

#print axioms binArbitrary
#print axioms tArbitrary
theorem live_of_arbitrary (p : PartialMachine)
    (arbitrary : ∀ k, ∃ t z, k ≤ t ∧ run0 p t ⟨0,[],[]⟩ = some z)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨t,z0,ht,hr⟩ := arbitrary n
  have hproj : (BB6Coverage.Agent50Zipper.zrun p t start).map project = some z0 :=
    (run_project p t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun p t start with
  | none => simp [h] at hproj
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound p m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

theorem binNever (v : Binary) (m : Machine) (hm : compatible (table (.bin v)) m) : NeverHalts m := by
  apply live_of_arbitrary (table (.bin v)) _ m hm
  intro k
  obtain ⟨t,xs,s,ht,hr⟩ := binArbitrary v k
  exact ⟨t,home (binWord xs s),ht,hr⟩

theorem ternNever (e : Bool) (m : Machine) (hm : compatible (table (.tern e)) m) : NeverHalts m := by
  apply live_of_arbitrary (table (.tern e)) _ m hm
  intro k
  obtain ⟨t,xs,s,ht,hr⟩ := tArbitrary e k
  exact ⟨t,home (tWord xs s),ht,hr⟩

namespace M2751
def table := E0RFFive.table (.bin .left)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := E0RFFive.binNever .left m hm
#print axioms never
end M2751
namespace M2765
def table := E0RFFive.table (.tern false)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := E0RFFive.ternNever false m hm
#print axioms never
end M2765
namespace M2766
def table := E0RFFive.table (.tern true)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := E0RFFive.ternNever true m hm
#print axioms never
end M2766
namespace M2767
def table := E0RFFive.table (.bin .d)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := E0RFFive.binNever .d m hm
#print axioms never
end M2767
namespace M2768
def table := E0RFFive.table (.bin .b)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := E0RFFive.binNever .b m hm
#print axioms never
end M2768
namespace M2769
def table := E0RFFive.table (.bin .right)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := E0RFFive.binNever .right m hm
#print axioms never
end M2769
end BB6.Agent19Raw40.E0RFFive
