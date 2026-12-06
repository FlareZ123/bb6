import Box33SourceBridge

namespace BB6.Agent13.Box33D18V6M17
open C9Pair
open Box33BinaryCounter (zeros rep rep_add)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def step (c : Config) : Option Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (right .B true c)
  | .B,false => some (left .C true c)
  | .B,true => some (right .E true c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .F false c)
  | .E,false => some (right .B false c)
  | .E,true => some (right .A true c)
  | .F,false => none
  | .F,true => some (left .C false c)

def run : Nat → Config → Option Config
  | 0,c => some c
  | n+1,c => (step c).bind (run n)

theorem run_add (m n : Nat) (c : Config) :
    run (m+n) c = (run m c).bind (run n) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add]; simp only [run]
    cases h : step c <;> simp [ih]

def atL (q : Q) (l r : Stream) : Config := ⟨q,pop l,l 0,r⟩
def atA (b : Bool) (l r : Stream) : Config := ⟨.A,l,b,r⟩
def pad (b a : Bool) (r : Stream) := push b (push a (push a r))
def enc : List (Bool × Bool) → Stream
  | [] => zeros
  | (b,a)::w => pad b a (enc w)

theorem enc_zeroes (k : Nat) (w : List (Bool × Bool)) :
    enc (List.replicate k (false,false) ++ w) = rep false (3*k) (enc w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,enc,ih,show 3*(k+1)=3*k+3 by omega]
    rfl

theorem enc_nil : enc [] = enc [(false,false)] := by
  simp [enc,pad,Box33BinaryCounter.zero_push]

def low (b : Bool) (w : List (Bool × Bool)) : Config :=
  atA false zeros (if b then push false (push true (push false (enc w))) else rep false 4 (enc w))
def carry (k : Nat) (b : Bool) (w : List (Bool × Bool)) : Config :=
  atA b (rep true (3*k+2) zeros) (enc w)

theorem start (b : Bool) (w : List (Bool × Bool)) :
    run (if b then 7 else 16) (low b w) = some (carry 0 false w) := by
  cases b <;> simp [run,step,low,atA,carry,rep,left,right,Box33BinaryCounter.zero_push]

theorem clearMultiple (k : Nat) (l r : Stream) :
    run (3*k) (atL .D (rep true (3*k) (push false l)) r) =
    some (⟨.D,l,false,rep false (3*k) r⟩ : Config) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [show 3*(k+1)=3*k+3 by omega,show 3*k+3=3+3*k by omega,run_add]
    have h : run 3 (atL .D (rep true (3+3*k) (push false l)) r) =
        some (atL .D (rep true (3*k) (push false l)) (rep false 3 r)) := by
      rw [show 3+3*k=3*k+3 by omega]
      rfl
    rw [h,Option.bind_some,ih,←rep_add,Nat.add_comm]

theorem clearTwo (k : Nat) (l r : Stream) :
    run (3*k+2) (atL .D (rep true (3*k+2) (push false l)) r) =
    some (⟨.C,l,false,rep false (3*k+2) r⟩ : Config) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [show 3*(k+1)+2=(3*k+2)+3 by omega,show 3*k+2+3=3+(3*k+2) by omega,run_add]
    have h : run 3 (atL .D (rep true (3+(3*k+2)) (push false l)) r) =
        some (atL .D (rep true (3*k+2) (push false l)) (rep false 3 r)) := by
      rw [show 3+(3*k+2)=3*k+2+3 by omega]
      rfl
    rw [h,Option.bind_some,ih,←rep_add]
    congr 3 <;> omega

theorem carry0 (k : Nat) (b a : Bool) (w : List (Bool × Bool)) :
    run (3+(3*k+2)+1) (carry k b ((false,a)::w)) =
    some (low false (List.replicate k (false,false) ++ (true,a)::w)) := by
  rw [run_add,run_add]
  have h : run 3 (carry k b ((false,a)::w)) =
      some (atL .D (rep true (3*k+2) (push false zeros))
        (push false (push true (push a (push a (enc w)))))) := by
    cases b <;> simp [carry,atA,atL,enc,pad,run,step,left,right,Box33BinaryCounter.zero_push]
  rw [h,Option.bind_some,clearTwo,Option.bind_some,low,enc_zeroes]
  simp [run,step,left,atA,enc,pad,rep]
  change rep false 1 (rep false (3*k+2) (rep false 1 (pad true a (enc w)))) =
    rep false 4 (rep false (3*k) (pad true a (enc w)))
  rw [←rep_add,←rep_add,←rep_add]
  rw [show 1+(3*k+2)+1=4+3*k by omega]

theorem carry11 (k : Nat) (b : Bool) (w : List (Bool × Bool)) :
    run 3 (carry k b ((true,true)::w)) = some (carry (k+1) true w) := by
  unfold carry
  rw [show 3*(k+1)+2=(3*k+2)+3 by omega]
  cases b <;> rfl

theorem carry10 (k : Nat) (b : Bool) (w : List (Bool × Bool)) :
    run (8+(3*k+3)+4) (carry k b ((true,false)::w)) =
    some (low true (List.replicate k (false,false) ++ (false,true)::w)) := by
  rw [run_add,run_add]
  have h : run 8 (carry k b ((true,false)::w)) =
      some (atL .D (rep true (3*k+3) (push false zeros))
        (push false (push true (push true (enc w))))) := by
    cases b <;> simp [carry,atA,atL,enc,pad,run,step,left,right,rep,Box33BinaryCounter.zero_push]
  rw [h,Option.bind_some,show 3*k+3=3*(k+1) by omega,clearMultiple,Option.bind_some]
  rw [show 3*(k+1)=3*k+2+1 by omega]
  simp [run,step,left,right,low,atA,enc_zeroes,enc,pad,rep,Box33BinaryCounter.zero_push]

inductive Safe : Config → Prop where
  | lo (b : Bool) (w : List (Bool × Bool)) : Safe (low b w)
  | ca (k : Nat) (b : Bool) (w : List (Bool × Bool)) : Safe (carry k b w)

theorem safeProgress (c : Config) (hc : Safe c) :
    ∃ k c', 0<k ∧ run k c=some c' ∧ Safe c' := by
  cases hc with
  | lo b w => exact ⟨_,_,by cases b <;> decide,start b w,Safe.ca ..⟩
  | ca k b w =>
    cases w with
    | nil =>
      have h : carry k b [] = carry k b [(false,false)] := by unfold carry; rw [enc_nil]
      rw [h]
      exact ⟨3+(3*k+2)+1,_,by omega,carry0 k b false [],Safe.lo ..⟩
    | cons ab w =>
      rcases ab with ⟨d,a⟩
      cases d
      · exact ⟨3+(3*k+2)+1,_,by omega,carry0 k b a w,Safe.lo ..⟩
      · cases a
        · exact ⟨8+(3*k+3)+4,_,by omega,carry10 k b w,Safe.lo ..⟩
        · exact ⟨3,_,by omega,carry11 k b w,Safe.ca ..⟩

theorem never_safe (n : Nat) (c : Config) (hc : Safe c) : run n c ≠ none := by
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    intro h
    obtain ⟨k,c',hk,hr,hc'⟩ := safeProgress c hc
    by_cases hnk : n ≤ k
    · have he : n+(k-n)=k := by omega
      rw [←he,run_add,h] at hr
      contradiction
    · have he : k+(n-k)=n := by omega
      rw [←he,run_add,hr,Option.bind_some] at h
      exact ih (n-k) (by omega) c' hc' h

def blank : Config := ⟨.A,zeros,false,zeros⟩
theorem never_blank (n : Nat) : run n blank ≠ none := by
  have h : blank = low false [] := by
    simp [blank,low,atA,enc,rep,Box33BinaryCounter.zero_push]
  rw [h]
  exact never_safe n _ (Safe.lo false [])

#print axioms never_blank

open BB6Coverage

-- Exact D18V6 residual m17.
def table : Machine := fun s => match s with
  | (0,false) => some ⟨true,true,1⟩
  | (0,true) => some ⟨true,true,1⟩
  | (1,false) => some ⟨true,false,2⟩
  | (1,true) => some ⟨true,true,4⟩
  | (2,false) => some ⟨false,false,0⟩
  | (2,true) => some ⟨false,false,3⟩
  | (3,false) => some ⟨false,true,4⟩
  | (3,true) => some ⟨false,false,5⟩
  | (4,false) => some ⟨false,true,1⟩
  | (4,true) => some ⟨true,true,0⟩
  | (5,false) => none
  | (5,true) => some ⟨false,false,2⟩
  | _ => none

def partialTable : PartialMachine := fun s => some (table s)
abbrev project := Box33Source.project false

theorem map_step (m : Machine) (z : BB6Coverage.Config) :
    (rawStep m z).map project =
      match m (readSlot z) with
      | none => none
      | some mv => some (if mv.right then C9Pair.right (Box33Source.q false mv.next) mv.write (project z)
                         else C9Pair.left (Box33Source.q false mv.next) mv.write (project z)) := by
  unfold rawStep
  cases h : m (readSlot z) with
  | none => rfl
  | some mv => simp only [Option.map_some, project, Box33Source.project_applyMove]

theorem project_step (z : BB6Coverage.Config) :
    (rawStep (table) z).map project = step (project z) := by
  rw [map_step]
  rcases z with ⟨s,h,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t h <;>
    simp only [readSlot,project,Box33Source.project,hb] <;> rfl

theorem project_run (n : Nat) (z : BB6Coverage.Config) :
    (BB6Coverage.run (table) n z).map project = run n (project z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_add n 1,← ih]
    simp only [BB6Coverage.run]
    cases h : BB6Coverage.run (table) n z with
    | none => rfl
    | some c =>
      simp only [Option.bind_some,Option.map_some]
      rw [project_step]
      simp [run]

theorem compatible_never (m : Machine) (hm : compatible (partialTable) m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  intro n
  have h := project_run n BB6Coverage.blank
  have hblank : project BB6Coverage.blank = blank := rfl
  rw [hblank] at h
  cases hr : BB6Coverage.run (table) n BB6Coverage.blank with
  | none => exact False.elim (never_blank n (by simpa [hr] using h.symm))
  | some c => rfl

#print axioms compatible_never
end BB6.Agent13.Box33D18V6M17
