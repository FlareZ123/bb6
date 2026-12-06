import Box33SourceBridge

namespace BB6.Agent13.Box33D18V6Pair
open C9Pair
open Box33BinaryCounter (zeros rep rep_add)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def step (v : Bool) (c : Config) : Option Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (left .A false c)
  | .B,false => some (left .C true c)
  | .B,true => some (right .D true c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (right .F false c)
  | .E,false => some (right .B false c)
  | .E,true => none
  | .F,false => if v then some (left .E false c) else some (left .C true c)
  | .F,true => some (left .A true c)

def run (v : Bool) : Nat → Config → Option Config
  | 0,c => some c
  | n+1,c => (step v c).bind (run v n)

theorem run_add (v : Bool) (m n : Nat) (c : Config) :
    run v (m+n) c = (run v m c).bind (run v n) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add]; simp only [run]
    cases h : step v c <;> simp [ih]

def atL (q : Q) (l r : Stream) : Config := ⟨q,pop l,l 0,r⟩
def root (k : Nat) (r : Stream) : Config := ⟨.A,rep true k zeros,false,r⟩
def pad (a b : Bool) (r : Stream) := push a (push a (push a (push b r)))
def enc : List (Bool × Bool) → Stream
  | [] => zeros
  | (a,b)::w => pad a b (enc w)

theorem enc_zeroes (k : Nat) (w : List (Bool × Bool)) :
    enc (List.replicate k (false,false) ++ w) = rep false (4*k) (enc w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,enc,ih,show 4*(k+1)=4*k+4 by omega]
    rfl

theorem enc_nil : enc [] = enc [(false,false)] := by
  simp [enc,pad,Box33BinaryCounter.zero_push]

def low (w : List (Bool × Bool)) : Config := root 0 (push false (enc w))
def high (k : Nat) (a b : Bool) (w : List (Bool × Bool)) : Config :=
  root (4*k+1) (push a (push true (push b (enc w))))
def middle (k : Nat) (w : List (Bool × Bool)) : Config :=
  root (4*k+3) (push true (enc w))

theorem clearA (v : Bool) (k : Nat) (r : Stream) :
    run v k (atL .A (rep true k zeros) r) =
      some (root 0 (rep false k r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [show k+1=1+k by omega,run_add]
    have h : run v 1 (atL .A (rep true (k+1) zeros) r) =
        some (atL .A (rep true k zeros) (push false r)) := by rfl
    rw [show 1+k=k+1 by omega,h,Option.bind_some,ih]
    unfold root
    rw [show push false r=rep false 1 r by rfl,←rep_add]

theorem lowFirst (v a b : Bool) (w : List (Bool × Bool)) :
    run v (if a then 8 else 10) (low ((a,b)::w)) =
      some (high 0 a b w) := by
  cases v <;> cases a <;> cases b <;>
    simp [run,step,low,high,root,enc,pad,rep,left,right,Box33BinaryCounter.zero_push]

theorem zeroEntry (v : Bool) (k : Nat) (r : Stream) :
    run v (if v then 8 else 6) (root (k+1) (push false (push true r))) =
      some (atL .A (rep true k zeros) (push false (push true (push true (push true r))))) := by
  cases v <;> rfl

theorem high0 (v : Bool) (k : Nat) (b : Bool) (w : List (Bool × Bool)) :
    run v ((if v then 8 else 6)+4*k) (high k false b w) =
      some (low (List.replicate k (false,false) ++ (true,b)::w)) := by
  unfold high
  rw [run_add,zeroEntry,Option.bind_some,clearA,low,enc_zeroes]
  unfold root
  change some (⟨.A,zeros,false,rep false (4*k) (push false (pad true b (enc w)))⟩ : Config) = _
  rw [show push false (pad true b (enc w))=rep false 1 (pad true b (enc w)) by rfl,
    ←rep_add,Nat.add_comm (4*k) 1,rep_add]
  rfl

theorem oneEntry (v : Bool) (k : Nat) (r : Stream) :
    run v (if v then 10 else 8) (root (k+1) (push true (push true (push false r)))) =
      some (atL .A (rep true k zeros) (rep false 4 (push true r))) := by
  cases v <;> rfl

theorem high10 (v : Bool) (k : Nat) (w : List (Bool × Bool)) :
    run v ((if v then 10 else 8)+4*k) (high k true false w) =
      some (low (List.replicate k (false,false) ++ (false,true)::w)) := by
  unfold high
  rw [run_add,oneEntry,Option.bind_some,clearA,low,enc_zeroes]
  unfold root
  change some (⟨.A,zeros,false,rep false (4*k) (rep false 4 (push true (enc w)))⟩ : Config) = _
  rw [←rep_add,show 4*k+4=1+(4*k+3) by omega,rep_add,show 4*k+3=4*k+3 by rfl,rep_add]
  rfl

theorem high11 (v : Bool) (k : Nat) (w : List (Bool × Bool)) :
    run v 4 (high k true true w) = some (middle k w) := by
  unfold high middle root
  rw [show 4*k+3=4*k+1+2 by omega]
  cases v <;> rfl

theorem midNext (v a b : Bool) (k : Nat) (w : List (Bool × Bool)) :
    run v (if a then 4 else 6) (middle k ((a,b)::w)) =
      some (high (k+1) a b w) := by
  unfold middle high root
  rw [show 4*(k+1)+1=4*k+3+2 by omega]
  cases v <;> cases a <;> rfl

inductive Safe : Config → Prop where
  | lo (w : List (Bool × Bool)) : Safe (low w)
  | hi (k : Nat) (a b : Bool) (w : List (Bool × Bool)) : Safe (high k a b w)
  | mi (k : Nat) (w : List (Bool × Bool)) : Safe (middle k w)

theorem safeProgress (v : Bool) (c : Config) (hc : Safe c) :
    ∃ k c', 0<k ∧ run v k c=some c' ∧ Safe c' := by
  cases hc with
  | lo w =>
    cases w with
    | nil =>
      have h : low [] = low [(false,false)] := by unfold low; rw [enc_nil]
      rw [h]
      exact ⟨10,_,by omega,lowFirst v false false [],Safe.hi ..⟩
    | cons ab w =>
      rcases ab with ⟨a,b⟩
      refine ⟨(if a then 8 else 10),_,?_,lowFirst v a b w,Safe.hi ..⟩
      cases a <;> simp <;> omega
  | hi k a b w =>
    cases a
    · refine ⟨(if v then 8 else 6)+4*k,_,?_,high0 v k b w,Safe.lo ..⟩
      cases v <;> simp <;> omega
    · cases b
      · refine ⟨(if v then 10 else 8)+4*k,_,?_,high10 v k w,Safe.lo ..⟩
        cases v <;> simp <;> omega
      · exact ⟨4,_,by omega,high11 v k w,Safe.mi ..⟩
  | mi k w =>
    cases w with
    | nil =>
      have h : middle k [] = middle k [(false,false)] := by unfold middle; rw [enc_nil]
      rw [h]
      exact ⟨6,_,by omega,midNext v false false k [],Safe.hi ..⟩
    | cons ab w =>
      rcases ab with ⟨a,b⟩
      refine ⟨(if a then 4 else 6),_,?_,midNext v a b k w,Safe.hi ..⟩
      cases a <;> simp <;> omega

theorem never_safe (v : Bool) (n : Nat) (c : Config) (hc : Safe c) : run v n c ≠ none := by
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    intro h
    obtain ⟨k,c',hk,hr,hc'⟩ := safeProgress v c hc
    by_cases hnk : n ≤ k
    · have he : n+(k-n)=k := by omega
      rw [←he,run_add,h] at hr
      contradiction
    · have he : k+(n-k)=n := by omega
      rw [←he,run_add,hr,Option.bind_some] at h
      exact ih (n-k) (by omega) c' hc' h

def blank : Config := ⟨.A,zeros,false,zeros⟩
theorem never_blank (v : Bool) (n : Nat) : run v n blank ≠ none := by
  have h : blank = low [] := by
    simp [blank,low,root,enc,rep,Box33BinaryCounter.zero_push]
  rw [h]
  exact never_safe v n _ (Safe.lo [])

#print axioms never_blank

open BB6Coverage

-- v=false is m27; v=true is m26.
def table (v : Bool) : Machine := fun s => match s with
  | (0,false) => some ⟨true,true,1⟩
  | (0,true) => some ⟨false,false,0⟩
  | (1,false) => some ⟨true,false,2⟩
  | (1,true) => some ⟨true,true,3⟩
  | (2,false) => some ⟨false,false,0⟩
  | (2,true) => some ⟨false,false,3⟩
  | (3,false) => some ⟨false,true,4⟩
  | (3,true) => some ⟨false,true,5⟩
  | (4,false) => some ⟨false,true,1⟩
  | (4,true) => none
  | (5,false) => if v then some ⟨false,false,4⟩ else some ⟨true,false,2⟩
  | (5,true) => some ⟨true,false,0⟩
  | _ => none

def partialTable (v : Bool) : PartialMachine := fun s => some (table v s)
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

theorem project_step (v : Bool) (z : BB6Coverage.Config) :
    (rawStep (table v) z).map project = step v (project z) := by
  rw [map_step]
  rcases z with ⟨s,h,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t h <;> cases v <;>
    simp only [readSlot,project,Box33Source.project,hb] <;> rfl

theorem project_run (v : Bool) (n : Nat) (z : BB6Coverage.Config) :
    (BB6Coverage.run (table v) n z).map project = run v n (project z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_add v n 1,← ih]
    simp only [BB6Coverage.run]
    cases h : BB6Coverage.run (table v) n z with
    | none => rfl
    | some c =>
      simp only [Option.bind_some,Option.map_some]
      rw [project_step]
      simp [run]

theorem compatible_never (v : Bool) (m : Machine) (hm : compatible (partialTable v) m) : NeverHalts m := by
  have he : m = table v := funext fun s => hm s _ rfl
  rw [he]
  intro n
  have h := project_run v n BB6Coverage.blank
  have hblank : project BB6Coverage.blank = blank := rfl
  rw [hblank] at h
  cases hr : BB6Coverage.run (table v) n BB6Coverage.blank with
  | none => exact False.elim (never_blank v n (by simpa [hr] using h.symm))
  | some c => rfl

#print axioms compatible_never
end BB6.Agent13.Box33D18V6Pair
