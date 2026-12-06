import Box33SourceBridge

namespace BB6.Agent13.Box33D18V6M30
open C9Pair
open Box33BinaryCounter (zeros rep rep_add)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def step (c : Config) : Option Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => none
  | .B,false => some (left .C true c)
  | .B,true => some (right .D false c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (right .F true c)
  | .E,false => some (right .B false c)
  | .E,true => some (left .E false c)
  | .F,false => some (left .E true c)
  | .F,true => some (right .D true c)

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
def root (r : Stream) : Config := ⟨.A,zeros,false,r⟩
def pad (b a : Bool) (r : Stream) := push b (push a (push a (push a r)))
def enc : List (Bool × Bool) → Stream
  | [] => zeros
  | (b,a)::w => pad b a (enc w)

theorem enc_zeroes (k : Nat) (w : List (Bool × Bool)) :
    enc (List.replicate k (false,false) ++ w) = rep false (4*k) (enc w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,enc,ih,show 4*(k+1)=4*k+4 by omega]
    rfl

theorem enc_nil : enc [] = enc [(false,false)] := by
  simp [enc,pad,Box33BinaryCounter.zero_push]


def low (w : List (Bool × Bool)) : Config := root (push false (push true (enc w)))
def carry (k : Nat) (a : Bool) (w : List (Bool × Bool)) : Config :=
  ⟨.D,rep true (4*k+2) zeros,a,push a (push a (enc w))⟩

theorem low0 (a : Bool) (w : List (Bool × Bool)) :
    run 12 (low ((false,a)::w)) = some (low ((true,a)::w)) := by
  simp [run,step,low,root,enc,pad,left,right,Box33BinaryCounter.zero_push]

theorem low1 (a : Bool) (w : List (Bool × Bool)) :
    run 8 (low ((true,a)::w)) = some (carry 0 a w) := by
  simp [run,step,low,root,enc,pad,carry,rep,left,right,Box33BinaryCounter.zero_push]

theorem clearE (k : Nat) (r : Stream) :
    run k (atL .E (rep true k zeros) r) =
    some (⟨.E,zeros,false,rep false k r⟩ : Config) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [show k+1=1+k by omega,run_add]
    have h : run 1 (atL .E (rep true (k+1) zeros) r) =
        some (atL .E (rep true k zeros) (push false r)) := by rfl
    rw [show 1+k=k+1 by omega,h,Option.bind_some,ih]
    rw [show push false r=rep false 1 r by rfl,←rep_add]

theorem finishE (n : Nat) (r : Stream) :
    run (n+1+3) (atL .E (rep true (n+1) zeros) r) =
      some (root (push false (push true (rep false n r)))) := by
  rw [run_add,clearE,Option.bind_some]
  simp [run,step,rep,root,right,left,Box33BinaryCounter.zero_push]

theorem carry0 (k : Nat) (w : List (Bool × Bool)) :
    run (9+(4*k+2+3)) (carry k false w) =
    some (low (List.replicate k (false,false) ++ (false,true)::w)) := by
  rw [run_add]
  have h : run 9 (carry k false w) =
      some (atL .E (rep true (4*k+2) zeros)
        (push true (push true (push true (enc w))))) := by rfl
  rw [h,Option.bind_some,show 4*k+2=4*k+1+1 by omega,finishE,low,enc_zeroes]
  rw [rep_add]
  rfl

theorem carry11 (k : Nat) (a : Bool) (w : List (Bool × Bool)) :
    run 4 (carry k true ((true,a)::w)) = some (carry (k+1) a w) := by
  unfold carry
  rw [show 4*(k+1)+2=(4*k+2)+4 by omega]
  rfl

theorem carry10 (k : Nat) (a : Bool) (w : List (Bool × Bool)) :
    run (4+(4*k+5+3)) (carry k true ((false,a)::w)) =
    some (low (List.replicate (k+1) (false,false) ++ (true,a)::w)) := by
  rw [run_add]
  have h : run 4 (carry k true ((false,a)::w)) =
      some (atL .E (rep true (4*k+5) zeros) (pad true a (enc w))) := by
    unfold carry
    rw [show 4*k+5=(4*k+2)+3 by omega]
    rfl
  rw [h,Option.bind_some,show 4*k+5=4*(k+1)+1 by omega,finishE,low,enc_zeroes]
  rfl

inductive Safe : Config → Prop where
  | lo (w : List (Bool × Bool)) : Safe (low w)
  | ca (k : Nat) (a : Bool) (w : List (Bool × Bool)) : Safe (carry k a w)

theorem safeProgress (c : Config) (hc : Safe c) :
    ∃ k c', 0<k ∧ run k c=some c' ∧ Safe c' := by
  cases hc with
  | lo w =>
    cases w with
    | nil =>
      have h : low [] = low [(false,false)] := by unfold low; rw [enc_nil]
      rw [h]
      exact ⟨12,_,by omega,low0 false [],Safe.lo ..⟩
    | cons ab w =>
      rcases ab with ⟨b,a⟩
      cases b
      · exact ⟨12,_,by omega,low0 a w,Safe.lo ..⟩
      · exact ⟨8,_,by omega,low1 a w,Safe.ca ..⟩
  | ca k a w =>
    cases a
    · exact ⟨9+(4*k+2+3),_,by omega,carry0 k w,Safe.lo ..⟩
    · cases w with
      | nil =>
        have h : carry k true [] = carry k true [(false,false)] := by
          unfold carry; rw [enc_nil]
        rw [h]
        exact ⟨4+(4*k+5+3),_,by omega,carry10 k false [],Safe.lo ..⟩
      | cons ab w =>
        rcases ab with ⟨b,a⟩
        cases b
        · exact ⟨4+(4*k+5+3),_,by omega,carry10 k a w,Safe.lo ..⟩
        · exact ⟨4,_,by omega,carry11 k a w,Safe.ca ..⟩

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
theorem blank_entry : run 10 blank = some (low []) := by
  simp [blank,low,root,enc,run,step,left,right,Box33BinaryCounter.zero_push]

theorem never_blank (n : Nat) : run n blank ≠ none := by
  intro h
  by_cases hn : n ≤ 10
  · have he : n+(10-n)=10 := by omega
    have hr := blank_entry
    rw [←he,run_add,h] at hr
    contradiction
  · have he : 10+(n-10)=n := by omega
    rw [←he,run_add,blank_entry,Option.bind_some] at h
    exact never_safe (n-10) _ (Safe.lo []) h

#print axioms never_blank

open BB6Coverage

-- Exact D18V6 residual m30.
def table : Machine := fun s => match s with
  | (0,false) => some ⟨true,true,1⟩
  | (0,true) => none
  | (1,false) => some ⟨true,false,2⟩
  | (1,true) => some ⟨false,true,3⟩
  | (2,false) => some ⟨false,false,0⟩
  | (2,true) => some ⟨false,false,3⟩
  | (3,false) => some ⟨false,true,4⟩
  | (3,true) => some ⟨true,true,5⟩
  | (4,false) => some ⟨false,true,1⟩
  | (4,true) => some ⟨false,false,4⟩
  | (5,false) => some ⟨true,false,4⟩
  | (5,true) => some ⟨true,true,3⟩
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
end BB6.Agent13.Box33D18V6M30
