import Box33SourceBridge

namespace BB6.Agent13.Box33D18V6M0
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
  | .B,true => some (right .F true c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .D false c)
  | .E,false => some (right .B false c)
  | .E,true => some (left .F false c)
  | .F,false => some (left .E false c)
  | .F,true => some (right .A true c)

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
def root (k : Nat) (r : Stream) : Config :=
  ⟨.A, rep true k zeros, false, r⟩

theorem clear (k : Nat) (r : Stream) :
    run k (atL .D (rep true k zeros) r) =
      some (atL .D zeros (rep false k r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [show k+1=1+k by omega,run_add]
    have h : run 1 (atL .D (rep true (1+k) zeros) r) =
        some (atL .D (rep true k zeros) (push false r)) := by
      rw [show 1+k=k+1 by omega]
      rfl
    rw [h,Option.bind_some,ih]
    change some (atL .D zeros (rep false k (rep false 1 r))) = _
    rw [←rep_add,Nat.add_comm k 1]

theorem reset (k : Nat) (r : Stream) :
    run (k+16) (root (k+2) (push false r)) =
      some (root 2 (rep false k (push true r))) := by
  rw [show k+16=3+(k+2)+11 by omega,run_add,run_add]
  have h : run 3 (root (k+2) (push false r)) =
      some (atL .D (rep true (k+2) zeros) (push false (push true r))) := by rfl
  rw [h,Option.bind_some,clear,Option.bind_some]
  change run 11 (atL .D zeros (rep false (k+2) (rep false 1 (push true r)))) = _
  rw [←rep_add,show k+2+1=3+k by omega,rep_add]
  simp [run,step,atL,root,rep,left,right,Box33BinaryCounter.zero_push]

def digit (a b : Bool) (r : Stream) := push a (push b (push false r))
def enc : List (Bool × Bool) → Stream
  | [] => zeros
  | (a,b)::w => digit a b (enc w)

theorem enc_zeroes (n : Nat) (w : List (Bool × Bool)) :
    enc (List.replicate n (false,false) ++ w) = rep false (3*n) (enc w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,enc,ih,show 3*(n+1)=3*n+3 by omega]
    rfl

def base (n : Nat) (w : List (Bool × Bool)) : Config := root (3*n+2) (enc w)

theorem first0 (n : Nat) (b : Bool) (w : List (Bool × Bool)) :
    run (3*n+16) (base n ((false,b)::w)) =
      some (base 0 (List.replicate n (false,false) ++ (true,b)::w)) := by
  unfold base
  rw [enc_zeroes]
  exact reset (3*n) (push b (push false (enc w)))

theorem first10 (n : Nat) (w : List (Bool × Bool)) :
    run (3*n+22) (base n ((true,false)::w)) =
      some (base 0 (List.replicate n (false,false) ++ (false,true)::w)) := by
  rw [show 3*n+22=5+(3*n+1+16) by omega,run_add]
  have h : run 5 (base n ((true,false)::w)) =
      some (root (3*n+1+2) (push false (push false (enc w)))) := by rfl
  rw [h,Option.bind_some,reset,base,enc_zeroes,rep_add]
  rfl

theorem carry (n : Nat) (w : List (Bool × Bool)) :
    run 3 (base n ((true,true)::w)) = some (base (n+1) w) := by
  unfold base
  rw [show 3*(n+1)+2=3*n+2+3 by omega]
  rfl

theorem enc_nil : enc [] = enc [(false,false)] := by
  simp [enc,digit,Box33BinaryCounter.zero_push]

inductive Safe : Config → Prop where
  | radix (n : Nat) (w : List (Bool × Bool)) : Safe (base n w)

theorem safeProgress (c : Config) (hc : Safe c) :
    ∃ k c', 0<k ∧ run k c=some c' ∧ Safe c' := by
  cases hc with
  | radix n w =>
    cases w with
    | nil =>
      refine ⟨3*n+16,base 0 (List.replicate n (false,false) ++ [(true,false)]),by omega,?_,Safe.radix ..⟩
      have h : base n [] = base n [(false,false)] := by simp only [base,enc_nil]
      rw [h]
      exact first0 n false []
    | cons ab w =>
      rcases ab with ⟨a,b⟩
      cases a
      · exact ⟨3*n+16,_,by omega,first0 n b w,Safe.radix ..⟩
      · cases b
        · exact ⟨3*n+22,_,by omega,first10 n w,Safe.radix ..⟩
        · exact ⟨3,_,by omega,carry n w,Safe.radix ..⟩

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
theorem entry : run 19 blank = some (base 0 []) := by
  simp [run,step,blank,base,root,enc,rep,left,right,Box33BinaryCounter.zero_push]

theorem never_blank (n : Nat) : run n blank ≠ none := by
  intro hn
  have hr := entry
  by_cases hlt : n < 19
  · have h := run_add n (19-n) blank
    rw [show n+(19-n)=19 by omega,hr,hn] at h
    contradiction
  · have h := run_add 19 (n-19) blank
    rw [show 19+(n-19)=n by omega,hn,hr] at h
    exact never_safe (n-19) _ (Safe.radix 0 []) h.symm

#print axioms never_blank

open BB6Coverage

-- Exact Box17 encoding: [8,0,11,24,1,13,18,13,6,21,17,4].
def table : Machine := fun s => match s with
  | (0,false) => some ⟨true,true,1⟩
  | (0,true) => none
  | (1,false) => some ⟨true,false,2⟩
  | (1,true) => some ⟨true,true,5⟩
  | (2,false) => some ⟨false,false,0⟩
  | (2,true) => some ⟨false,false,3⟩
  | (3,false) => some ⟨false,true,4⟩
  | (3,true) => some ⟨false,false,3⟩
  | (4,false) => some ⟨false,true,1⟩
  | (4,true) => some ⟨false,false,5⟩
  | (5,false) => some ⟨false,false,4⟩
  | (5,true) => some ⟨true,true,0⟩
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
    (rawStep table z).map project = step (project z) := by
  rw [map_step]
  rcases z with ⟨s,h,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t h <;>
    simp only [readSlot,project,Box33Source.project,hb] <;> rfl

theorem project_run (n : Nat) (z : BB6Coverage.Config) :
    (BB6Coverage.run table n z).map project = run n (project z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_add n 1,← ih]
    simp only [BB6Coverage.run]
    cases h : BB6Coverage.run table n z with
    | none => rfl
    | some c =>
      simp only [Option.bind_some,Option.map_some]
      rw [project_step]
      simp [run]

theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  intro n
  have h := project_run n BB6Coverage.blank
  have hblank : project BB6Coverage.blank = blank := rfl
  rw [hblank] at h
  cases hr : BB6Coverage.run table n BB6Coverage.blank with
  | none => exact False.elim (never_blank n (by simpa [hr] using h.symm))
  | some c => rfl

#print axioms compatible_never
end BB6.Agent13.Box33D18V6M0
