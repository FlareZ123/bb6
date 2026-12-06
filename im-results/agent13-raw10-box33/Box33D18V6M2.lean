import Box33SourceBridge

namespace BB6.Agent13.Box33D18V6M2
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
  | .D,true => some (left .E true c)
  | .E,false => some (right .B false c)
  | .E,true => some (right .C true c)
  | .F,false => some (left .D true c)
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
    run (3*k) ⟨.D,rep true k zeros,true,r⟩ =
      some ⟨.D,zeros,true,rep false k r⟩ := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [show 3*(k+1)=3+3*k by omega,run_add]
    have h : run 3 ⟨.D,rep true (k+1) zeros,true,r⟩ =
        some ⟨.D,rep true k zeros,true,push false r⟩ := by rfl
    rw [h,Option.bind_some,ih]
    change some (⟨.D,zeros,true,rep false k (rep false 1 r)⟩ : Config) = _
    rw [←rep_add,Nat.add_comm k 1]

theorem reset (k : Nat) (r : Stream) :
    run (3*k+14) (root (k+2) (push false r)) =
      some (root 2 (rep false k (push true r))) := by
  rw [show 3*k+14=3+3*(k+1)+8 by omega,run_add,run_add]
  have h : run 3 (root (k+2) (push false r)) =
      some ⟨.D,rep true (k+1) zeros,true,push false (push true r)⟩ := by rfl
  rw [h,Option.bind_some,clear,Option.bind_some]
  change run 8 ⟨.D,zeros,true,rep false (k+1) (rep false 1 (push true r))⟩ = _
  rw [←rep_add,show k+1+1=2+k by omega,rep_add]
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
    run (9*n+14) (base n ((false,b)::w)) =
      some (base 0 (List.replicate n (false,false) ++ (true,b)::w)) := by
  unfold base
  rw [enc_zeroes]
  rw [show 9*n+14=3*(3*n)+14 by omega]
  exact reset (3*n) (push b (push false (enc w)))

theorem first10 (n : Nat) (w : List (Bool × Bool)) :
    run (9*n+20) (base n ((true,false)::w)) =
      some (base 0 (List.replicate n (false,false) ++ (false,true)::w)) := by
  rw [show 9*n+20=3+3*(3*n+3)+8 by omega,run_add,run_add]
  have h : run 3 (base n ((true,false)::w)) =
      some ⟨.D,rep true (3*n+3) zeros,true,push true (push false (enc w))⟩ := by
    have h' (l r : Stream) :
        run 3 ⟨.A,l,false,push true (push false (push false r))⟩ =
          some ⟨.D,push true l,true,push true (push false r)⟩ := by rfl
    unfold base root
    rw [show 3*n+3=(3*n+2)+1 by omega]
    exact h' _ _
  rw [h,Option.bind_some,clear,Option.bind_some,base,enc_zeroes,
    show 3*n+3=3+3*n by omega,rep_add]
  simp [run,step,atL,root,rep,left,right,Box33BinaryCounter.zero_push,digit,enc]
  change rep false 1 (rep false (3*n) (push true (push false (enc w)))) = _
  rw [←rep_add,Nat.add_comm 1 (3*n),rep_add]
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
      refine ⟨9*n+14,base 0 (List.replicate n (false,false) ++ [(true,false)]),by omega,?_,Safe.radix ..⟩
      have h : base n [] = base n [(false,false)] := by simp only [base,enc_nil]
      rw [h]
      exact first0 n false []
    | cons ab w =>
      rcases ab with ⟨a,b⟩
      cases a
      · exact ⟨9*n+14,_,by omega,first0 n b w,Safe.radix ..⟩
      · cases b
        · exact ⟨9*n+20,_,by omega,first10 n w,Safe.radix ..⟩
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
theorem entry : run 11 blank = some (base 0 []) := by
  simp [run,step,blank,base,root,enc,rep,left,right,Box33BinaryCounter.zero_push]

theorem never_blank (n : Nat) : run n blank ≠ none := by
  intro hn
  have hr := entry
  by_cases hlt : n < 11
  · have h := run_add n (11-n) blank
    rw [show n+(11-n)=11 by omega,hr,hn] at h
    contradiction
  · have h := run_add 11 (n-11) blank
    rw [show 11+(n-11)=n by omega,hn,hr] at h
    exact never_safe (n-11) _ (Safe.radix 0 []) h.symm

#print axioms never_blank

open BB6Coverage

-- Exact Box17 encoding: [8,0,11,24,1,13,18,19,6,12,15,4].
def table : Machine := fun s => match s with
  | (0,false) => some ⟨true,true,1⟩
  | (0,true) => none
  | (1,false) => some ⟨true,false,2⟩
  | (1,true) => some ⟨true,true,5⟩
  | (2,false) => some ⟨false,false,0⟩
  | (2,true) => some ⟨false,false,3⟩
  | (3,false) => some ⟨false,true,4⟩
  | (3,true) => some ⟨true,false,4⟩
  | (4,false) => some ⟨false,true,1⟩
  | (4,true) => some ⟨true,true,2⟩
  | (5,false) => some ⟨true,false,3⟩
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
end BB6.Agent13.Box33D18V6M2
