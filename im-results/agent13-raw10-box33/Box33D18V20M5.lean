import Box33SourceBridge

namespace BB6.Agent13.Box33D18V20M5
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
  | .B,true => some (left .F true c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (right .A false c)
  | .E,false => some (right .E true c)
  | .E,true => some (right .A true c)
  | .F,false => some (left .C false c)
  | .F,true => some (left .F false c)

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
def atR (q : Q) (l r : Stream) : Config := ⟨q,l,r 0,pop r⟩

def lp (b : Bool) (l : Stream) := push b (push true l)
def rp (b : Bool) (r : Stream) := push b (push false r)
def encL : List Bool → Stream
  | [] => zeros
  | b::w => lp b (encL w)
def encR : List Bool → Stream
  | [] => zeros
  | b::w => rp b (encR w)

def root (l r : Stream) : Config := ⟨.A,l,false,r⟩
def base (l r : List Bool) : Config := root (encL l) (encR r)

theorem encL_ones (k : Nat) (w : List Bool) :
    encL (List.replicate k true ++ w) = rep true (2*k) (encL w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,encL,ih,show 2*(k+1)=2*k+2 by omega]
    rfl

theorem encR_zeroes (k : Nat) (w : List Bool) :
    encR (List.replicate k false ++ w) = rep false (2*k) (encR w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,encR,ih,show 2*(k+1)=2*k+2 by omega]
    rfl

theorem zero1 (l r : List Bool) :
    run 4 (base (true::l) (false::r)) = some (base (false::l) (true::r)) := by rfl

theorem zero0 (l r : List Bool) :
    run 6 (base (false::l) (false::r)) = some (base (true::false::l) r) := by
  cases r <;> rfl

theorem fsweep (n : Nat) (l r : Stream) :
    run (n+1) ⟨.F,rep true n (push false l),true,r⟩ =
      some ⟨.F,l,false,rep false (n+1) r⟩ := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [show n+1+1=1+(n+1) by omega,run_add]
    have h : run 1 ⟨.F,rep true (n+1) (push false l),true,r⟩ =
        some ⟨.F,rep true n (push false l),true,push false r⟩ := by rfl
    rw [h,Option.bind_some,ih]
    change some (⟨.F,l,false,rep false (n+1) (rep false 1 r)⟩ : Config) = _
    rw [←rep_add,Nat.add_comm (n+1) 1]

theorem esweep (n : Nat) (l r : Stream) :
    run n (atR .E l (rep false n (push true (push false r)))) =
      some ⟨.E,rep true n l,true,push false r⟩ := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [show n+1=1+n by omega,run_add]
    have h : run 1 (atR .E l (rep false (n+1) (push true (push false r)))) =
        some (atR .E (push true l) (rep false n (push true (push false r)))) := by rfl
    rw [show 1+n=n+1 by omega,h,Option.bind_some,ih]
    change some (⟨.E,rep true n (rep true 1 l),true,push false r⟩ : Config) = _
    rw [←rep_add]

theorem mid (k : Nat) (u r : Stream) :
    run (2*k+5) (root (rep true (2*k) (lp false u)) (rp true r)) =
      some (atL .D u (rep false (2*k+3) (rp true r))) := by
  rw [show 2*k+5=2+(2*k+1)+2 by omega,run_add,run_add]
  have h : run 2 (root (rep true (2*k) (lp false u)) (rp true r)) =
      some ⟨.F,rep true (2*k) (lp false u),true,rp true r⟩ := by rfl
  rw [h,Option.bind_some]
  unfold lp
  rw [fsweep,Option.bind_some]
  rfl

theorem one1 (k : Nat) (l r : List Bool) :
    run (2*k+6) (base (List.replicate k true ++ false::true::l) (true::r)) =
      some (base (false::l) (List.replicate (k+1) false ++ true::r)) := by
  unfold base
  rw [encL_ones,encR_zeroes,show 2*k+6=(2*k+5)+1 by omega,run_add]
  simp only [encL,encR]
  rw [mid,Option.bind_some]
  rw [show 2*(k+1)=2*k+2 by omega]
  rfl

theorem one0raw (k : Nat) (u r : Stream) (hu : u 0 = false) :
    run (4*k+10) (root (rep true (2*k) (lp false u)) (rp true r)) =
      some (root (rep true (2*k+4) u) r) := by
  rw [show 4*k+10=(2*k+5)+1+(2*k+3)+1 by omega,run_add,run_add,run_add,
    mid,Option.bind_some]
  have h : run 1 (atL .D u (rep false (2*k+3) (rp true r))) =
      some (atR .E u (rep false (2*k+3) (rp true r))) := by
    simp [run,step,atL,atR,hu,right]
    rw [←hu,C9Pair.push_pop]
  rw [h,Option.bind_some]
  unfold rp
  rw [esweep,Option.bind_some]
  rfl

theorem one0 (k : Nat) (l r : List Bool) :
    run (4*k+10) (base (List.replicate k true ++ false::false::l) (true::r)) =
      some (base (List.replicate (k+2) true ++ false::l) r) := by
  unfold base
  rw [encL_ones,encL_ones,show 2*(k+2)=2*k+4 by omega]
  exact one0raw k _ _ rfl

theorem oneNil (k : Nat) (r : List Bool) :
    run (4*k+10) (base (List.replicate k true ++ [false]) (true::r)) =
      some (base (List.replicate (k+2) true) r) := by
  unfold base
  rw [encL_ones,←List.append_nil (List.replicate (k+2) true),encL_ones,
    show 2*(k+2)=2*k+4 by omega]
  exact one0raw k _ _ rfl

-- Number of 01-pairs on left equals number of 10-pairs on right.
def lc : List Bool → Nat
  | [] => 0
  | b::l => (if b then 0 else 1)+lc l
def rc : List Bool → Nat
  | [] => 0
  | b::r => (if b then 1 else 0)+rc r

theorem lcRep (k : Nat) (l : List Bool) : lc (List.replicate k true ++ l) = lc l := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,lc,ih]

theorem rcRep (k : Nat) (r : List Bool) : rc (List.replicate k false ++ r) = rc r := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,rc,ih]

theorem findFalse (l : List Bool) (h : 0 < lc l) :
    ∃ k u, l = List.replicate k true ++ false::u := by
  induction l with
  | nil => simp [lc] at h
  | cons b l ih =>
    cases b
    · exact ⟨0,l,rfl⟩
    · obtain ⟨k,u,he⟩ := ih (by simpa [lc] using h)
      exact ⟨k+1,u,by simp [List.replicate_succ,he]⟩

inductive Safe : Config → Prop where
  | counter (l r : List Bool) (hl : l ≠ []) (h : lc l = rc r) : Safe (base l r)

theorem nilR (l : List Bool) : base l [] = base l [false] := by
  simp [base,encR,rp,Box33BinaryCounter.zero_push]

theorem safeZero (l r : List Bool) (hl : l ≠ []) (h : lc l = rc r) :
    ∃ k c', 0<k ∧ run k (base l (false::r))=some c' ∧ Safe c' := by
  cases l with
  | nil => contradiction
  | cons b l =>
    cases b
    · refine ⟨6,_,by omega,zero0 l r,Safe.counter _ _ (by simp) ?_⟩
      simpa [lc] using h
    · refine ⟨4,_,by omega,zero1 l r,Safe.counter _ _ (by simp) ?_⟩
      simp [lc,rc] at h ⊢
      omega

theorem safeOne (l r : List Bool) (h : lc l = rc (true::r)) :
    ∃ k c', 0<k ∧ run k (base l (true::r))=some c' ∧ Safe c' := by
  obtain ⟨k,u,he⟩ := findFalse l (by simp [rc] at h; omega)
  subst l
  rw [lcRep] at h
  cases u with
  | nil =>
    refine ⟨4*k+10,_,by omega,oneNil k r,Safe.counter _ _ ?_ ?_⟩
    · simp
    · rw [←List.append_nil (List.replicate (k+2) true),lcRep]
      simp [lc,rc] at h ⊢
      omega
  | cons b u =>
    cases b
    · refine ⟨4*k+10,_,by omega,one0 k u r,Safe.counter _ _ ?_ ?_⟩
      · simp
      · rw [lcRep]
        simp [lc,rc] at h ⊢
        omega
    · refine ⟨2*k+6,_,by omega,one1 k u r,Safe.counter _ _ (by simp) ?_⟩
      rw [rcRep]
      simpa [lc,rc] using h

theorem safeProgress (c : Config) (hc : Safe c) :
    ∃ k c', 0<k ∧ run k c=some c' ∧ Safe c' := by
  cases hc with
  | counter l r hl h =>
    cases r with
    | nil =>
      rw [nilR]
      exact safeZero l [] hl h
    | cons b r =>
      cases b
      · exact safeZero l r hl (by simpa [rc] using h)
      · exact safeOne l r h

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
theorem entry : run 6 blank = some (base [true] []) := by
  simp [run,step,blank,base,root,encL,encR,lp,rp,left,right,Box33BinaryCounter.zero_push]

theorem never_blank (n : Nat) : run n blank ≠ none := by
  intro hn
  have hr := entry
  by_cases hlt : n < 6
  · have h := run_add n (6-n) blank
    rw [show n+(6-n)=6 by omega,hr,hn] at h
    contradiction
  · have h := run_add 6 (n-6) blank
    rw [show 6+(n-6)=n by omega,hn,hr] at h
    exact never_safe (n-6) _ (Safe.counter [true] [] (by simp) rfl) h.symm

#print axioms never_blank

open BB6Coverage

-- Exact Box17 encoding: [8,0,11,23,1,13,18,2,20,4,9,21].
def table : Machine := fun s => match s with
  | (0,false) => some ⟨true,true,1⟩
  | (0,true) => none
  | (1,false) => some ⟨true,false,2⟩
  | (1,true) => some ⟨true,false,5⟩
  | (2,false) => some ⟨false,false,0⟩
  | (2,true) => some ⟨false,false,3⟩
  | (3,false) => some ⟨false,true,4⟩
  | (3,true) => some ⟨false,true,0⟩
  | (4,false) => some ⟨true,true,4⟩
  | (4,true) => some ⟨true,true,0⟩
  | (5,false) => some ⟨false,false,2⟩
  | (5,true) => some ⟨false,false,5⟩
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
end BB6.Agent13.Box33D18V20M5
