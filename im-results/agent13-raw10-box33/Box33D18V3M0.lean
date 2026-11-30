import Box33SourceBridge

namespace BB6.Agent13.Box33D18V3M0
open C9Pair
open Box33BinaryCounter (zeros rep ones rep_add)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

inductive V where | m deriving DecidableEq, Repr

def step (v : V) (c : Config) : Option Config :=
  match v,c.q,c.a with
  | .m,.A,false => some (right .B true c)
  | .m,.A,true => some (left .A false c)
  | .m,.B,false => some (left .C true c)
  | .m,.B,true => some (right .F true c)
  | .m,.C,false => some (left .A false c)
  | .m,.C,true => some (left .D false c)
  | .m,.D,false => some (right .E false c)
  | .m,.D,true => none
  | .m,.E,false => some (left .A true c)
  | .m,.E,true => some (right .E false c)
  | .m,.F,false => some (right .E true c)
  | .m,.F,true => some (left .F true c)

def run (v : V) : Nat → Config → Option Config
  | 0,c => some c
  | n+1,c => (step v c).bind (run v n)

theorem run_add (v : V) (m n : Nat) (c : Config) :
    run v (m+n) c = (run v m c).bind (run v n) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add]; simp only [run]
    cases h : step v c <;> simp [ih]

def pre : List Bool → Stream → Stream
  | [],s => s
  | b::w,s => push b (pre w s)

def bits : List Bool → Stream
  | [] => zeros
  | b::bs => push b (bits bs)

def enc : List Bool → Stream
  | [] => zeros
  | b::bs => pre [false,false,b] (enc bs)

def inc : List Bool → List Bool
  | [] => [true]
  | false::bs => true::bs
  | true::bs => false::inc bs

def root (b : Bool) (l r : List Bool) : Config :=
  ⟨.E,push false (bits l),b,push true (enc r)⟩

def LP (k : Nat) (s r : Stream) : Config :=
  ⟨.F,pop s,s 0,rep true (k+3) r⟩

theorem clearE (v : V) (n : Nat) (l r : Stream) :
    run v n ⟨.E,l,true,rep true n r⟩ = some ⟨.E,rep false n l,true,r⟩ := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [show n+1=1+n by omega,run_add]
    have hs : run v 1 ⟨.E,l,true,rep true (n+1) r⟩ =
        some ⟨.E,push false l,true,rep true n r⟩ := by
      cases v <;> rfl
    rw [hs,Option.bind_some,ih,← rep_add]
    rfl

theorem leftCarry (v : V) (k : Nat) (s r : Stream) :
    run v 1 (LP k (push true s) r) = some (LP (k+1) s r) := by
  unfold LP
  rw [show k+1+3=(k+3)+1 by omega, Nat.add_comm (k+3) 1,rep_add]
  cases v <;> rfl

theorem leftStop (v : V) (k : Nat) (s r : Stream) :
    run v (1+(k+1)) (LP k (push false s) r) =
      some ⟨.E,rep false (k+1) (push true s),true,push true r⟩ := by
  rw [run_add]
  have hs : run v 1 (LP k (push false s) r) =
      some ⟨.E,push true s,true,rep true (k+1) (push true r)⟩ := by
    unfold LP
    rw [show k+3=1+((k+1)+1) by omega,rep_add,rep_add]
    cases v <;> rfl
  rw [hs,Option.bind_some,clearE]

theorem leftWalk (v : V) (k : Nat) (l : List Bool) (r : Stream) :
    ∃ n, 0<n ∧ run v n (LP k (bits l) r) =
      some ⟨.E,rep false (k+1) (bits (inc l)),true,push true r⟩ := by
  induction l generalizing k with
  | nil =>
    refine ⟨1+(k+1),by omega,?_⟩
    have h := leftStop v k zeros r
    simpa [bits,inc,Box33BinaryCounter.zero_push] using h
  | cons b l ih =>
    cases b
    · exact ⟨1+(k+1),by omega,leftStop v k (bits l) r⟩
    · obtain ⟨n,hn,h⟩ := ih (k+1)
      refine ⟨1+n,by omega,?_⟩
      rw [run_add]
      change (run v 1 (LP k (push true (bits l)) r)).bind (run v n) = _
      rw [leftCarry,Option.bind_some,h]
      congr 1
      change rep false (k+1+1) (bits (inc l)) = rep false (k+1) (push false (bits (inc l)))
      rw [rep_add]
      rfl

theorem leftEnter (v : V) (l r : List Bool) :
    run v 6 (root false l r) = some (LP 0 (bits l) (enc r)) := by
  cases v <;> rfl

theorem leftNext (v : V) (l r : List Bool) :
    ∃ n, 0<n ∧ run v n (root false l r) = some (root true (inc l) r) := by
  obtain ⟨n,hn,h⟩ := leftWalk v 0 l (enc r)
  refine ⟨6+n,by omega,?_⟩
  rw [run_add,leftEnter,Option.bind_some,h]
  rfl

def RP (k : Nat) (l : Stream) (b : Bool) (r : Stream) : Config :=
  ⟨.E,rep true (3*k+3) (push false (push false l)),b,r⟩

theorem rightCarry (v : V) (k : Nat) (l r : Stream) (b : Bool) :
    run v 5 (RP k l true (pre [false,false,b] r)) = some (RP (k+1) l b r) := by
  unfold RP
  rw [show 3*(k+1)+3=3+(3*k+3) by omega,rep_add]
  cases v <;> rfl

theorem clearA (v : V) (n : Nat) (l r : Stream) :
    run v (n+1) ⟨.A,rep true n (push false l),true,r⟩ =
      some ⟨.A,l,false,rep false (n+1) r⟩ := by
  induction n generalizing r with
  | zero => cases v <;> rfl
  | succ n ih =>
    rw [show n+1+1=1+(n+1) by omega,run_add]
    have hs : run v 1 ⟨.A,rep true (n+1) (push false l),true,r⟩ =
        some ⟨.A,rep true n (push false l),true,push false r⟩ := by cases v <;> rfl
    rw [hs,Option.bind_some,ih,rep_add]
    rfl

theorem rightStop (v : V) (k : Nat) (l r : Stream) :
    run v (1+((3*k+3)+4)) (RP k l false r) =
      some ⟨.E,push false l,false,push true (rep false (3*k+2) (push true r))⟩ := by
  rw [run_add]
  have hs : run v 1 (RP k l false r) =
      some ⟨.A,rep true (3*k+2) (push false (push false l)),true,push true r⟩ := by
    unfold RP
    rw [show 3*k+3=3*k+2+1 by omega]
    cases v <;> rfl
  rw [hs,Option.bind_some,run_add,show 3*k+3=3*k+2+1 by omega,clearA,Option.bind_some]
  rw [show 3*k+2+1=1+(3*k+2) by omega,rep_add]
  cases v <;> rfl

theorem rightWalk (v : V) (k : Nat) (l : Stream) (d : List Bool) :
    ∃ n, 0<n ∧ run v n (RP k l ((bits d) 0) (enc d.tail)) =
      some ⟨.E,push false l,false,push true (rep false (3*k) (enc (inc d)))⟩ := by
  induction d generalizing k with
  | nil =>
    refine ⟨1+((3*k+3)+4),by omega,?_⟩
    have h := rightStop v k l zeros
    rw [show 3*k+2=3*k+2 by rfl,rep_add] at h
    simpa [bits,inc,enc,pre] using h
  | cons b ds ih =>
    cases b
    · refine ⟨1+((3*k+3)+4),by omega,?_⟩
      have h := rightStop v k l (enc ds)
      rw [rep_add] at h
      exact h
    · cases ds with
      | nil =>
        obtain ⟨n,hn,h⟩ := ih (k+1)
        refine ⟨5+n,by omega,?_⟩
        rw [run_add]
        have hc := rightCarry v k l zeros false
        simp only [pre,Box33BinaryCounter.zero_push] at hc
        rw [show RP k l ((bits [true]) 0) (enc [true].tail) = RP k l true zeros by rfl,hc,Option.bind_some]
        change run v n (RP (k+1) l ((bits []) 0) (enc [].tail)) = _
        rw [h,show 3*(k+1)=3*k+3 by omega,rep_add]
        rfl
      | cons b bs =>
        obtain ⟨n,hn,h⟩ := ih (k+1)
        refine ⟨5+n,by omega,?_⟩
        rw [run_add]
        change (run v 5 (RP k l true (pre [false,false,b] (enc bs)))).bind (run v n) = _
        rw [rightCarry,Option.bind_some]
        change run v n (RP (k+1) l ((bits (b::bs)) 0) (enc (b::bs).tail)) = _
        rw [h,show 3*(k+1)=3*k+3 by omega,rep_add]
        rfl

theorem rightEnter (v : V) (l r : List Bool) :
    run v 6 (root true l r) = some (RP 0 (bits l) ((bits r) 0) (enc r.tail)) := by
  cases r with
  | nil => cases v <;> simp [run,step,root,RP,bits,enc,pre,right,left,rep,Box33BinaryCounter.zero_push]
  | cons b bs => cases v <;> rfl

theorem rightNext (v : V) (l r : List Bool) :
    ∃ n, 0<n ∧ run v n (root true l r) = some (root false l (inc r)) := by
  obtain ⟨n,hn,h⟩ := rightWalk v 0 (bits l) r
  refine ⟨6+n,by omega,?_⟩
  rw [run_add,rightEnter,Option.bind_some,h]
  rfl

theorem progress (v : V) (b : Bool) (l r : List Bool) :
    ∃ n b' l' r', 0<n ∧ run v n (root b l r) = some (root b' l' r') := by
  cases b
  · obtain ⟨n,hn,h⟩ := leftNext v l r
    exact ⟨n,true,inc l,r,hn,h⟩
  · obtain ⟨n,hn,h⟩ := rightNext v l r
    exact ⟨n,false,l,inc r,hn,h⟩

theorem never_root (v : V) (n : Nat) (b : Bool) (l r : List Bool) :
    run v n (root b l r) ≠ none := by
  induction n using Nat.strongRecOn generalizing b l r with
  | ind n ih =>
    obtain ⟨k,b',l',r',hk,hr⟩ := progress v b l r
    intro hn
    by_cases hlt : n < k
    · have h := run_add v n (k-n) (root b l r)
      rw [show n+(k-n)=k by omega,hr,hn] at h
      contradiction
    · have h := run_add v k (n-k) (root b l r)
      rw [show k+(n-k)=n by omega,hn,hr] at h
      exact ih (n-k) (by omega) b' l' r' h.symm

def blank : Config := ⟨.A,zeros,false,zeros⟩
theorem entry (v : V) : run v 4 blank = some (root false [] []) := by
  cases v <;> simp [run,step,blank,root,bits,enc,left,right,Box33BinaryCounter.zero_push]

theorem never_blank (v : V) (n : Nat) : run v n blank ≠ none := by
  intro hn
  have hr := entry v
  by_cases hlt : n < 4
  · have h := run_add v n (4-n) blank
    rw [show n+(4-n)=4 by omega,hr,hn] at h
    contradiction
  · have h := run_add v 4 (n-4) blank
    rw [show 4+(n-4)=n by omega,hn,hr] at h
    exact never_root v (n-4) false [] [] h.symm

open BB6Coverage

def table (v : V) : Machine := fun s => match v,s with
  | .m,(0,false) => some ⟨true,true,1⟩
  | .m,(0,true) => some ⟨false,false,0⟩
  | .m,(1,false) => some ⟨true,false,2⟩
  | .m,(1,true) => some ⟨true,true,5⟩
  | .m,(2,false) => some ⟨false,false,0⟩
  | .m,(2,true) => some ⟨false,false,3⟩
  | .m,(3,false) => some ⟨false,true,4⟩
  | .m,(3,true) => none
  | .m,(4,false) => some ⟨true,false,0⟩
  | .m,(4,true) => some ⟨false,true,4⟩
  | .m,(5,false) => some ⟨true,true,4⟩
  | .m,(5,true) => some ⟨true,false,5⟩
  | _,_ => none
def partialTable (v : V) : PartialMachine := fun s => some (table v s)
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

theorem project_step (v : V) (z : BB6Coverage.Config) :
    (rawStep (table v) z).map project = step v (project z) := by
  rw [map_step]
  rcases z with ⟨s,h,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t h <;> cases v <;>
    simp only [readSlot,project,Box33Source.project,hb] <;> rfl

theorem project_run (v : V) (n : Nat) (z : BB6Coverage.Config) :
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

theorem compatible_never (v : V) (m : Machine) (hm : compatible (partialTable v) m) : NeverHalts m := by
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
end BB6.Agent13.Box33D18V3M0
