import Box33SourceBridge

namespace BB6.Agent13.Box33D18V23Counter
open C9Pair
open Box33BinaryCounter (zeros rep ones rep_add)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

inductive V where | m6 | m8 | m14 deriving DecidableEq, Repr

def step (v : V) (c : Config) : Option Config :=
  match v,c.q,c.a with
  | _,.A,false => some (right .B true c)
  | .m6,.A,true | .m8,.A,true => none
  | .m14,.A,true => some (right .D true c)
  | _,.B,false => some (left .C true c)
  | .m6,.B,true => some (right .F true c)
  | .m8,.B,true => some (right .E true c)
  | .m14,.B,true => none
  | _,.C,false => some (left .A false c)
  | _,.C,true => some (left .D false c)
  | _,.D,false => some (right .E false c)
  | .m6,.D,true | .m8,.D,true => some (left .D false c)
  | .m14,.D,true => some (right .E true c)
  | _,.E,false => some (left .F true c)
  | .m6,.E,true => some (right .B false c)
  | .m8,.E,true | .m14,.E,true => some (right .A true c)
  | .m6,.F,false => some (left .D true c)
  | .m6,.F,true => some (right .A true c)
  | .m8,.F,false => some (right .B false c)
  | .m8,.F,true => some (left .D false c)
  | .m14,.F,false => some (right .A false c)
  | .m14,.F,true => some (left .F false c)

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

def lo (d : Nat) : Bool := d % 2 == 1
def hi (d : Nat) : Bool := d / 2 == 1

def packet (v : V) (d : Nat) (s : Stream) : Stream :=
  if v = .m14 then pre [lo d,hi d,hi d] s else pre [false,lo d,hi d] s

def cq : V → Q | .m14 => .F | _ => .D
def pq : V → Q | .m14 => .E | _ => .A

def root (v : V) (b : Bool) (s : Stream) : Config :=
  ⟨cq v,zeros,false,pre [if v = .m14 then b else false,b] s⟩
def phase (v : V) (k : Nat) (s : Stream) : Config := ⟨pq v,ones (3*k+2),s 0,pop s⟩
def blank : Config := ⟨.A,zeros,false,zeros⟩
def toggleCost : V → Nat | .m6 => 8 | _ => 6
def enterCost : V → Nat | .m6 => 7 | .m8 => 5 | .m14 => 3

theorem toggle (v : V) (s : Stream) : run v (toggleCost v) (root v false s) = some (root v true s) := by
  cases v <;> simp [run,step,root,toggleCost,cq,pre,right,left]

theorem enter (v : V) (s : Stream) : run v (enterCost v) (root v true s) = some (phase v 0 s) := by
  cases v <;> simp [run,step,root,phase,enterCost,cq,pq,pre,right,left,ones,rep]

theorem clear (v : V) (n : Nat) (s : Stream) :
    run v (n+1) ⟨cq v,ones n,true,s⟩ = some ⟨cq v,zeros,false,rep false (n+1) s⟩ := by
  induction n generalizing s with
  | zero => cases v <;> rfl
  | succ n ih =>
    rw [show n+1+1 = (n+1)+1 by omega,run]
    have hs : step v ⟨cq v,ones (n+1),true,s⟩ = some ⟨cq v,ones n,true,push false s⟩ := by
      cases v <;> rfl
    rw [hs]
    simp only [Option.bind_some]
    rw [ih,← show rep false 1 s = push false s by rfl,← rep_add false (n+1) 1 s]

theorem carry (v : V) (k : Nat) (s : Stream) :
    run v 3 (phase v k (packet v 3 s)) = some (phase v (k+1) s) := by
  unfold phase
  rw [show 3*(k+1)+2 = 3*k+2+3 by omega]
  cases v <;> rfl

theorem enter_m6_0 (k : Nat) (s : Stream) :
    run .m6 3 (phase .m6 k (packet .m6 0 s)) =
      some ⟨cq .m6,ones (3*k+1),true,pre [false,true,false] s⟩ := by
  rfl

theorem enter_m6_1 (k : Nat) (s : Stream) :
    run .m6 3 (phase .m6 k (packet .m6 1 s)) =
      some ⟨cq .m6,ones (3*k+3),true,pre [true] s⟩ := by
  rfl

theorem enter_m6_2 (k : Nat) (s : Stream) :
    run .m6 3 (phase .m6 k (packet .m6 2 s)) =
      some ⟨cq .m6,ones (3*k+1),true,pre [false,true,true] s⟩ := by
  rfl

theorem enter_m8_0 (k : Nat) (s : Stream) :
    run .m8 3 (phase .m8 k (packet .m8 0 s)) =
      some ⟨cq .m8,ones (3*k+1),true,pre [false,true,false] s⟩ := by
  rfl

theorem enter_m8_1 (k : Nat) (s : Stream) :
    run .m8 4 (phase .m8 k (packet .m8 1 s)) =
      some ⟨cq .m8,ones (3*k+2),true,pre [false,true] s⟩ := by
  rfl

theorem enter_m8_2 (k : Nat) (s : Stream) :
    run .m8 3 (phase .m8 k (packet .m8 2 s)) =
      some ⟨cq .m8,ones (3*k+1),true,pre [false,true,true] s⟩ := by
  rfl

theorem enter_m14_0 (k : Nat) (s : Stream) :
    run .m14 1 (phase .m14 k (packet .m14 0 s)) =
      some ⟨cq .m14,ones (3*k+1),true,pre [true,false,false] s⟩ := by
  rfl

theorem enter_m14_1 (k : Nat) (s : Stream) :
    run .m14 6 (phase .m14 k (packet .m14 1 s)) =
      some ⟨cq .m14,ones (3*k+2),true,pre [true,true] s⟩ := by
  rfl

theorem enter_m14_2 (k : Nat) (s : Stream) :
    run .m14 1 (phase .m14 k (packet .m14 2 s)) =
      some ⟨cq .m14,ones (3*k+1),true,pre [true,true,true] s⟩ := by
  rfl

theorem inc (v : V) (k d : Nat) (s : Stream) (hd : d < 3) :
    ∃ n, 0 < n ∧ run v n (phase v k (packet v d s)) =
      some (root v false (rep false (3*k) (packet v (d+1) s))) := by
  have h : d=0 ∨ d=1 ∨ d=2 := by omega
  rcases h with rfl|rfl|rfl
  · cases v with
    | m6 =>
      refine ⟨3+(3*k+1+1),by omega,?_⟩
      rw [run_add,enter_m6_0]
      simp only [Option.bind_some]
      rw [clear,show 3*k+1+1 = 2+3*k+0 by omega,rep_add,rep_add]
      rfl
    | m8 =>
      refine ⟨3+(3*k+1+1),by omega,?_⟩
      rw [run_add,enter_m8_0]
      simp only [Option.bind_some]
      rw [clear,show 3*k+1+1 = 2+3*k+0 by omega,rep_add,rep_add]
      rfl
    | m14 =>
      refine ⟨1+(3*k+1+1),by omega,?_⟩
      rw [run_add,enter_m14_0]
      simp only [Option.bind_some]
      rw [clear,show 3*k+1+1 = 2+3*k+0 by omega,rep_add,rep_add]
      rfl
  · cases v with
    | m6 =>
      refine ⟨3+(3*k+3+1),by omega,?_⟩
      rw [run_add,enter_m6_1]
      simp only [Option.bind_some]
      rw [clear,show 3*k+3+1 = 2+3*k+2 by omega,rep_add,rep_add]
      rfl
    | m8 =>
      refine ⟨4+(3*k+2+1),by omega,?_⟩
      rw [run_add,enter_m8_1]
      simp only [Option.bind_some]
      rw [clear,show 3*k+2+1 = 2+3*k+1 by omega,rep_add,rep_add]
      rfl
    | m14 =>
      refine ⟨6+(3*k+2+1),by omega,?_⟩
      rw [run_add,enter_m14_1]
      simp only [Option.bind_some]
      rw [clear,show 3*k+2+1 = 2+3*k+1 by omega,rep_add,rep_add]
      rfl
  · cases v with
    | m6 =>
      refine ⟨3+(3*k+1+1),by omega,?_⟩
      rw [run_add,enter_m6_2]
      simp only [Option.bind_some]
      rw [clear,show 3*k+1+1 = 2+3*k+0 by omega,rep_add,rep_add]
      rfl
    | m8 =>
      refine ⟨3+(3*k+1+1),by omega,?_⟩
      rw [run_add,enter_m8_2]
      simp only [Option.bind_some]
      rw [clear,show 3*k+1+1 = 2+3*k+0 by omega,rep_add,rep_add]
      rfl
    | m14 =>
      refine ⟨1+(3*k+1+1),by omega,?_⟩
      rw [run_add,enter_m14_2]
      simp only [Option.bind_some]
      rw [clear,show 3*k+1+1 = 2+3*k+0 by omega,rep_add,rep_add]
      rfl

def encode (v : V) : List Nat → Stream
  | [] => zeros
  | d::ds => packet v d (encode v ds)

theorem encode_prefix (v : V) (k : Nat) (ds : List Nat) :
    encode v (List.replicate k 0 ++ ds) = rep false (3*k) (encode v ds) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,encode,ih,show 3*(k+1) = 3*k+3 by omega,Nat.add_comm (3*k),rep_add]
    cases v <;> rfl

def valid (ds : List Nat) : Prop := ∀ d ∈ ds, d < 4

theorem valid_prefix (k d : Nat) (ds : List Nat) (hd : d < 4)
    (hv : valid ds) : valid (List.replicate k 0 ++ d::ds) := by
  intro x hx
  simp only [List.mem_append,List.mem_cons] at hx
  rcases hx with hx|rfl|hx
  · have h : x=0 := List.eq_of_mem_replicate hx
    omega
  · exact hd
  · exact hv x hx

theorem phase_zero (v : V) (k : Nat) : phase v k (encode v [0]) = phase v k (encode v []) := by
  cases v <;> simp [encode,packet,lo,hi,pre,Box33BinaryCounter.zero_push]

theorem walk (v : V) (ds : List Nat) (k : Nat) (hv : valid ds) :
    ∃ n es, 0 < n ∧ valid es ∧ run v n (phase v k (encode v ds)) = some (root v false (encode v es)) := by
  induction ds generalizing k with
  | nil =>
    obtain ⟨n,hn,hr⟩ := inc v k 0 zeros (by decide)
    refine ⟨n,List.replicate k 0 ++ [1],hn,valid_prefix k 1 [] (by decide) (by simp [valid]),?_⟩
    rw [← phase_zero v k,encode_prefix]
    exact hr
  | cons d ds ih =>
    have hd : d < 4 := hv d (by simp)
    have ht : valid ds := fun x hx => hv x (by simp [hx])
    by_cases h : d < 3
    · obtain ⟨n,hn,hr⟩ := inc v k d (encode v ds) h
      exact ⟨n, List.replicate k 0 ++ (d+1)::ds,hn,valid_prefix k (d+1) ds (by omega) ht,
        by rw [encode,encode_prefix]; exact hr⟩
    · have he : d = 3 := by omega
      subst d
      obtain ⟨n,es,hn,he,hr⟩ := ih (k+1) ht
      refine ⟨3+n,es,by omega,he,?_⟩
      rw [run_add,encode,carry,Option.bind_some,hr]

theorem next (v : V) (b : Bool) (ds : List Nat) (hv : valid ds) :
    ∃ n b' es, 0 < n ∧ valid es ∧ run v n (root v b (encode v ds)) = some (root v b' (encode v es)) := by
  cases b
  · refine ⟨toggleCost v,true,ds,?_,hv,toggle v _⟩
    cases v <;> decide
  · obtain ⟨n,es,hn,he,hr⟩ := walk v ds 0 hv
    refine ⟨enterCost v+n,false,es,by omega,he,?_⟩
    rw [run_add,enter,Option.bind_some,hr]

theorem never_root (v : V) (n : Nat) (b : Bool) (ds : List Nat) (hv : valid ds) :
    run v n (root v b (encode v ds)) ≠ none := by
  induction n using Nat.strongRecOn generalizing b ds with
  | ind n ih =>
    obtain ⟨k,b',es,hk,he,hr⟩ := next v b ds hv
    intro hn
    by_cases hlt : n < k
    · have h := run_add v n (k-n) (root v b (encode v ds))
      rw [show n+(k-n)=k by omega,hr,hn] at h
      contradiction
    · have h := run_add v k (n-k) (root v b (encode v ds))
      rw [show k+(n-k)=n by omega,hn,hr] at h
      exact ih (n-k) (by omega) b' es he h.symm

def entryCost : V → Nat | .m14 => 5 | _ => 3

theorem entry (v : V) : run v (entryCost v) blank = some (root v true (encode v [])) := by
  cases v <;> simp [run,step,blank,entryCost,root,cq,encode,pre,right,left]

theorem never_blank (v : V) (n : Nat) : run v n blank ≠ none := by
  let t := entryCost v
  have hr : run v t blank = some (root v true (encode v [])) := entry v
  intro hn
  by_cases hlt : n < t
  · have h := run_add v n (t-n) blank
    rw [show n+(t-n)=t by omega,hr,hn] at h
    contradiction
  · have h := run_add v t (n-t) blank
    rw [show t+(n-t)=n by omega,hr,hn] at h
    exact never_root v _ true [] (by simp [valid]) h.symm

open BB6Coverage

def table (v : V) : Machine := fun s => match v,s with
  | .m6,(0,false) | .m8,(0,false) | .m14,(0,false) => some ⟨true,true,1⟩
  | .m6,(0,true) | .m8,(0,true) => none
  | .m14,(0,true) => some ⟨true,true,3⟩
  | .m6,(1,false) | .m8,(1,false) | .m14,(1,false) => some ⟨true,false,2⟩
  | .m14,(1,true) => none
  | .m8,(1,true) => some ⟨true,true,4⟩
  | .m6,(1,true) => some ⟨true,true,5⟩
  | .m6,(2,false) | .m8,(2,false) | .m14,(2,false) => some ⟨false,false,0⟩
  | .m6,(2,true) | .m8,(2,true) | .m14,(2,true) => some ⟨false,false,3⟩
  | .m6,(3,false) | .m8,(3,false) | .m14,(3,false) => some ⟨false,true,4⟩
  | .m6,(3,true) | .m8,(3,true) => some ⟨false,false,3⟩
  | .m14,(3,true) => some ⟨true,true,4⟩
  | .m6,(4,false) | .m8,(4,false) | .m14,(4,false) => some ⟨true,false,5⟩
  | .m8,(4,true) | .m14,(4,true) => some ⟨true,true,0⟩
  | .m6,(4,true) => some ⟨false,true,1⟩
  | .m14,(5,false) => some ⟨false,true,0⟩
  | .m8,(5,false) => some ⟨false,true,1⟩
  | .m6,(5,false) => some ⟨true,false,3⟩
  | .m6,(5,true) => some ⟨true,true,0⟩
  | .m8,(5,true) => some ⟨false,false,3⟩
  | .m14,(5,true) => some ⟨false,false,5⟩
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
end BB6.Agent13.Box33D18V23Counter
