import Box33SourceBridge

namespace BB6.Agent13.Box33D18V22LeftRadix
open C9Pair
open Box33BinaryCounter (zeros rep ones rep_add)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

inductive V where | m5 | m6 deriving DecidableEq, Repr

def step (v : V) (c : Config) : Option Config :=
  match v,c.q,c.a with
  | .m5,.A,false => some (right .B true c)
  | .m5,.A,true => none
  | .m5,.B,false => some (left .C true c)
  | .m5,.B,true => some (right .E true c)
  | .m5,.C,false => some (left .A false c)
  | .m5,.C,true => some (left .D false c)
  | .m5,.D,false => some (right .E false c)
  | .m5,.D,true => some (left .D false c)
  | .m5,.E,false => some (right .F false c)
  | .m5,.E,true => some (right .A true c)
  | .m5,.F,false => some (left .B false c)
  | .m5,.F,true => some (right .E false c)
  | .m6,.A,false => some (right .B true c)
  | .m6,.A,true => none
  | .m6,.B,false => some (left .C true c)
  | .m6,.B,true => some (right .E true c)
  | .m6,.C,false => some (left .A false c)
  | .m6,.C,true => some (left .D false c)
  | .m6,.D,false => some (right .E false c)
  | .m6,.D,true => some (left .C false c)
  | .m6,.E,false => some (right .F false c)
  | .m6,.E,true => some (right .A true c)
  | .m6,.F,false => some (left .B false c)
  | .m6,.F,true => some (right .E false c)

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

def packet (d : Nat) (s : Stream) : Stream := pre [false,lo d,hi d] s

def root (b : Bool) (s : Stream) : Config := ⟨.A,zeros,false,pre [false,b] s⟩
def phase (k : Nat) (s : Stream) : Config := ⟨.A,ones (3*k+1),s 0,pop s⟩
def blank : Config := ⟨.A,zeros,false,zeros⟩

theorem enter (v : V) (s : Stream) : run v 7 (root true s) = some (phase 0 s) := by
  cases v <;> simp [run,step,root,phase,right,left,ones,rep,pre,Box33BinaryCounter.zero_push]

theorem toggle (v : V) (s : Stream) : run v 10 (root false (push false s)) = some (root true (push false s)) := by
  cases v <;> simp [run,step,root,right,left,pre,Box33BinaryCounter.zero_push]

theorem carry (v : V) (k : Nat) (s : Stream) :
    run v 3 (phase k (packet 3 s)) = some (phase (k+1) s) := by
  unfold phase
  rw [show 3*(k+1)+1 = 3*k+1+3 by omega]
  cases v <;> rfl

def eraseState (v : V) (b : Bool) : Q := if v = .m5 || b then .D else .C

theorem clear (v : V) (n : Nat) (b : Bool) (s : Stream) :
    ∃ t b', 0 < t ∧ run v t ⟨eraseState v b,ones n,true,push false s⟩ =
      some (root b' (rep false n (push false s))) := by
  induction n generalizing b s with
  | zero =>
    cases v <;> cases b
    · exact ⟨6,true,by decide,by simp [run,step,eraseState,root,right,left,pre,ones,rep,Box33BinaryCounter.zero_push]⟩
    · exact ⟨6,true,by decide,by simp [run,step,eraseState,root,right,left,pre,ones,rep,Box33BinaryCounter.zero_push]⟩
    · exact ⟨6,true,by decide,by simp [run,step,eraseState,root,right,left,pre,ones,rep,Box33BinaryCounter.zero_push]⟩
    · exact ⟨2,false,by decide,by simp [run,step,eraseState,root,right,left,pre,ones,rep,Box33BinaryCounter.zero_push]⟩
  | succ n ih =>
    obtain ⟨t,b',ht,hr⟩ := ih (!b) (push false s)
    refine ⟨1+t,b',by omega,?_⟩
    rw [run_add]
    have hs : run v 1 ⟨eraseState v b,ones (n+1),true,push false s⟩ =
        some ⟨eraseState v (!b),ones n,true,push false (push false s)⟩ := by
      cases v <;> cases b <;> rfl
    rw [hs,Option.bind_some,hr,rep_add]
    rfl

theorem pre0 (v : V) (k : Nat) (s : Stream) :
    run v 3 (phase k (packet 0 s)) =
      some ⟨.D,ones (3*k),true,pre [false,true,false] s⟩ := by cases v <;> rfl

theorem pre2 (v : V) (k : Nat) (s : Stream) :
    run v 3 (phase k (packet 2 s)) =
      some ⟨.D,ones (3*k),true,pre [false,true,true] s⟩ := by cases v <;> rfl

theorem pre1 (v : V) (k : Nat) (s : Stream) :
    run v 6 (phase k (packet 1 (push false s))) =
      some ⟨.D,ones (3*k+1),true,pre [false,true] (push false s)⟩ := by cases v <;> rfl

theorem inc (v : V) (k d : Nat) (s : Stream) (hd : d < 3) :
    ∃ n b, 0 < n ∧ run v n (phase k (packet d (push false s))) =
      some (root b (rep false (3*k) (packet (d+1) (push false s)))) := by
  have h : d=0 ∨ d=1 ∨ d=2 := by omega
  rcases h with rfl|rfl|rfl
  · obtain ⟨n,b,hn,hr⟩ := clear v (3*k) true (pre [true,false] (push false s))
    refine ⟨3+n,b,by omega,?_⟩
    rw [run_add,pre0,Option.bind_some]
    have he : eraseState v true = .D := by cases v <;> rfl
    rw [he] at hr
    exact hr
  · obtain ⟨n,b,hn,hr⟩ := clear v (3*k+1) true (push true (push false s))
    refine ⟨6+n,b,by omega,?_⟩
    rw [run_add,pre1,Option.bind_some]
    have he : eraseState v true = .D := by cases v <;> rfl
    rw [he,rep_add] at hr
    exact hr
  · obtain ⟨n,b,hn,hr⟩ := clear v (3*k) true (pre [true,true] (push false s))
    refine ⟨3+n,b,by omega,?_⟩
    rw [run_add,pre2,Option.bind_some]
    have he : eraseState v true = .D := by cases v <;> rfl
    rw [he] at hr
    exact hr

def encode : List Nat → Stream
  | [] => zeros
  | d::ds => packet d (encode ds)

theorem encode_head (ds : List Nat) : ∃ s, encode ds = push false s := by
  cases ds with
  | nil => exact ⟨zeros,Box33BinaryCounter.zero_push.symm⟩
  | cons d ds => exact ⟨pre [lo d,hi d] (encode ds),rfl⟩

theorem encode_prefix (k : Nat) (ds : List Nat) :
    encode (List.replicate k 0 ++ ds) = rep false (3*k) (encode ds) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,encode,ih,show 3*(k+1) = 3*k+3 by omega,Nat.add_comm (3*k),rep_add]
    rfl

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

theorem phase_zero (k : Nat) : phase k (encode [0]) = phase k (encode []) := by
  simp [encode,packet,lo,hi,pre,Box33BinaryCounter.zero_push]

theorem walk (v : V) (ds : List Nat) (k : Nat) (hv : valid ds) :
    ∃ n b es, 0 < n ∧ valid es ∧ run v n (phase k (encode ds)) = some (root b (encode es)) := by
  induction ds generalizing k with
  | nil =>
    obtain ⟨n,b,hn,hr⟩ := inc v k 0 zeros (by decide)
    refine ⟨n,b,List.replicate k 0 ++ [1],hn,valid_prefix k 1 [] (by decide) (by simp [valid]),?_⟩
    rw [Box33BinaryCounter.zero_push] at hr
    rw [← phase_zero k,encode_prefix]
    exact hr
  | cons d ds ih =>
    have hd : d < 4 := hv d (by simp)
    have ht : valid ds := fun x hx => hv x (by simp [hx])
    by_cases h : d < 3
    · obtain ⟨s,hs⟩ := encode_head ds
      obtain ⟨n,b,hn,hr⟩ := inc v k d s h
      refine ⟨n,b,List.replicate k 0 ++ (d+1)::ds,hn,valid_prefix k (d+1) ds (by omega) ht,?_⟩
      rw [encode,encode_prefix,encode,hs]
      exact hr
    · have he : d = 3 := by omega
      subst d
      obtain ⟨n,b,es,hn,he,hr⟩ := ih (k+1) ht
      refine ⟨3+n,b,es,by omega,he,?_⟩
      rw [run_add,encode,carry,Option.bind_some,hr]

theorem next (v : V) (b : Bool) (ds : List Nat) (hv : valid ds) :
    ∃ n b' es, 0 < n ∧ valid es ∧ run v n (root b (encode ds)) = some (root b' (encode es)) := by
  cases b
  · obtain ⟨s,hs⟩ := encode_head ds
    refine ⟨10,true,ds,by decide,hv,?_⟩
    rw [hs,toggle]
  · obtain ⟨n,b',es,hn,he,hr⟩ := walk v ds 0 hv
    refine ⟨7+n,b',es,by omega,he,?_⟩
    rw [run_add,enter,Option.bind_some,hr]

theorem never_root (v : V) (n : Nat) (b : Bool) (ds : List Nat) (hv : valid ds) :
    run v n (root b (encode ds)) ≠ none := by
  induction n using Nat.strongRecOn generalizing b ds with
  | ind n ih =>
    obtain ⟨k,b',es,hk,he,hr⟩ := next v b ds hv
    intro hn
    by_cases hlt : n < k
    · have h := run_add v n (k-n) (root b (encode ds))
      rw [show n+(k-n)=k by omega,hr,hn] at h
      contradiction
    · have h := run_add v k (n-k) (root b (encode ds))
      rw [show k+(n-k)=n by omega,hn,hr] at h
      exact ih (n-k) (by omega) b' es he h.symm

theorem never_blank (v : V) (n : Nat) : run v n blank ≠ none := by
  have h : root false (encode []) = blank := by
    simp [root,encode,blank,pre,Box33BinaryCounter.zero_push]
  rw [← h]
  exact never_root v n false [] (by simp [valid])

open BB6Coverage

def table (v : V) : Machine := fun s => match v,s with
  | .m5,(0,false) => some ⟨true,true,1⟩
  | .m5,(0,true) => none
  | .m5,(1,false) => some ⟨true,false,2⟩
  | .m5,(1,true) => some ⟨true,true,4⟩
  | .m5,(2,false) => some ⟨false,false,0⟩
  | .m5,(2,true) => some ⟨false,false,3⟩
  | .m5,(3,false) => some ⟨false,true,4⟩
  | .m5,(3,true) => some ⟨false,false,3⟩
  | .m5,(4,false) => some ⟨false,true,5⟩
  | .m5,(4,true) => some ⟨true,true,0⟩
  | .m5,(5,false) => some ⟨false,false,1⟩
  | .m5,(5,true) => some ⟨false,true,4⟩
  | .m6,(0,false) => some ⟨true,true,1⟩
  | .m6,(0,true) => none
  | .m6,(1,false) => some ⟨true,false,2⟩
  | .m6,(1,true) => some ⟨true,true,4⟩
  | .m6,(2,false) => some ⟨false,false,0⟩
  | .m6,(2,true) => some ⟨false,false,3⟩
  | .m6,(3,false) => some ⟨false,true,4⟩
  | .m6,(3,true) => some ⟨false,false,2⟩
  | .m6,(4,false) => some ⟨false,true,5⟩
  | .m6,(4,true) => some ⟨true,true,0⟩
  | .m6,(5,false) => some ⟨false,false,1⟩
  | .m6,(5,true) => some ⟨false,true,4⟩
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
end BB6.Agent13.Box33D18V22LeftRadix
