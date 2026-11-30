import Box33SourceBridge

namespace BB6.Agent13.Box33D18V23Last
open C9Pair
open Box33BinaryCounter (zeros rep ones rep_add)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def step (c : Config) : Option Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (right .D true c)
  | .B,false => some (left .C true c)
  | .B,true => none
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (right .E true c)
  | .E,false => some (left .F true c)
  | .E,true => some (right .A true c)
  | .F,false => some (right .E false c)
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

def pre : List Bool → Stream → Stream
  | [],s => s
  | b::w,s => push b (pre w s)

def lo (d : Nat) : Bool := d % 2 == 1
def hi (d : Nat) : Bool := d / 2 == 1

def marker : Stream := pre [false,true,true] zeros
def packet (d : Nat) (s : Stream) : Stream := pre [lo d,lo d,hi d] s

def root (b : Bool) (s : Stream) : Config := ⟨.E,marker,b,s⟩
def phase (k : Nat) (s : Stream) : Config := ⟨.A,rep true (3*k+1) marker,s 0,pop s⟩
def blank : Config := ⟨.A,zeros,false,zeros⟩

theorem toggle (s : Stream) : run 2 (root false s) = some (root true s) := by rfl

theorem enter (s : Stream) : run 1 (root true s) = some (phase 0 s) := by rfl

theorem clear (n : Nat) (s : Stream) :
    run (n+2) ⟨.F,rep true n marker,true,s⟩ = some (root false (rep false n s)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [show n+1+2 = (n+2)+1 by omega,run]
    have hs : step ⟨.F,rep true (n+1) marker,true,s⟩ = some ⟨.F,rep true n marker,true,push false s⟩ := by rfl
    rw [hs]
    simp only [Option.bind_some]
    rw [ih,← show rep false 1 s = push false s by rfl,← rep_add false n 1 s]

theorem carry (k : Nat) (s : Stream) : run 3 (phase k (packet 3 s)) = some (phase (k+1) s) := by
  unfold phase
  rw [show 3*(k+1)+1 = 3*k+1+3 by omega]
  rfl

theorem enter_even (k : Nat) (b : Bool) (s : Stream) :
    run 5 (phase k (pre [false,false,b] s)) = some ⟨.F,rep true (3*k) marker,true,pre [true,true,b] s⟩ := by rfl

theorem enter_one (k : Nat) (s : Stream) :
    run 3 (phase k (packet 1 s)) = some ⟨.F,rep true (3*k+2) marker,true,push true s⟩ := by rfl

theorem inc (k d : Nat) (s : Stream) (hd : d < 3) :
    ∃ n, 0 < n ∧ run n (phase k (packet d s)) = some (root false (rep false (3*k) (packet (d+1) s))) := by
  have h : d=0 ∨ d=1 ∨ d=2 := by omega
  rcases h with rfl|rfl|rfl
  · refine ⟨5+(3*k+2),by omega,?_⟩
    rw [run_add]
    change (run 5 (phase k (pre [false,false,false] s))).bind _ = _
    rw [enter_even,Option.bind_some,clear]
    rfl
  · refine ⟨3+(3*k+2+2),by omega,?_⟩
    rw [run_add,enter_one,Option.bind_some,clear,rep_add]
    rfl
  · refine ⟨5+(3*k+2),by omega,?_⟩
    rw [run_add]
    change (run 5 (phase k (pre [false,false,true] s))).bind _ = _
    rw [enter_even,Option.bind_some,clear]
    rfl

def encode : List Nat → Stream
  | [] => zeros
  | d::ds => packet d (encode ds)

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

theorem walk (ds : List Nat) (k : Nat) (hv : valid ds) :
    ∃ n es, 0 < n ∧ valid es ∧ run n (phase k (encode ds)) = some (root false (encode es)) := by
  induction ds generalizing k with
  | nil =>
    obtain ⟨n,hn,hr⟩ := inc k 0 zeros (by decide)
    refine ⟨n,List.replicate k 0 ++ [1],hn,valid_prefix k 1 [] (by decide) (by simp [valid]),?_⟩
    rw [← phase_zero k,encode_prefix]
    exact hr
  | cons d ds ih =>
    have hd : d < 4 := hv d (by simp)
    have ht : valid ds := fun x hx => hv x (by simp [hx])
    by_cases h : d < 3
    · obtain ⟨n,hn,hr⟩ := inc k d (encode ds) h
      exact ⟨n, List.replicate k 0 ++ (d+1)::ds,hn,valid_prefix k (d+1) ds (by omega) ht,
        by rw [encode,encode_prefix]; exact hr⟩
    · have he : d = 3 := by omega
      subst d
      obtain ⟨n,es,hn,he,hr⟩ := ih (k+1) ht
      refine ⟨3+n,es,by omega,he,?_⟩
      rw [run_add,encode,carry,Option.bind_some,hr]

theorem next (b : Bool) (ds : List Nat) (hv : valid ds) :
    ∃ n b' es, 0 < n ∧ valid es ∧ run n (root b (encode ds)) = some (root b' (encode es)) := by
  cases b
  · refine ⟨2,true,ds,?_,hv,toggle _⟩
    decide
  · obtain ⟨n,es,hn,he,hr⟩ := walk ds 0 hv
    refine ⟨1+n,false,es,by omega,he,?_⟩
    rw [run_add,enter,Option.bind_some,hr]

theorem never_root (n : Nat) (b : Bool) (ds : List Nat) (hv : valid ds) :
    run n (root b (encode ds)) ≠ none := by
  induction n using Nat.strongRecOn generalizing b ds with
  | ind n ih =>
    obtain ⟨k,b',es,hk,he,hr⟩ := next b ds hv
    intro hn
    by_cases hlt : n < k
    · have h := run_add n (k-n) (root b (encode ds))
      rw [show n+(k-n)=k by omega,hr,hn] at h
      contradiction
    · have h := run_add k (n-k) (root b (encode ds))
      rw [show k+(n-k)=n by omega,hn,hr] at h
      exact ih (n-k) (by omega) b' es he h.symm

theorem entry : run 11 blank = some (root true (encode [])) := by
  simp only [run,step,blank,root,marker,encode,pre,right,left,push_zero,pop_push,Box33BinaryCounter.zero_head,Box33BinaryCounter.zero_pop,Box33BinaryCounter.zero_push,Option.bind_some]

theorem never_blank (n : Nat) : run n blank ≠ none := by
  intro hn
  by_cases hlt : n < 11
  · have h := run_add n (11-n) blank
    rw [show n+(11-n)=11 by omega,entry,hn] at h
    contradiction
  · have h := run_add 11 (n-11) blank
    rw [show 11+(n-11)=n by omega,hn,entry] at h
    exact never_root _ true [] (by simp [valid]) h.symm

open BB6Coverage

def table : Machine := fun s => match s with
  | (0,false) => some ⟨true,true,1⟩
  | (0,true) => some ⟨true,true,3⟩
  | (1,false) => some ⟨true,false,2⟩
  | (1,true) => none
  | (2,false) => some ⟨false,false,0⟩
  | (2,true) => some ⟨false,false,3⟩
  | (3,false) => some ⟨false,true,4⟩
  | (3,true) => some ⟨true,true,4⟩
  | (4,false) => some ⟨true,false,5⟩
  | (4,true) => some ⟨true,true,0⟩
  | (5,false) => some ⟨false,true,4⟩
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
end BB6.Agent13.Box33D18V23Last
