import Box33SourceBridge

namespace BB6.Agent13.Box33D18V21Counter
open C9Pair
open Box33BinaryCounter (zeros rep ones rep_add)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

inductive V where | m0 | m6 | m7 | m8 deriving DecidableEq, Repr

def step (v : V) (c : Config) : Option Config :=
  match v,c.q,c.a with
  | _,.A,false => some (right .B true c)
  | _,.A,true => none
  | _,.B,false => some (left .C true c)
  | .m0,.B,true => some (right .F true c)
  | .m6,.B,true | .m7,.B,true | .m8,.B,true => some (right .E true c)
  | _,.C,false => some (left .A false c)
  | _,.C,true => some (left .D false c)
  | _,.D,false => some (right .E false c)
  | _,.D,true => some (left .D false c)
  | _,.E,false => some (left .F false c)
  | .m0,.E,true => some (right .A false c)
  | .m6,.E,true | .m7,.E,true | .m8,.E,true => some (right .A true c)
  | .m6,.F,false | .m7,.F,false | .m8,.F,false => some (right .A false c)
  | .m0,.F,false => some (left .D true c)
  | .m8,.F,true => some (right .B true c)
  | .m6,.F,true => some (left .E false c)
  | .m7,.F,true => some (right .C false c)
  | .m0,.F,true => some (right .A true c)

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

def atA (k : Nat) (r : Stream) : Config := ⟨.A,ones (3*k),r 0,pop r⟩
def root (s : Stream) : Config := atA 0 s
def blank : Config := ⟨.A,zeros,false,zeros⟩

def resetCost (v : V) : Nat := if v = .m0 then 5 else 3

theorem clearD (v : V) (n : Nat) (s : Stream) :
    run v (n+1) ⟨.D,ones n,true,s⟩ = some ⟨.D,zeros,false,rep false (n+1) s⟩ := by
  induction n generalizing s with
  | zero => cases v <;> rfl
  | succ n ih =>
    rw [show n+1+1 = (n+1)+1 by omega,run]
    have hs : step v ⟨.D,ones (n+1),true,s⟩ = some ⟨.D,ones n,true,push false s⟩ := by
      cases v <;> rfl
    rw [hs]
    simp only [Option.bind_some]
    rw [ih,← show rep false 1 s = push false s by rfl,← rep_add false (n+1) 1 s]

theorem reset (v : V) (s : Stream) :
    run v (resetCost v) ⟨.D,zeros,false,push false s⟩ = some (root (push false s)) := by
  cases v <;> simp [run,step,resetCost,root,atA,ones,rep,right,left,Box33BinaryCounter.zero_push]

theorem finish (v : V) (n : Nat) (s : Stream) :
    run v (n+1+resetCost v) ⟨.D,ones n,true,s⟩ = some (root (rep false (n+1) s)) := by
  rw [run_add,clearD]
  exact reset v (rep false n s)

theorem carry (v : V) (k : Nat) (s : Stream) :
    run v 3 (atA k (packet 3 s)) = some (atA (k+1) s) := by
  unfold atA
  rw [show 3*(k+1) = 3*k+3 by omega]
  cases v <;> rfl

theorem enter_even_zero (v : V) (b : Bool) (s : Stream) :
    run v 3 (atA 0 (pre [false,false,b] s)) = some ⟨.D,zeros,false,pre [false,true,b] s⟩ := by
  cases v <;> rfl

theorem enter_even_succ (v : V) (k : Nat) (b : Bool) (s : Stream) :
    run v 3 (atA (k+1) (pre [false,false,b] s)) = some ⟨.D,ones (3*k+2),true,pre [false,true,b] s⟩ := by
  unfold atA
  rw [show 3*(k+1) = 3*k+3 by omega]
  cases v <;> rfl

theorem inc_even (v : V) (k : Nat) (b : Bool) (s : Stream) :
    run v (3+3*k+resetCost v) (atA k (pre [false,false,b] s)) = some (root (rep false (3*k) (pre [false,true,b] s))) := by
  cases k with
  | zero =>
    rw [show 3+3*0+resetCost v = 3+resetCost v by omega,run_add,enter_even_zero]
    exact reset v (pre [true,b] s)
  | succ k =>
    rw [show 3+3*(k+1)+resetCost v = 3+(3*k+2+1+resetCost v) by omega,run_add,enter_even_succ]
    rw [show 3*(k+1) = 3*k+2+1 by omega]
    exact finish v (3*k+2) _

theorem enter_one0 (k : Nat) (s : Stream) :
    run .m0 3 (atA k (packet 1 s)) = some ⟨.D,ones (3*k+1),true,push true s⟩ := by rfl

theorem enter_one6 (k : Nat) (s : Stream) :
    run .m6 8 (atA k (packet 1 s)) = some ⟨.D,ones (3*k),true,pre [false,true] s⟩ := by rfl

theorem enter_one7 (k : Nat) (s : Stream) :
    run .m7 8 (atA k (packet 1 s)) = some ⟨.D,ones (3*k),true,pre [false,true] s⟩ := by rfl

theorem enter_one8 (k : Nat) (s : Stream) :
    run .m8 6 (atA k (packet 1 s)) = some ⟨.D,ones (3*k),true,pre [false,true] s⟩ := by rfl

theorem inc (v : V) (k d : Nat) (s : Stream) (hd : d < 3) :
    ∃ n, 0 < n ∧ run v n (atA k (packet d s)) = some (root (rep false (3*k) (packet (d+1) s))) := by
  have h : d=0 ∨ d=1 ∨ d=2 := by omega
  rcases h with rfl|rfl|rfl
  · exact ⟨3+3*k+resetCost v,by omega,inc_even v k false s⟩
  · cases v with
    | m0 =>
      refine ⟨3+(3*k+1+1+resetCost .m0),by omega,?_⟩
      rw [run_add,enter_one0]
      simp only [Option.bind_some]
      rw [finish,show 3*k+1+1 = 3*k+2 by omega,rep_add]
      rfl
    | m6 =>
      refine ⟨8+(3*k+0+1+resetCost .m6),by omega,?_⟩
      rw [run_add,enter_one6]
      simp only [Option.bind_some]
      rw [finish,show 3*k+0+1 = 3*k+1 by omega,rep_add]
      rfl
    | m7 =>
      refine ⟨8+(3*k+0+1+resetCost .m7),by omega,?_⟩
      rw [run_add,enter_one7]
      simp only [Option.bind_some]
      rw [finish,show 3*k+0+1 = 3*k+1 by omega,rep_add]
      rfl
    | m8 =>
      refine ⟨6+(3*k+0+1+resetCost .m8),by omega,?_⟩
      rw [run_add,enter_one8]
      simp only [Option.bind_some]
      rw [finish,show 3*k+0+1 = 3*k+1 by omega,rep_add]
      rfl
  · exact ⟨3+3*k+resetCost v,by omega,inc_even v k true s⟩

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

theorem atA_zero (k : Nat) : atA k (encode [0]) = atA k (encode []) := by
  simp [encode,packet,lo,hi,pre,Box33BinaryCounter.zero_push]

theorem walk (v : V) (ds : List Nat) (k : Nat) (hv : valid ds) :
    ∃ n es, 0 < n ∧ valid es ∧ run v n (atA k (encode ds)) = some (root (encode es)) := by
  induction ds generalizing k with
  | nil =>
    obtain ⟨n,hn,hr⟩ := inc v k 0 zeros (by decide)
    refine ⟨n,List.replicate k 0 ++ [1],hn,valid_prefix k 1 [] (by decide) (by simp [valid]),?_⟩
    rw [← atA_zero k,encode_prefix]
    exact hr
  | cons d ds ih =>
    have hd : d < 4 := hv d (by simp)
    have ht : valid ds := fun x hx => hv x (by simp [hx])
    by_cases h : d < 3
    · obtain ⟨n,hn,hr⟩ := inc v k d (encode ds) h
      exact ⟨n, List.replicate k 0 ++ (d+1)::ds,hn,valid_prefix k (d+1) ds (by omega) ht,
        by rw [encode,encode_prefix]; exact hr⟩
    · have he : d = 3 := by omega
      subst d
      obtain ⟨n,es,hn,he,hr⟩ := ih (k+1) ht
      refine ⟨3+n,es,by omega,he,?_⟩
      rw [run_add,encode,carry,Option.bind_some,hr]

theorem never_root (v : V) (n : Nat) (ds : List Nat) (hv : valid ds) :
    run v n (root (encode ds)) ≠ none := by
  induction n using Nat.strongRecOn generalizing ds with
  | ind n ih =>
    obtain ⟨k,es,hk,he,hr⟩ := walk v ds 0 hv
    have hr' : run v k (root (encode ds)) = some (root (encode es)) := hr
    intro hn
    by_cases hlt : n < k
    · have h := run_add v n (k-n) (root (encode ds))
      rw [show n+(k-n)=k by omega,hr',hn] at h
      contradiction
    · have h := run_add v k (n-k) (root (encode ds))
      rw [show k+(n-k)=n by omega,hn,hr'] at h
      exact ih (n-k) (by omega) es he h.symm

theorem never_blank (v : V) (n : Nat) : run v n blank ≠ none :=
  never_root v n [] (by simp [valid])

open BB6Coverage

def table (v : V) : Machine := fun s => match v,s with
  | _,(0,false) => some ⟨true,true,1⟩
  | _,(0,true) => none
  | _,(1,false) => some ⟨true,false,2⟩
  | .m0,(1,true) => some ⟨true,true,5⟩
  | .m6,(1,true) | .m7,(1,true) | .m8,(1,true) => some ⟨true,true,4⟩
  | _,(2,false) => some ⟨false,false,0⟩
  | _,(2,true) => some ⟨false,false,3⟩
  | _,(3,false) => some ⟨false,true,4⟩
  | _,(3,true) => some ⟨false,false,3⟩
  | _,(4,false) => some ⟨false,false,5⟩
  | .m0,(4,true) => some ⟨false,true,0⟩
  | .m6,(4,true) | .m7,(4,true) | .m8,(4,true) => some ⟨true,true,0⟩
  | .m6,(5,false) | .m7,(5,false) | .m8,(5,false) => some ⟨false,true,0⟩
  | .m0,(5,false) => some ⟨true,false,3⟩
  | .m8,(5,true) => some ⟨true,true,1⟩
  | .m6,(5,true) => some ⟨false,false,4⟩
  | .m7,(5,true) => some ⟨false,true,2⟩
  | .m0,(5,true) => some ⟨true,true,0⟩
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
end BB6.Agent13.Box33D18V21Counter
