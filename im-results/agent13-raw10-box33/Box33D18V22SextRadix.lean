import Box33SourceBridge

namespace BB6.Agent13.Box33D18V22SextRadix
open C9Pair
open Box33BinaryCounter (zeros rep ones rep_add)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

inductive V where | m15 deriving DecidableEq, Repr

def step (v : V) (c : Config) : Option Config :=
  match v,c.q,c.a with
  | .m15,.A,false => some (right .B true c)
  | .m15,.A,true => none
  | .m15,.B,false => some (left .C true c)
  | .m15,.B,true => some (right .D true c)
  | .m15,.C,false => some (left .A false c)
  | .m15,.C,true => some (left .D false c)
  | .m15,.D,false => some (right .E false c)
  | .m15,.D,true => some (right .F true c)
  | .m15,.E,false => some (right .F false c)
  | .m15,.E,true => some (left .B true c)
  | .m15,.F,false => some (left .C false c)
  | .m15,.F,true => some (right .A true c)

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

-- Radix six: 0000,0100,0001,0101,0011,0111.
def packet (d : Nat) (s : Stream) : Stream :=
  pre [false,d % 2 == 1,decide (4 ≤ d),decide (d ≥ 2)] s

def root (_v : V) (s : Stream) : Config :=
  ⟨.A,zeros,false,push false s⟩

def phase (_v : V) (k : Nat) (s : Stream) : Config :=
  ⟨.A,ones (4*k+1),s 0,pop s⟩

def blank : Config := ⟨.A,zeros,false,zeros⟩
def enterCost (_v : V) : Nat := 6

theorem enter (v : V) (s : Stream) :
    run v (enterCost v) (root v s) = some (phase v 0 s) := by
  cases v <;> simp [run,step,enterCost,root,phase,ones,rep,right,left,Box33BinaryCounter.zero_push]

theorem carry (v : V) (k : Nat) (s : Stream) :
    run v 4 (phase v k (packet 5 s)) = some (phase v (k+1) s) := by
  unfold phase
  rw [show 4*(k+1)+1 = 4*k+1+4 by omega]
  cases v <;> rfl

theorem clearD (v : V) (n : Nat) (s : Stream) :
    run v (3*(n+1)+4) ⟨.D,ones n,true,push false s⟩ =
      some ⟨.A,zeros,false,rep false (n+1) (push false s)⟩ := by
  induction n generalizing s with
  | zero => cases v <;> simp [run,step,ones,rep,right,left,Box33BinaryCounter.zero_push]
  | succ n ih =>
    rw [show 3*(n+1+1)+4 = 3+(3*(n+1)+4) by omega,run_add]
    have hs : run v 3 ⟨.D,ones (n+1),true,push false s⟩ =
        some ⟨.D,ones n,true,push false (push false s)⟩ := by cases v <;> rfl
    rw [hs,Option.bind_some,ih,← show rep false 1 (push false s) = push false (push false s) by rfl,← rep_add]

theorem preEven (v : V) (k d : Nat) (s : Stream) (hd : d=0 ∨ d=2 ∨ d=4) :
    run v 3 (phase v k (packet d s)) =
      some ⟨.D,ones (4*k),true,push false (push true (pre [decide (4 ≤ d),decide (d ≥ 2)] s))⟩ := by
  rcases hd with rfl|rfl|rfl <;> cases v <;> rfl

theorem preOne (v : V) (k : Nat) (s : Stream) :
    run v 9 (phase v k (packet 1 (push false s))) =
      some ⟨.D,ones (4*k+2),true,push false (push true (push false s))⟩ := by
  cases v <;> rfl

theorem preThree (v : V) (k : Nat) (s : Stream) :
    run v 6 (phase v k (packet 3 s)) =
      some ⟨.D,ones (4*k+1),true,push false (push true (push true s))⟩ := by
  cases v <;> rfl

theorem inc (v : V) (k d : Nat) (s : Stream) (hd : d < 5) :
    ∃ n, 0 < n ∧ run v n (phase v k (packet d (push false s))) =
      some (root v (rep false (4*k) (packet (d+1) (push false s)))) := by
  have he : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl
  · refine ⟨3+(3*(4*k+1)+4),by omega,?_⟩
    rw [run_add,preEven v k 0 (push false s) (by decide),Option.bind_some,clearD,root,
      show 4*k+1=1+4*k by omega,rep_add]
    rfl
  · refine ⟨9+(3*(4*k+2+1)+4),by omega,?_⟩
    rw [run_add,preOne,Option.bind_some,clearD,root,
      show 4*k+2+1=1+(4*k+2) by omega,rep_add,rep_add]
    rfl
  · refine ⟨3+(3*(4*k+1)+4),by omega,?_⟩
    rw [run_add,preEven v k 2 (push false s) (by decide),Option.bind_some,clearD,root,
      show 4*k+1=1+4*k by omega,rep_add]
    rfl
  · refine ⟨6+(3*(4*k+1+1)+4),by omega,?_⟩
    rw [run_add,preThree,Option.bind_some,clearD,root,
      show 4*k+1+1=1+(4*k+1) by omega,rep_add,rep_add]
    rfl
  · refine ⟨3+(3*(4*k+1)+4),by omega,?_⟩
    rw [run_add,preEven v k 4 (push false s) (by decide),Option.bind_some,clearD,root,
      show 4*k+1=1+4*k by omega,rep_add]
    rfl

def encode : List Nat → Stream
  | [] => zeros
  | d::ds => packet d (encode ds)

theorem encode_head (ds : List Nat) : ∃ s, encode ds = push false s := by
  cases ds with
  | nil => exact ⟨zeros,Box33BinaryCounter.zero_push.symm⟩
  | cons d ds => exact ⟨pre [d % 2 == 1,decide (4 ≤ d),decide (d ≥ 2)] (encode ds),rfl⟩

theorem encode_prefix (k : Nat) (ds : List Nat) :
    encode (List.replicate k 0 ++ ds) = rep false (4*k) (encode ds) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,encode,ih,show 4*(k+1) = 4*k+4 by omega,Nat.add_comm (4*k),rep_add]
    rfl

def valid (ds : List Nat) : Prop := ∀ d ∈ ds, d < 6

theorem valid_prefix (k d : Nat) (ds : List Nat) (hd : d < 6)
    (hv : valid ds) : valid (List.replicate k 0 ++ d::ds) := by
  intro x hx
  simp only [List.mem_append,List.mem_cons] at hx
  rcases hx with hx|rfl|hx
  · have h : x=0 := List.eq_of_mem_replicate hx
    omega
  · exact hd
  · exact hv x hx

theorem phase_zero (v : V) (k : Nat) : phase v k (encode [0]) = phase v k (encode []) := by
  simp [encode,packet,pre,Box33BinaryCounter.zero_push]

theorem walk (v : V) (ds : List Nat) (k : Nat) (hv : valid ds) :
    ∃ n es, 0 < n ∧ valid es ∧ run v n (phase v k (encode ds)) = some (root v (encode es)) := by
  induction ds generalizing k with
  | nil =>
    obtain ⟨n,hn,hr⟩ := inc v k 0 zeros (by decide)
    refine ⟨n,List.replicate k 0 ++ [1],hn,valid_prefix k 1 [] (by decide) (by simp [valid]),?_⟩
    rw [Box33BinaryCounter.zero_push] at hr
    rw [← phase_zero v k,encode_prefix]
    exact hr
  | cons d ds ih =>
    have hd : d < 6 := hv d (by simp)
    have ht : valid ds := fun x hx => hv x (by simp [hx])
    by_cases h : d < 5
    · obtain ⟨s,hs⟩ := encode_head ds
      obtain ⟨n,hn,hr⟩ := inc v k d s h
      refine ⟨n,List.replicate k 0 ++ (d+1)::ds,hn,valid_prefix k (d+1) ds (by omega) ht,?_⟩
      rw [encode,encode_prefix,encode,hs]
      exact hr
    · have he : d = 5 := by omega
      subst d
      obtain ⟨n,es,hn,he,hr⟩ := ih (k+1) ht
      refine ⟨4+n,es,by omega,he,?_⟩
      rw [run_add,encode,carry,Option.bind_some,hr]

theorem next (v : V) (ds : List Nat) (hv : valid ds) :
    ∃ n es, 0 < n ∧ valid es ∧ run v n (root v (encode ds)) = some (root v (encode es)) := by
  obtain ⟨n,es,hn,he,hr⟩ := walk v ds 0 hv
  refine ⟨enterCost v+n,es,by omega,he,?_⟩
  rw [run_add,enter,Option.bind_some,hr]

theorem never_root (v : V) (n : Nat) (ds : List Nat) (hv : valid ds) :
    run v n (root v (encode ds)) ≠ none := by
  induction n using Nat.strongRecOn generalizing ds with
  | ind n ih =>
    obtain ⟨k,es,hk,he,hr⟩ := next v ds hv
    intro hn
    by_cases hlt : n < k
    · have h := run_add v n (k-n) (root v (encode ds))
      rw [show n+(k-n)=k by omega,hr,hn] at h
      contradiction
    · have h := run_add v k (n-k) (root v (encode ds))
      rw [show k+(n-k)=n by omega,hn,hr] at h
      exact ih (n-k) (by omega) es he h.symm

theorem never_blank (v : V) (n : Nat) : run v n blank ≠ none := by
  have h : root v (encode []) = blank := by simp [root,encode,blank,Box33BinaryCounter.zero_push]
  rw [← h]
  exact never_root v n [] (by simp [valid])

open BB6Coverage

def table (v : V) : Machine := fun s => match v,s with
  | .m15,(0,false) => some ⟨true,true,1⟩
  | .m15,(0,true) => none
  | .m15,(1,false) => some ⟨true,false,2⟩
  | .m15,(1,true) => some ⟨true,true,3⟩
  | .m15,(2,false) => some ⟨false,false,0⟩
  | .m15,(2,true) => some ⟨false,false,3⟩
  | .m15,(3,false) => some ⟨false,true,4⟩
  | .m15,(3,true) => some ⟨true,true,5⟩
  | .m15,(4,false) => some ⟨false,true,5⟩
  | .m15,(4,true) => some ⟨true,false,1⟩
  | .m15,(5,false) => some ⟨false,false,2⟩
  | .m15,(5,true) => some ⟨true,true,0⟩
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
end BB6.Agent13.Box33D18V22SextRadix
