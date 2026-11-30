import Box33SourceBridge

namespace BB6.Agent13.Box33D18V22ResetRadix
open C9Pair
open Box33BinaryCounter (zeros rep ones rep_add)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

inductive V where | m20 | m21 deriving DecidableEq, Repr

def step (v : V) (c : Config) : Option Config :=
  match v,c.q,c.a with
  | .m20,.A,false => some (right .B true c)
  | .m20,.A,true => none
  | .m20,.B,false => some (left .C true c)
  | .m20,.B,true => some (right .F true c)
  | .m20,.C,false => some (left .A false c)
  | .m20,.C,true => some (left .D false c)
  | .m20,.D,false => some (right .E false c)
  | .m20,.D,true => some (left .D false c)
  | .m20,.E,false => some (right .F false c)
  | .m20,.E,true => some (left .C false c)
  | .m20,.F,false => some (left .D true c)
  | .m20,.F,true => some (right .A true c)
  | .m21,.A,false => some (right .B true c)
  | .m21,.A,true => none
  | .m21,.B,false => some (left .C true c)
  | .m21,.B,true => some (right .F true c)
  | .m21,.C,false => some (left .A false c)
  | .m21,.C,true => some (left .D false c)
  | .m21,.D,false => some (right .E false c)
  | .m21,.D,true => some (left .D false c)
  | .m21,.E,false => some (right .F false c)
  | .m21,.E,true => some (left .A true c)
  | .m21,.F,false => some (left .D true c)
  | .m21,.F,true => some (right .A true c)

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
def base (v : V) : Nat := if v = .m20 then 0 else 2

def root (v : V) (b : Bool) (s : Stream) : Config :=
  match v with
  | .m20 => ⟨.E,zeros,false,push true s⟩
  | .m21 => ⟨.D,zeros,false,pre [false,false,b] s⟩

def phase (v : V) (k : Nat) (s : Stream) : Config :=
  ⟨.A,ones (3*k+base v+1),s 0,pop s⟩
def blank : Config := ⟨.A,zeros,false,zeros⟩
def enterCost (v : V) : Nat := if v = .m20 then 2 else 8

theorem enter (v : V) (s : Stream) :
    run v (enterCost v) (root v true s) = some (phase v 0 s) := by
  cases v <;> simp [run,step,enterCost,root,phase,base,right,left,ones,rep,pre,Box33BinaryCounter.zero_push]

theorem toggle (s : Stream) : run .m21 10 (root .m21 false s) = some (root .m21 true s) := by
  simp [run,step,root,right,left,pre,Box33BinaryCounter.zero_push]

theorem carry (v : V) (k : Nat) (s : Stream) :
    run v 3 (phase v k (packet 3 s)) = some (phase v (k+1) s) := by
  unfold phase
  rw [show 3*(k+1)+base v+1 = 3*k+base v+1+3 by omega]
  cases v <;> rfl

theorem clearD (v : V) (n : Nat) (s : Stream) :
    run v (n+1) ⟨.D,ones n,true,s⟩ =
      some ⟨.D,zeros,false,rep false (n+1) s⟩ := by
  induction n generalizing s with
  | zero => cases v <;> rfl
  | succ n ih =>
    rw [show n+1+1 = (n+1)+1 by omega,run]
    have hs : step v ⟨.D,ones (n+1),true,s⟩ = some ⟨.D,ones n,true,push false s⟩ := by cases v <;> rfl
    rw [hs,Option.bind_some,ih,← show rep false 1 s = push false s by rfl,← rep_add false (n+1) 1 s]

theorem pre0 (v : V) (k : Nat) (s : Stream) :
    run v 3 (phase v k (packet 0 s)) =
      some ⟨.D,ones (3*k+base v),true,pre [false,true,false] s⟩ := by cases v <;> rfl

theorem pre1 (v : V) (k : Nat) (s : Stream) :
    run v 3 (phase v k (packet 1 s)) =
      some ⟨.D,ones (3*k+base v+2),true,push true s⟩ := by cases v <;> rfl

theorem pre2 (v : V) (k : Nat) (s : Stream) :
    run v 3 (phase v k (packet 2 s)) =
      some ⟨.D,ones (3*k+base v),true,pre [false,true,true] s⟩ := by cases v <;> rfl

theorem afterClear (v : V) (k d : Nat) (s : Stream) (hd : d < 3) :
    ∃ n, 0 < n ∧ run v n (phase v k (packet d s)) =
      some ⟨.D,zeros,false,rep false (base v+1) (rep false (3*k) (packet (d+1) s))⟩ := by
  have h : d=0 ∨ d=1 ∨ d=2 := by omega
  rcases h with rfl|rfl|rfl
  · refine ⟨3+(3*k+base v+1),by omega,?_⟩
    rw [run_add,pre0,Option.bind_some,clearD,
      show 3*k+base v+1 = (base v+1)+3*k by omega,rep_add]
    rfl
  · refine ⟨3+(3*k+base v+2+1),by omega,?_⟩
    rw [run_add,pre1,Option.bind_some,clearD,
      show 3*k+base v+2+1 = (base v+1)+3*k+2 by omega,rep_add,rep_add]
    rfl
  · refine ⟨3+(3*k+base v+1),by omega,?_⟩
    rw [run_add,pre2,Option.bind_some,clearD,
      show 3*k+base v+1 = (base v+1)+3*k by omega,rep_add]
    rfl

def postCost (v : V) : Nat := if v = .m20 then 10 else 0

theorem post (v : V) (s : Stream) :
    run v (postCost v) ⟨.D,zeros,false,rep false (base v+1) (push false s)⟩ =
      some (root v false (push false s)) := by
  cases v <;> simp [postCost,base,run,step,root,right,left,pre,rep,Box33BinaryCounter.zero_push]

theorem packet_rep_head (k d : Nat) (s : Stream) :
    ∃ t, rep false k (packet d s) = push false t := by
  cases k with
  | zero => exact ⟨pre [lo d,hi d] s,rfl⟩
  | succ k => exact ⟨rep false k (packet d s),rfl⟩

theorem inc (v : V) (k d : Nat) (s : Stream) (hd : d < 3) :
    ∃ n, 0 < n ∧ run v n (phase v k (packet d s)) =
      some (root v false (rep false (3*k) (packet (d+1) s))) := by
  obtain ⟨n,hn,hr⟩ := afterClear v k d s hd
  obtain ⟨t,ht⟩ := packet_rep_head (3*k) (d+1) s
  refine ⟨n+postCost v,by omega,?_⟩
  rw [run_add,hr,Option.bind_some,ht,post]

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

theorem phase_zero (v : V) (k : Nat) : phase v k (encode [0]) = phase v k (encode []) := by
  simp [encode,packet,lo,hi,pre,Box33BinaryCounter.zero_push]

theorem walk (v : V) (ds : List Nat) (k : Nat) (hv : valid ds) :
    ∃ n es, 0 < n ∧ valid es ∧ run v n (phase v k (encode ds)) = some (root v false (encode es)) := by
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
    · obtain ⟨n,hn,hr⟩ := inc v k d (encode ds) h
      exact ⟨n, List.replicate k 0 ++ (d+1)::ds,hn,valid_prefix k (d+1) ds (by omega) ht,
        by rw [encode,encode_prefix]; exact hr⟩
    · have he : d = 3 := by omega
      subst d
      obtain ⟨n,es,hn,he,hr⟩ := ih (k+1) ht
      refine ⟨3+n,es,by omega,he,?_⟩
      rw [run_add,encode,carry,Option.bind_some,hr]

theorem next (v : V) (b : Bool) (ds : List Nat) (hv : valid ds) :
    ∃ n b' es, 0 < n ∧ valid es ∧ run v n (root v b (encode ds)) = some (root v b' (encode es)) := by
  cases v with
  | m20 =>
    obtain ⟨n,es,hn,he,hr⟩ := walk .m20 ds 0 hv
    refine ⟨enterCost .m20+n,false,es,by omega,he,?_⟩
    change run .m20 (enterCost .m20+n) (root .m20 true (encode ds)) = _
    rw [run_add,enter,Option.bind_some,hr]
  | m21 =>
    cases b
    · exact ⟨10,true,ds,by decide,hv,toggle (encode ds)⟩
    · obtain ⟨n,es,hn,he,hr⟩ := walk .m21 ds 0 hv
      refine ⟨enterCost .m21+n,false,es,by omega,he,?_⟩
      rw [run_add,enter,Option.bind_some,hr]

theorem never_root (v : V) (n : Nat) (b : Bool) (ds : List Nat) (hv : valid ds) :
    run v n (root v b (encode ds)) ≠ none := by
  induction n using Nat.strongRecOn generalizing b ds with
  | ind n ih =>
    obtain ⟨k,b',es,hk,he,hr⟩ := next v b ds hv
    intro hn
    by_cases hlt : n < k
    · have h := run_add v n (k-n) (root v b (encode ds))
      rw [show n+(k-n)=k by omega,hr,hn] at h
      contradiction
    · have h := run_add v k (n-k) (root v b (encode ds))
      rw [show k+(n-k)=n by omega,hn,hr] at h
      exact ih (n-k) (by omega) b' es he h.symm

def entryCost (v : V) : Nat := if v = .m20 then 4 else 10

theorem entry (v : V) : run v (entryCost v) blank = some (root v true (encode [])) := by
  cases v <;> simp [run,step,blank,entryCost,root,encode,pre,right,left,Box33BinaryCounter.zero_push]

theorem never_blank (v : V) (n : Nat) : run v n blank ≠ none := by
  let t := entryCost v
  have hr : run v t blank = some (root v true (encode [])) := entry v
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
  | .m20,(0,false) => some ⟨true,true,1⟩
  | .m20,(0,true) => none
  | .m20,(1,false) => some ⟨true,false,2⟩
  | .m20,(1,true) => some ⟨true,true,5⟩
  | .m20,(2,false) => some ⟨false,false,0⟩
  | .m20,(2,true) => some ⟨false,false,3⟩
  | .m20,(3,false) => some ⟨false,true,4⟩
  | .m20,(3,true) => some ⟨false,false,3⟩
  | .m20,(4,false) => some ⟨false,true,5⟩
  | .m20,(4,true) => some ⟨false,false,2⟩
  | .m20,(5,false) => some ⟨true,false,3⟩
  | .m20,(5,true) => some ⟨true,true,0⟩
  | .m21,(0,false) => some ⟨true,true,1⟩
  | .m21,(0,true) => none
  | .m21,(1,false) => some ⟨true,false,2⟩
  | .m21,(1,true) => some ⟨true,true,5⟩
  | .m21,(2,false) => some ⟨false,false,0⟩
  | .m21,(2,true) => some ⟨false,false,3⟩
  | .m21,(3,false) => some ⟨false,true,4⟩
  | .m21,(3,true) => some ⟨false,false,3⟩
  | .m21,(4,false) => some ⟨false,true,5⟩
  | .m21,(4,true) => some ⟨true,false,0⟩
  | .m21,(5,false) => some ⟨true,false,3⟩
  | .m21,(5,true) => some ⟨true,true,0⟩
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
end BB6.Agent13.Box33D18V22ResetRadix
