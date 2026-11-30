import Box33SourceBridge

namespace BB6.Agent13.Box33D18V22QuadRadix
open C9Pair
open Box33BinaryCounter (zeros rep ones rep_add)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

inductive V where | m8 | m9 | m11 deriving DecidableEq, Repr

def step (v : V) (c : Config) : Option Config :=
  match v,c.q,c.a with
  | .m8,.A,false => some (right .B true c)
  | .m8,.A,true => some (left .A false c)
  | .m8,.B,false => some (left .C true c)
  | .m8,.B,true => some (left .D false c)
  | .m8,.C,false => some (left .A false c)
  | .m8,.C,true => some (left .D false c)
  | .m8,.D,false => some (right .E false c)
  | .m8,.D,true => some (right .F true c)
  | .m8,.E,false => some (right .F false c)
  | .m8,.E,true => none
  | .m8,.F,false => some (left .A true c)
  | .m8,.F,true => some (right .D true c)
  | .m9,.A,false => some (right .B true c)
  | .m9,.A,true => some (left .A false c)
  | .m9,.B,false => some (left .C true c)
  | .m9,.B,true => some (left .A true c)
  | .m9,.C,false => some (left .A false c)
  | .m9,.C,true => some (left .D false c)
  | .m9,.D,false => some (right .E false c)
  | .m9,.D,true => some (right .F true c)
  | .m9,.E,false => some (right .F false c)
  | .m9,.E,true => none
  | .m9,.F,false => some (left .A true c)
  | .m9,.F,true => some (right .D true c)
  | .m11,.A,false => some (right .B true c)
  | .m11,.A,true => some (left .C false c)
  | .m11,.B,false => some (left .C true c)
  | .m11,.B,true => some (left .B true c)
  | .m11,.C,false => some (left .A false c)
  | .m11,.C,true => some (left .D false c)
  | .m11,.D,false => some (right .E false c)
  | .m11,.D,true => some (right .F true c)
  | .m11,.E,false => some (right .F false c)
  | .m11,.E,true => none
  | .m11,.F,false => some (left .A true c)
  | .m11,.F,true => some (right .D false c)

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

def packet (d : Nat) (s : Stream) : Stream := pre [lo d,lo d,lo d,hi d] s

def pairs : Nat → Stream
  | 0 => zeros
  | n+1 => push false (push true (pairs n))

def marks (v : V) (k : Nat) : Stream :=
  if v = .m11 then pairs (2*k) else ones (4*k+1)

def root (v : V) (s : Stream) : Config :=
  if v = .m11 then ⟨.E,zeros,false,push true s⟩
  else ⟨.C,zeros,true,push true s⟩

def phase (v : V) (k : Nat) (s : Stream) : Config :=
  ⟨.D,marks v k,s 0,pop s⟩

def blank : Config := ⟨.A,zeros,false,zeros⟩
def enterCost (v : V) : Nat := if v = .m11 then 2 else 4

theorem enter (v : V) (s : Stream) :
    run v (enterCost v) (root v s) = some (phase v 0 s) := by
  cases v <;> simp [run,step,enterCost,root,phase,marks,pairs,ones,rep,right,left,Box33BinaryCounter.zero_push]

theorem carry (v : V) (k : Nat) (s : Stream) :
    run v 4 (phase v k (packet 3 s)) = some (phase v (k+1) s) := by
  unfold phase marks
  rw [show 4*(k+1)+1 = 4*k+1+4 by omega, show 2*(k+1) = 2*k+2 by omega]
  cases v <;> rfl

theorem clearA (v : V) (hv : v ≠ .m11) (n : Nat) (s : Stream) :
    run v (n+1) ⟨.A,ones n,true,s⟩ =
      some ⟨.A,zeros,false,rep false (n+1) s⟩ := by
  induction n generalizing s with
  | zero => cases v <;> first | contradiction | rfl
  | succ n ih =>
    rw [show n+1+1 = (n+1)+1 by omega,run]
    have hs : step v ⟨.A,ones (n+1),true,s⟩ = some ⟨.A,ones n,true,push false s⟩ := by
      cases v <;> first | contradiction | rfl
    rw [hs,Option.bind_some,ih,← show rep false 1 s = push false s by rfl,← rep_add false (n+1) 1 s]

theorem clearPairs (n : Nat) (s : Stream) :
    run .m11 (2*(n+1)) ⟨.A,pairs n,true,s⟩ =
      some ⟨.A,zeros,false,rep false (2*(n+1)) s⟩ := by
  induction n generalizing s with
  | zero => simp [run,step,pairs,rep,right,left,Box33BinaryCounter.zero_push]
  | succ n ih =>
    rw [show 2*(n+1+1) = 2+2*(n+1) by omega,run_add]
    have hs : run .m11 2 ⟨.A,pairs (n+1),true,s⟩ =
        some ⟨.A,pairs n,true,rep false 2 s⟩ := by rfl
    rw [hs,Option.bind_some,ih,← rep_add,show 2*(n+1)+2 = 2+2*(n+1) by omega]

def stopCost (v : V) : Nat := if v = .m8 then 13 else 11

theorem preEven (v : V) (hv : v ≠ .m11) (k d : Nat) (s : Stream) (hd : d = 0 ∨ d = 2) :
    run v (stopCost v) (phase v k (packet d s)) =
      some ⟨.A,ones (4*k),true,packet (d+1) s⟩ := by
  rcases hd with rfl|rfl <;> cases v <;> first | contradiction | rfl

theorem preOne (v : V) (hv : v ≠ .m11) (k : Nat) (s : Stream) :
    run v 4 (phase v k (packet 1 s)) =
      some ⟨.A,ones (4*k+3),true,push true s⟩ := by
  cases v <;> first | contradiction | rfl

theorem preOne11 (k : Nat) (s : Stream) :
    run .m11 4 (phase .m11 k (packet 1 s)) =
      some ⟨.A,pairs (2*k+1),true,push true s⟩ := by rfl

theorem preEven11Zero (d : Nat) (s : Stream) (hd : d = 0 ∨ d = 2) :
    run .m11 8 (phase .m11 0 (packet d s)) =
      some ⟨.A,zeros,false,push false (packet (d+1) s)⟩ := by
  rcases hd with rfl|rfl <;> simp [run,step,phase,marks,pairs,packet,pre,lo,hi,right,left,Box33BinaryCounter.zero_push]

theorem preEven11Succ (k d : Nat) (s : Stream) (hd : d = 0 ∨ d = 2) :
    run .m11 8 (phase .m11 (k+1) (packet d s)) =
      some ⟨.A,pairs (2*k+1),true,push false (packet (d+1) s)⟩ := by
  unfold phase marks
  rw [show 2*(k+1) = 2*k+2 by omega]
  rcases hd with rfl|rfl <;> rfl

theorem oneZeros (k : Nat) (s : Stream) :
    rep false (4*k+4) (push true s) =
      push false (rep false (4*k) (packet 2 s)) := by
  rw [show 4*k+4 = 1+(4*k+3) by omega,rep_add,rep_add]
  rfl

theorem afterClear (v : V) (k d : Nat) (s : Stream) (hd : d < 3) :
    ∃ n, 0 < n ∧ run v n (phase v k (packet d s)) =
      some ⟨.A,zeros,false,push false (rep false (4*k) (packet (d+1) s))⟩ := by
  by_cases hv : v = .m11
  · subst v
    by_cases h : d=1
    · subst d
      refine ⟨4+2*(2*k+1+1),by omega,?_⟩
      rw [run_add,preOne11,Option.bind_some,clearPairs,
        show 2*(2*k+1+1)=4*k+4 by omega,oneZeros]
    · have he : d=0 ∨ d=2 := by omega
      cases k with
      | zero => exact ⟨8,by decide,preEven11Zero d s he⟩
      | succ k =>
        refine ⟨8+2*(2*k+1+1),by omega,?_⟩
        rw [run_add,preEven11Succ k d s he,Option.bind_some,clearPairs,
          show 2*(2*k+1+1)=4*(k+1) by omega,
          ← show rep false 1 (packet (d+1) s) = push false (packet (d+1) s) by rfl,
          ← rep_add,show 4*(k+1)+1=1+4*(k+1) by omega,rep_add]
        rfl
  · by_cases h : d=1
    · subst d
      refine ⟨4+(4*k+3+1),by omega,?_⟩
      rw [run_add,preOne v hv,Option.bind_some,clearA v hv,
        show 4*k+3+1=4*k+4 by omega,oneZeros]
    · have he : d=0 ∨ d=2 := by omega
      refine ⟨stopCost v+(4*k+1),by omega,?_⟩
      rw [run_add,preEven v hv k d s he,Option.bind_some,clearA v hv,
        show 4*k+1=1+4*k by omega,rep_add]
      rfl

def postCost (v : V) : Nat := if v = .m11 then 4 else 2

theorem post (v : V) (s : Stream) :
    run v (postCost v) ⟨.A,zeros,false,push false s⟩ =
      some (root v s) := by
  cases v <;> simp [run,step,postCost,root,right,left,Box33BinaryCounter.zero_push]

theorem inc (v : V) (k d : Nat) (s : Stream) (hd : d < 3) :
    ∃ n, 0 < n ∧ run v n (phase v k (packet d s)) =
      some (root v (rep false (4*k) (packet (d+1) s))) := by
  obtain ⟨n,hn,hr⟩ := afterClear v k d s hd
  refine ⟨n+postCost v,by omega,?_⟩
  rw [run_add,hr,Option.bind_some,post]

def encode : List Nat → Stream
  | [] => zeros
  | d::ds => packet d (encode ds)

theorem encode_prefix (k : Nat) (ds : List Nat) :
    encode (List.replicate k 0 ++ ds) = rep false (4*k) (encode ds) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,encode,ih,show 4*(k+1) = 4*k+4 by omega,Nat.add_comm (4*k),rep_add]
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
    ∃ n es, 0 < n ∧ valid es ∧ run v n (phase v k (encode ds)) = some (root v (encode es)) := by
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

def entryCost (v : V) : Nat := if v = .m11 then 4 else 2

theorem entry (v : V) : run v (entryCost v) blank = some (root v (encode [])) := by
  cases v <;> simp [run,step,blank,entryCost,root,encode,pre,right,left,Box33BinaryCounter.zero_push]

theorem never_blank (v : V) (n : Nat) : run v n blank ≠ none := by
  let t := entryCost v
  have hr : run v t blank = some (root v (encode [])) := entry v
  intro hn
  by_cases hlt : n < t
  · have h := run_add v n (t-n) blank
    rw [show n+(t-n)=t by omega,hr,hn] at h
    contradiction
  · have h := run_add v t (n-t) blank
    rw [show t+(n-t)=n by omega,hr,hn] at h
    exact never_root v _ [] (by simp [valid]) h.symm

open BB6Coverage

def table (v : V) : Machine := fun s => match v,s with
  | .m8,(0,false) => some ⟨true,true,1⟩
  | .m8,(0,true) => some ⟨false,false,0⟩
  | .m8,(1,false) => some ⟨true,false,2⟩
  | .m8,(1,true) => some ⟨false,false,3⟩
  | .m8,(2,false) => some ⟨false,false,0⟩
  | .m8,(2,true) => some ⟨false,false,3⟩
  | .m8,(3,false) => some ⟨false,true,4⟩
  | .m8,(3,true) => some ⟨true,true,5⟩
  | .m8,(4,false) => some ⟨false,true,5⟩
  | .m8,(4,true) => none
  | .m8,(5,false) => some ⟨true,false,0⟩
  | .m8,(5,true) => some ⟨true,true,3⟩
  | .m9,(0,false) => some ⟨true,true,1⟩
  | .m9,(0,true) => some ⟨false,false,0⟩
  | .m9,(1,false) => some ⟨true,false,2⟩
  | .m9,(1,true) => some ⟨true,false,0⟩
  | .m9,(2,false) => some ⟨false,false,0⟩
  | .m9,(2,true) => some ⟨false,false,3⟩
  | .m9,(3,false) => some ⟨false,true,4⟩
  | .m9,(3,true) => some ⟨true,true,5⟩
  | .m9,(4,false) => some ⟨false,true,5⟩
  | .m9,(4,true) => none
  | .m9,(5,false) => some ⟨true,false,0⟩
  | .m9,(5,true) => some ⟨true,true,3⟩
  | .m11,(0,false) => some ⟨true,true,1⟩
  | .m11,(0,true) => some ⟨false,false,2⟩
  | .m11,(1,false) => some ⟨true,false,2⟩
  | .m11,(1,true) => some ⟨true,false,1⟩
  | .m11,(2,false) => some ⟨false,false,0⟩
  | .m11,(2,true) => some ⟨false,false,3⟩
  | .m11,(3,false) => some ⟨false,true,4⟩
  | .m11,(3,true) => some ⟨true,true,5⟩
  | .m11,(4,false) => some ⟨false,true,5⟩
  | .m11,(4,true) => none
  | .m11,(5,false) => some ⟨true,false,0⟩
  | .m11,(5,true) => some ⟨false,true,3⟩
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
end BB6.Agent13.Box33D18V22QuadRadix
