import Box33SourceBridge

namespace BB6.Agent13.Box33D18V22Counter
open C9Pair
open Box33BinaryCounter (zeros rep ones rep_add)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

inductive V where | m14 | m16 | m17 | m18 | m19 deriving DecidableEq, Repr

def step (v : V) (c : Config) : Option Config :=
  match v,c.q,c.a with
  | .m14,.A,false | .m16,.A,false | .m17,.A,false | .m18,.A,false | .m19,.A,false => some (right .B true c)
  | .m16,.A,true | .m17,.A,true | .m18,.A,true | .m19,.A,true => none
  | .m14,.A,true => some (right .D true c)
  | .m14,.B,false | .m16,.B,false | .m17,.B,false | .m18,.B,false | .m19,.B,false => some (left .C true c)
  | .m14,.B,true => none
  | .m16,.B,true | .m17,.B,true | .m18,.B,true | .m19,.B,true => some (right .F true c)
  | .m14,.C,false | .m16,.C,false | .m17,.C,false | .m18,.C,false | .m19,.C,false => some (left .A false c)
  | .m14,.C,true | .m16,.C,true | .m17,.C,true | .m18,.C,true | .m19,.C,true => some (left .D false c)
  | .m14,.D,false | .m16,.D,false | .m17,.D,false | .m18,.D,false | .m19,.D,false => some (right .E false c)
  | .m18,.D,true | .m19,.D,true => some (left .E false c)
  | .m16,.D,true | .m17,.D,true => some (left .E true c)
  | .m14,.D,true => some (right .F true c)
  | .m14,.E,false | .m16,.E,false | .m17,.E,false | .m18,.E,false | .m19,.E,false => some (right .F false c)
  | .m19,.E,true => some (left .C false c)
  | .m16,.E,true | .m17,.E,true => some (right .C true c)
  | .m14,.E,true | .m18,.E,true => some (left .E false c)
  | .m17,.F,false => some (left .C true c)
  | .m16,.F,false => some (left .D true c)
  | .m14,.F,false | .m18,.F,false | .m19,.F,false => some (left .E true c)
  | .m14,.F,true | .m16,.F,true | .m17,.F,true | .m18,.F,true | .m19,.F,true => some (right .A true c)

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
  if v = .m14 then pre [lo d,lo d,hi d] s else pre [false,lo d,hi d] s

def root (v : V) (b : Bool) (s : Stream) : Config :=
  ⟨.E,zeros,false,push (if v = .m16 || v = .m17 then true else b) s⟩
def phase (_v : V) (k : Nat) (s : Stream) : Config := ⟨.A,ones (3*k+1),s 0,pop s⟩
def blank : Config := ⟨.A,zeros,false,zeros⟩

theorem enter (v : V) (s : Stream) : run v 2 (root v true s) = some (phase v 0 s) := by
  cases v <;> simp [run,step,root,phase,right,left,ones,rep,Box33BinaryCounter.zero_push]

theorem carry (v : V) (k : Nat) (s : Stream) : run v 3 (phase v k (packet v 3 s)) = some (phase v (k+1) s) := by
  unfold phase
  rw [show 3*(k+1)+1 = 3*k+1+3 by omega]
  cases v <;> rfl

theorem toggle (v : V) (s : Stream) : ∃ n, 0 < n ∧ run v n (root v false s) = some (root v true s) ∨ v = .m16 ∨ v = .m17 := by
  cases v
  · exact ⟨2,Or.inl ⟨by decide,rfl⟩⟩
  · exact ⟨0,Or.inr (Or.inl rfl)⟩
  · exact ⟨0,Or.inr (Or.inr rfl)⟩
  · exact ⟨2,Or.inl ⟨by decide,rfl⟩⟩
  · exact ⟨2,Or.inl ⟨by decide,rfl⟩⟩

theorem clear16 (n : Nat) (s : Stream) : run .m16 (3*n+1) ⟨.D,ones n,true,s⟩ = some (root .m16 true (rep false n s)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [show 3*(n+1)+1 = 3+(3*n+1) by omega,run_add]
    have h : run .m16 3 ⟨.D,ones (n+1),true,s⟩ = some ⟨.D,ones n,true,push false s⟩ := by rfl
    rw [h,Option.bind_some,ih,← show rep false 1 s = push false s by rfl,← rep_add false n 1 s]

theorem clear17 (n : Nat) (s : Stream) : run .m17 (3*n+1) ⟨.D,ones n,true,s⟩ = some (root .m17 true (rep false n s)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [show 3*(n+1)+1 = 3+(3*n+1) by omega,run_add]
    have h : run .m17 3 ⟨.D,ones (n+1),true,s⟩ = some ⟨.D,ones n,true,push false s⟩ := by rfl
    rw [h,Option.bind_some,ih,← show rep false 1 s = push false s by rfl,← rep_add false n 1 s]

theorem clear14 (n : Nat) (s : Stream) : run .m14 (n+1) ⟨.E,ones n,true,s⟩ = some ⟨.E,zeros,false,rep false (n+1) s⟩ := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [show n+1+1 = (n+1)+1 by omega,run]
    have hs : step .m14 ⟨.E,ones (n+1),true,s⟩ = some ⟨.E,ones n,true,push false s⟩ := by rfl
    rw [hs,Option.bind_some,ih,← show rep false 1 s = push false s by rfl,← rep_add false (n+1) 1 s]

theorem clear18 (n : Nat) (s : Stream) : run .m18 (n+1) ⟨.E,ones n,true,s⟩ = some ⟨.E,zeros,false,rep false (n+1) s⟩ := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [show n+1+1 = (n+1)+1 by omega,run]
    have hs : step .m18 ⟨.E,ones (n+1),true,s⟩ = some ⟨.E,ones n,true,push false s⟩ := by rfl
    rw [hs,Option.bind_some,ih,← show rep false 1 s = push false s by rfl,← rep_add false (n+1) 1 s]

theorem clearD18 (n : Nat) (s : Stream) : run .m18 (n+1) ⟨.D,ones n,true,s⟩ = some (root .m18 false (rep false n s)) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [show n+1+1 = 1+(n+1) by omega,run_add]
    have h : run .m18 1 ⟨.D,ones (n+1),true,s⟩ = some ⟨.E,ones n,true,push false s⟩ := by rfl
    rw [h,Option.bind_some,clear18,← show rep false 1 s = push false s by rfl,← rep_add false (n+1) 1 s,show n+1+1 = 1+(n+1) by omega,rep_add]
    rfl

theorem clear19 (k : Nat) (s : Stream) : run .m19 (3*k+1) ⟨.D,ones (3*k),true,s⟩ = some (root .m19 false (rep false (3*k) s)) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [show 3*(k+1)+1 = 3+(3*k+1) by omega,run_add]
    have h : run .m19 3 ⟨.D,ones (3*(k+1)),true,s⟩ = some ⟨.D,ones (3*k),true,rep false 3 s⟩ := by
      rw [show 3*(k+1) = 3*k+3 by omega]
      rfl
    rw [h,Option.bind_some,ih,← rep_add false (3*k) 3 s]
    rfl

theorem pre14_0 (k : Nat) (s : Stream) : run .m14 5 (phase .m14 k (packet .m14 0 s)) = some ⟨.E,ones (3*k+0),true,pre [true,true,false] s⟩ := by rfl

theorem pre14_1 (k : Nat) (s : Stream) : run .m14 3 (phase .m14 k (packet .m14 1 s)) = some ⟨.E,ones (3*k+2),true,pre [true] s⟩ := by rfl

theorem pre14_2 (k : Nat) (s : Stream) : run .m14 5 (phase .m14 k (packet .m14 2 s)) = some ⟨.E,ones (3*k+0),true,pre [true,true,true] s⟩ := by rfl

theorem pre16_0 (k : Nat) (s : Stream) : run .m16 3 (phase .m16 k (packet .m16 0 s)) = some ⟨.D,ones (3*k+0),true,pre [false,true,false] s⟩ := by rfl

theorem pre16_1 (k : Nat) (s : Stream) : run .m16 3 (phase .m16 k (packet .m16 1 s)) = some ⟨.D,ones (3*k+2),true,pre [true] s⟩ := by rfl

theorem pre16_2 (k : Nat) (s : Stream) : run .m16 3 (phase .m16 k (packet .m16 2 s)) = some ⟨.D,ones (3*k+0),true,pre [false,true,true] s⟩ := by rfl

theorem pre17_0 (k : Nat) (s : Stream) : run .m17 3 (phase .m17 k (packet .m17 0 s)) = some ⟨.D,ones (3*k+0),true,pre [false,true,false] s⟩ := by rfl

theorem pre17_1 (k : Nat) (s : Stream) : run .m17 4 (phase .m17 k (packet .m17 1 s)) = some ⟨.D,ones (3*k+1),true,pre [false,true] s⟩ := by rfl

theorem pre17_2 (k : Nat) (s : Stream) : run .m17 3 (phase .m17 k (packet .m17 2 s)) = some ⟨.D,ones (3*k+0),true,pre [false,true,true] s⟩ := by rfl

theorem pre18_0 (k : Nat) (s : Stream) : run .m18 3 (phase .m18 k (packet .m18 0 s)) = some ⟨.D,ones (3*k+0),true,pre [false,true,false] s⟩ := by rfl

theorem pre18_1 (k : Nat) (s : Stream) : run .m18 3 (phase .m18 k (packet .m18 1 s)) = some ⟨.E,ones (3*k+2),true,pre [true] s⟩ := by rfl

theorem pre18_2 (k : Nat) (s : Stream) : run .m18 3 (phase .m18 k (packet .m18 2 s)) = some ⟨.D,ones (3*k+0),true,pre [false,true,true] s⟩ := by rfl

theorem pre19_0 (k : Nat) (s : Stream) : run .m19 3 (phase .m19 k (packet .m19 0 s)) = some ⟨.D,ones (3*k+0),true,pre [false,true,false] s⟩ := by rfl

theorem pre19_1 (k : Nat) (s : Stream) : run .m19 5 (phase .m19 k (packet .m19 1 s)) = some ⟨.D,ones (3*k+0),true,pre [false,false,true] s⟩ := by rfl

theorem pre19_2 (k : Nat) (s : Stream) : run .m19 3 (phase .m19 k (packet .m19 2 s)) = some ⟨.D,ones (3*k+0),true,pre [false,true,true] s⟩ := by rfl

theorem inc (v : V) (k d : Nat) (s : Stream) (hd : d < 3) :
    ∃ n, 0 < n ∧ run v n (phase v k (packet v d s)) = some (root v false (rep false (3*k) (packet v (d+1) s))) := by
  have h : d=0 ∨ d=1 ∨ d=2 := by omega
  rcases h with rfl|rfl|rfl
  · cases v with
    | m14 =>
      refine ⟨5+(3*k+0+1),by omega,?_⟩
      rw [run_add,pre14_0,Option.bind_some]
      simp only [Nat.add_zero]
      rw [clear14,show 3*k+0+1 = 1+3*k+0 by omega,rep_add,rep_add]
      rfl
    | m16 =>
      refine ⟨3+(3*(3*k+0)+1),by omega,?_⟩
      rw [run_add,pre16_0,Option.bind_some]
      rw [clear16]
      rfl
    | m17 =>
      refine ⟨3+(3*(3*k+0)+1),by omega,?_⟩
      rw [run_add,pre17_0,Option.bind_some]
      rw [clear17]
      rfl
    | m18 =>
      refine ⟨3+(3*k+0+1),by omega,?_⟩
      rw [run_add,pre18_0,Option.bind_some]
      simp only [Nat.add_zero]
      rw [clearD18]
      rfl
    | m19 =>
      refine ⟨3+(3*k+0+1),by omega,?_⟩
      rw [run_add,pre19_0,Option.bind_some]
      rw [show 3*k+0 = 3*k by omega,clear19]
      rfl
  · cases v with
    | m14 =>
      refine ⟨3+(3*k+2+1),by omega,?_⟩
      rw [run_add,pre14_1,Option.bind_some]
      rw [clear14,show 3*k+2+1 = 1+3*k+2 by omega,rep_add,rep_add]
      rfl
    | m16 =>
      refine ⟨3+(3*(3*k+2)+1),by omega,?_⟩
      rw [run_add,pre16_1,Option.bind_some]
      rw [clear16,rep_add]
      rfl
    | m17 =>
      refine ⟨4+(3*(3*k+1)+1),by omega,?_⟩
      rw [run_add,pre17_1,Option.bind_some]
      rw [clear17,rep_add]
      rfl
    | m18 =>
      refine ⟨3+(3*k+2+1),by omega,?_⟩
      rw [run_add,pre18_1,Option.bind_some]
      rw [clear18,show 3*k+2+1 = 1+3*k+2 by omega,rep_add,rep_add]
      rfl
    | m19 =>
      refine ⟨5+(3*k+0+1),by omega,?_⟩
      rw [run_add,pre19_1,Option.bind_some]
      rw [show 3*k+0 = 3*k by omega,clear19]
      rfl
  · cases v with
    | m14 =>
      refine ⟨5+(3*k+0+1),by omega,?_⟩
      rw [run_add,pre14_2,Option.bind_some]
      simp only [Nat.add_zero]
      rw [clear14,show 3*k+0+1 = 1+3*k+0 by omega,rep_add,rep_add]
      rfl
    | m16 =>
      refine ⟨3+(3*(3*k+0)+1),by omega,?_⟩
      rw [run_add,pre16_2,Option.bind_some]
      rw [clear16]
      rfl
    | m17 =>
      refine ⟨3+(3*(3*k+0)+1),by omega,?_⟩
      rw [run_add,pre17_2,Option.bind_some]
      rw [clear17]
      rfl
    | m18 =>
      refine ⟨3+(3*k+0+1),by omega,?_⟩
      rw [run_add,pre18_2,Option.bind_some]
      simp only [Nat.add_zero]
      rw [clearD18]
      rfl
    | m19 =>
      refine ⟨3+(3*k+0+1),by omega,?_⟩
      rw [run_add,pre19_2,Option.bind_some]
      rw [show 3*k+0 = 3*k by omega,clear19]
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
  have h : b = true ∨ v = .m16 ∨ v = .m17 ∨ (b = false ∧ v ≠ .m16 ∧ v ≠ .m17) := by
    cases b <;> cases v <;> simp
  rcases h with rfl|rfl|rfl|⟨rfl,h16,h17⟩
  · obtain ⟨n,es,hn,he,hr⟩ := walk v ds 0 hv
    refine ⟨2+n,false,es,by omega,he,?_⟩
    rw [run_add,enter,Option.bind_some,hr]
  · obtain ⟨n,es,hn,he,hr⟩ := walk .m16 ds 0 hv
    refine ⟨2+n,false,es,by omega,he,?_⟩
    change run .m16 (2+n) (root .m16 true (encode .m16 ds)) = _
    rw [run_add,enter,Option.bind_some,hr]
  · obtain ⟨n,es,hn,he,hr⟩ := walk .m17 ds 0 hv
    refine ⟨2+n,false,es,by omega,he,?_⟩
    change run .m17 (2+n) (root .m17 true (encode .m17 ds)) = _
    rw [run_add,enter,Option.bind_some,hr]
  · obtain ⟨n,hn⟩ := toggle v (encode v ds)
    rcases hn with ⟨hp,hr⟩|h|h
    · exact ⟨n,true,ds,hp,hv,hr⟩
    · contradiction
    · contradiction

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

def entryCost (_v : V) : Nat := 4

theorem entry (v : V) : run v (entryCost v) blank = some (root v true (encode v [])) := by
  cases v <;> simp [run,step,blank,entryCost,root,encode,pre,right,left]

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
  | .m14,(0,false) | .m16,(0,false) | .m17,(0,false) | .m18,(0,false) | .m19,(0,false) => some ⟨true,true,1⟩
  | .m16,(0,true) | .m17,(0,true) | .m18,(0,true) | .m19,(0,true) => none
  | .m14,(0,true) => some ⟨true,true,3⟩
  | .m14,(1,false) | .m16,(1,false) | .m17,(1,false) | .m18,(1,false) | .m19,(1,false) => some ⟨true,false,2⟩
  | .m14,(1,true) => none
  | .m16,(1,true) | .m17,(1,true) | .m18,(1,true) | .m19,(1,true) => some ⟨true,true,5⟩
  | .m14,(2,false) | .m16,(2,false) | .m17,(2,false) | .m18,(2,false) | .m19,(2,false) => some ⟨false,false,0⟩
  | .m14,(2,true) | .m16,(2,true) | .m17,(2,true) | .m18,(2,true) | .m19,(2,true) => some ⟨false,false,3⟩
  | .m14,(3,false) | .m16,(3,false) | .m17,(3,false) | .m18,(3,false) | .m19,(3,false) => some ⟨false,true,4⟩
  | .m18,(3,true) | .m19,(3,true) => some ⟨false,false,4⟩
  | .m16,(3,true) | .m17,(3,true) => some ⟨true,false,4⟩
  | .m14,(3,true) => some ⟨true,true,5⟩
  | .m14,(4,false) | .m16,(4,false) | .m17,(4,false) | .m18,(4,false) | .m19,(4,false) => some ⟨false,true,5⟩
  | .m19,(4,true) => some ⟨false,false,2⟩
  | .m16,(4,true) | .m17,(4,true) => some ⟨true,true,2⟩
  | .m14,(4,true) | .m18,(4,true) => some ⟨false,false,4⟩
  | .m17,(5,false) => some ⟨true,false,2⟩
  | .m16,(5,false) => some ⟨true,false,3⟩
  | .m14,(5,false) | .m18,(5,false) | .m19,(5,false) => some ⟨true,false,4⟩
  | .m14,(5,true) | .m16,(5,true) | .m17,(5,true) | .m18,(5,true) | .m19,(5,true) => some ⟨true,true,0⟩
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
end BB6.Agent13.Box33D18V22Counter
