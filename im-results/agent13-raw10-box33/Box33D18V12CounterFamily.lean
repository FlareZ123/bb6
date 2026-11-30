import Box33SourceBridge

namespace BB6.Agent13.Box33D18V12CounterFamily
open C9Pair
open Box33BinaryCounter (zeros rep ones rep_add)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

inductive V where | ternaryD | ternaryC | quadB | quadA deriving DecidableEq, Repr

def width : V → Nat
  | .ternaryD | .ternaryC => 2
  | .quadB => 3
  | .quadA => 4

def radix : V → Nat
  | .ternaryD | .ternaryC => 3
  | .quadB | .quadA => 4

def isQuad : V → Bool
  | .quadB | .quadA => true
  | _ => false

def step (v : V) (c : Config) : Option Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (if isQuad v then left .D true c else right .F true c)
  | .B,false => some (left .C true c)
  | .B,true => some (if isQuad v then right .E true c else left .E false c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .D false c)
  | .E,false => some (right .C true c)
  | .E,true => some (if isQuad v then right .F true c else left (if v = .ternaryC then .C else .D) true c)
  | .F,false => some (right (if v = .quadB then .B else .A) true c)
  | .F,true => none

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
  match v with
  | .ternaryD | .ternaryC => pre [hi d,lo d] s
  | .quadB => pre [lo d,hi d,false] s
  | .quadA => pre [false,lo d,hi d,false] s

def atF (v : V) (k : Nat) (r : Stream) : Config := ⟨.F,ones (width v*k+1),false,r⟩
def root (s : Stream) : Config := ⟨.F,ones 1,false,s⟩
def blank : Config := ⟨.A,zeros,false,zeros⟩

theorem ones_add (m n : Nat) : ones (m+n) = rep true m (ones n) := by
  unfold ones; rw [rep_add]

theorem clearD (v : V) (n : Nat) (s : Stream) :
    run v (n+1) ⟨.D,ones n,true,s⟩ = some ⟨.D,zeros,false,rep false (n+1) s⟩ := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [show n+1+1 = (n+1)+1 by omega,run]
    simp only [step,left,Box33BinaryCounter.ones_succ,pop_push,push_zero,Option.bind_some]
    rw [ih,← show rep false 1 s = push false s by rfl,← rep_add false (n+1) 1 s]

theorem reset (v : V) (s : Stream) :
    run v (if isQuad v then 6 else 4) ⟨.D,zeros,false,pre [false,false] s⟩ = some (root s) := by
  cases v <;> simp [run,step,isQuad,left,right,root,ones,rep,pre,Box33BinaryCounter.zero_push]

theorem carry (v : V) (k : Nat) (s : Stream) :
    run v (width v) (atF v k (packet v (radix v-1) s)) = some (atF v (k+1) s) := by
  cases v <;> unfold atF <;> simp only [width,radix]
  · rw [show 2*(k+1)+1 = 2*k+1+2 by omega]; rfl
  · rw [show 2*(k+1)+1 = 2*k+1+2 by omega]; rfl
  · rw [show 3*(k+1)+1 = 3*k+1+3 by omega]; rfl
  · rw [show 4*(k+1)+1 = 4*k+1+4 by omega]; rfl

theorem enter_ternaryD0 (k : Nat) (s : Stream) :
    run .ternaryD 4 (atF .ternaryD k (packet .ternaryD 0 s)) =
      some ⟨.D,ones (2*k+1),true,pre [false,true] s⟩ := by rfl

theorem inc_ternaryD0 (k : Nat) (s : Stream) :
    run .ternaryD (2*k+10) (atF .ternaryD k (packet .ternaryD 0 s)) =
      some (root (rep false (2*k) (packet .ternaryD 1 s))) := by
  rw [show 2*k+10 = 4+(2*k+1+1)+4 by omega,run_add,run_add,enter_ternaryD0]
  simp only [Option.bind_some]
  rw [clearD .ternaryD (2*k+1) _]
  simp only [Option.bind_some]
  have hs : rep false (2*k+1+1) (pre [false,true] s) =
      pre [false,false] (rep false (2*k) (packet .ternaryD 1 s)) := by
    rw [show 2*k+1+1 = 2*k+2 by omega,rep_add]
    have h : rep false 2 (pre [false,true] s) = rep false 2 (packet .ternaryD 1 s) := by rfl
    rw [h,← rep_add,show 2*k+2 = 2+2*k by omega,rep_add]
    rfl
  rw [hs]
  exact reset .ternaryD _

theorem enter_ternaryD1 (k : Nat) (s : Stream) :
    run .ternaryD 4 (atF .ternaryD k (packet .ternaryD 1 s)) =
      some ⟨.D,ones (2*k+1),true,pre [true,false] s⟩ := by rfl

theorem inc_ternaryD1 (k : Nat) (s : Stream) :
    run .ternaryD (2*k+10) (atF .ternaryD k (packet .ternaryD 1 s)) =
      some (root (rep false (2*k) (packet .ternaryD 2 s))) := by
  rw [show 2*k+10 = 4+(2*k+1+1)+4 by omega,run_add,run_add,enter_ternaryD1]
  simp only [Option.bind_some]
  rw [clearD .ternaryD (2*k+1) _]
  simp only [Option.bind_some]
  have hs : rep false (2*k+1+1) (pre [true,false] s) =
      pre [false,false] (rep false (2*k) (packet .ternaryD 2 s)) := by
    rw [show 2*k+1+1 = 2*k+2 by omega,rep_add]
    have h : rep false 2 (pre [true,false] s) = rep false 2 (packet .ternaryD 2 s) := by rfl
    rw [h,← rep_add,show 2*k+2 = 2+2*k by omega,rep_add]
    rfl
  rw [hs]
  exact reset .ternaryD _

theorem enter_ternaryC0 (k : Nat) (s : Stream) :
    run .ternaryC 4 (atF .ternaryC k (packet .ternaryC 0 s)) =
      some ⟨.D,ones (2*k+1),true,pre [false,true] s⟩ := by rfl

theorem inc_ternaryC0 (k : Nat) (s : Stream) :
    run .ternaryC (2*k+10) (atF .ternaryC k (packet .ternaryC 0 s)) =
      some (root (rep false (2*k) (packet .ternaryC 1 s))) := by
  rw [show 2*k+10 = 4+(2*k+1+1)+4 by omega,run_add,run_add,enter_ternaryC0]
  simp only [Option.bind_some]
  rw [clearD .ternaryC (2*k+1) _]
  simp only [Option.bind_some]
  have hs : rep false (2*k+1+1) (pre [false,true] s) =
      pre [false,false] (rep false (2*k) (packet .ternaryC 1 s)) := by
    rw [show 2*k+1+1 = 2*k+2 by omega,rep_add]
    have h : rep false 2 (pre [false,true] s) = rep false 2 (packet .ternaryC 1 s) := by rfl
    rw [h,← rep_add,show 2*k+2 = 2+2*k by omega,rep_add]
    rfl
  rw [hs]
  exact reset .ternaryC _

theorem enter_ternaryC1 (k : Nat) (s : Stream) :
    run .ternaryC 5 (atF .ternaryC k (packet .ternaryC 1 s)) =
      some ⟨.D,ones (2*k+0),true,pre [false,true,false] s⟩ := by rfl

theorem inc_ternaryC1 (k : Nat) (s : Stream) :
    run .ternaryC (2*k+10) (atF .ternaryC k (packet .ternaryC 1 s)) =
      some (root (rep false (2*k) (packet .ternaryC 2 s))) := by
  rw [show 2*k+10 = 5+(2*k+0+1)+4 by omega,run_add,run_add,enter_ternaryC1]
  simp only [Option.bind_some]
  rw [clearD .ternaryC (2*k+0) _]
  simp only [Option.bind_some]
  have hs : rep false (2*k+0+1) (pre [false,true,false] s) =
      pre [false,false] (rep false (2*k) (packet .ternaryC 2 s)) := by
    rw [show 2*k+0+1 = 2*k+1 by omega,rep_add]
    have h : rep false 1 (pre [false,true,false] s) = rep false 2 (packet .ternaryC 2 s) := by rfl
    rw [h,← rep_add,show 2*k+2 = 2+2*k by omega,rep_add]
    rfl
  rw [hs]
  exact reset .ternaryC _

theorem enter_quadB0 (k : Nat) (s : Stream) :
    run .quadB 3 (atF .quadB k (packet .quadB 0 s)) =
      some ⟨.D,ones (3*k+0),true,pre [false,true,false,false] s⟩ := by rfl

theorem inc_quadB0 (k : Nat) (s : Stream) :
    run .quadB (3*k+10) (atF .quadB k (packet .quadB 0 s)) =
      some (root (rep false (3*k) (packet .quadB 1 s))) := by
  rw [show 3*k+10 = 3+(3*k+0+1)+6 by omega,run_add,run_add,enter_quadB0]
  simp only [Option.bind_some]
  rw [clearD .quadB (3*k+0) _]
  simp only [Option.bind_some]
  have hs : rep false (3*k+0+1) (pre [false,true,false,false] s) =
      pre [false,false] (rep false (3*k) (packet .quadB 1 s)) := by
    rw [show 3*k+0+1 = 3*k+1 by omega,rep_add]
    have h : rep false 1 (pre [false,true,false,false] s) = rep false 2 (packet .quadB 1 s) := by rfl
    rw [h,← rep_add,show 3*k+2 = 2+3*k by omega,rep_add]
    rfl
  rw [hs]
  exact reset .quadB _

theorem enter_quadB1 (k : Nat) (s : Stream) :
    run .quadB 5 (atF .quadB k (packet .quadB 1 s)) =
      some ⟨.D,ones (3*k+2),true,pre [true,false] s⟩ := by rfl

theorem inc_quadB1 (k : Nat) (s : Stream) :
    run .quadB (3*k+14) (atF .quadB k (packet .quadB 1 s)) =
      some (root (rep false (3*k) (packet .quadB 2 s))) := by
  rw [show 3*k+14 = 5+(3*k+2+1)+6 by omega,run_add,run_add,enter_quadB1]
  simp only [Option.bind_some]
  rw [clearD .quadB (3*k+2) _]
  simp only [Option.bind_some]
  have hs : rep false (3*k+2+1) (pre [true,false] s) =
      pre [false,false] (rep false (3*k) (packet .quadB 2 s)) := by
    rw [show 3*k+2+1 = 3*k+3 by omega,rep_add]
    have h : rep false 3 (pre [true,false] s) = rep false 2 (packet .quadB 2 s) := by rfl
    rw [h,← rep_add,show 3*k+2 = 2+3*k by omega,rep_add]
    rfl
  rw [hs]
  exact reset .quadB _

theorem enter_quadB2 (k : Nat) (s : Stream) :
    run .quadB 3 (atF .quadB k (packet .quadB 2 s)) =
      some ⟨.D,ones (3*k+0),true,pre [false,true,true,false] s⟩ := by rfl

theorem inc_quadB2 (k : Nat) (s : Stream) :
    run .quadB (3*k+10) (atF .quadB k (packet .quadB 2 s)) =
      some (root (rep false (3*k) (packet .quadB 3 s))) := by
  rw [show 3*k+10 = 3+(3*k+0+1)+6 by omega,run_add,run_add,enter_quadB2]
  simp only [Option.bind_some]
  rw [clearD .quadB (3*k+0) _]
  simp only [Option.bind_some]
  have hs : rep false (3*k+0+1) (pre [false,true,true,false] s) =
      pre [false,false] (rep false (3*k) (packet .quadB 3 s)) := by
    rw [show 3*k+0+1 = 3*k+1 by omega,rep_add]
    have h : rep false 1 (pre [false,true,true,false] s) = rep false 2 (packet .quadB 3 s) := by rfl
    rw [h,← rep_add,show 3*k+2 = 2+3*k by omega,rep_add]
    rfl
  rw [hs]
  exact reset .quadB _

theorem enter_quadA0 (k : Nat) (s : Stream) :
    run .quadA 4 (atF .quadA k (packet .quadA 0 s)) =
      some ⟨.D,ones (4*k+1),true,pre [false,true,false,false] s⟩ := by rfl

theorem inc_quadA0 (k : Nat) (s : Stream) :
    run .quadA (4*k+12) (atF .quadA k (packet .quadA 0 s)) =
      some (root (rep false (4*k) (packet .quadA 1 s))) := by
  rw [show 4*k+12 = 4+(4*k+1+1)+6 by omega,run_add,run_add,enter_quadA0]
  simp only [Option.bind_some]
  rw [clearD .quadA (4*k+1) _]
  simp only [Option.bind_some]
  have hs : rep false (4*k+1+1) (pre [false,true,false,false] s) =
      pre [false,false] (rep false (4*k) (packet .quadA 1 s)) := by
    rw [show 4*k+1+1 = 4*k+2 by omega,rep_add]
    have h : rep false 2 (pre [false,true,false,false] s) = rep false 2 (packet .quadA 1 s) := by rfl
    rw [h,← rep_add,show 4*k+2 = 2+4*k by omega,rep_add]
    rfl
  rw [hs]
  exact reset .quadA _

theorem enter_quadA1 (k : Nat) (s : Stream) :
    run .quadA 6 (atF .quadA k (packet .quadA 1 s)) =
      some ⟨.D,ones (4*k+3),true,pre [true,false] s⟩ := by rfl

theorem inc_quadA1 (k : Nat) (s : Stream) :
    run .quadA (4*k+16) (atF .quadA k (packet .quadA 1 s)) =
      some (root (rep false (4*k) (packet .quadA 2 s))) := by
  rw [show 4*k+16 = 6+(4*k+3+1)+6 by omega,run_add,run_add,enter_quadA1]
  simp only [Option.bind_some]
  rw [clearD .quadA (4*k+3) _]
  simp only [Option.bind_some]
  have hs : rep false (4*k+3+1) (pre [true,false] s) =
      pre [false,false] (rep false (4*k) (packet .quadA 2 s)) := by
    rw [show 4*k+3+1 = 4*k+4 by omega,rep_add]
    have h : rep false 4 (pre [true,false] s) = rep false 2 (packet .quadA 2 s) := by rfl
    rw [h,← rep_add,show 4*k+2 = 2+4*k by omega,rep_add]
    rfl
  rw [hs]
  exact reset .quadA _

theorem enter_quadA2 (k : Nat) (s : Stream) :
    run .quadA 4 (atF .quadA k (packet .quadA 2 s)) =
      some ⟨.D,ones (4*k+1),true,pre [false,true,true,false] s⟩ := by rfl

theorem inc_quadA2 (k : Nat) (s : Stream) :
    run .quadA (4*k+12) (atF .quadA k (packet .quadA 2 s)) =
      some (root (rep false (4*k) (packet .quadA 3 s))) := by
  rw [show 4*k+12 = 4+(4*k+1+1)+6 by omega,run_add,run_add,enter_quadA2]
  simp only [Option.bind_some]
  rw [clearD .quadA (4*k+1) _]
  simp only [Option.bind_some]
  have hs : rep false (4*k+1+1) (pre [false,true,true,false] s) =
      pre [false,false] (rep false (4*k) (packet .quadA 3 s)) := by
    rw [show 4*k+1+1 = 4*k+2 by omega,rep_add]
    have h : rep false 2 (pre [false,true,true,false] s) = rep false 2 (packet .quadA 3 s) := by rfl
    rw [h,← rep_add,show 4*k+2 = 2+4*k by omega,rep_add]
    rfl
  rw [hs]
  exact reset .quadA _

def encode (v : V) : List Nat → Stream
  | [] => zeros
  | d::ds => packet v d (encode v ds)

theorem packet_zero (v : V) (s : Stream) : packet v 0 s = rep false (width v) s := by
  cases v <;> rfl

theorem encode_prefix (v : V) (k : Nat) (ds : List Nat) :
    encode v (List.replicate k 0 ++ ds) = rep false (width v*k) (encode v ds) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,encode,packet_zero,ih,← rep_add,Nat.mul_succ,Nat.add_comm (width v*k)]

theorem inc (v : V) (k d : Nat) (s : Stream) (hd : d+1 < radix v) :
    ∃ n, 0 < n ∧ run v n (atF v k (packet v d s)) =
      some (root (rep false (width v*k) (packet v (d+1) s))) := by
  cases v with
  | ternaryD =>
    have h : d=0 ∨ d=1 := by simp [radix] at hd; omega
    rcases h with rfl|rfl
    · exact ⟨2*k+10,by omega,inc_ternaryD0 k s⟩
    · exact ⟨2*k+10,by omega,inc_ternaryD1 k s⟩
  | ternaryC =>
    have h : d=0 ∨ d=1 := by simp [radix] at hd; omega
    rcases h with rfl|rfl
    · exact ⟨2*k+10,by omega,inc_ternaryC0 k s⟩
    · exact ⟨2*k+10,by omega,inc_ternaryC1 k s⟩
  | quadB =>
    have h : d=0 ∨ d=1 ∨ d=2 := by simp [radix] at hd; omega
    rcases h with rfl|rfl|rfl
    · exact ⟨3*k+10,by omega,inc_quadB0 k s⟩
    · exact ⟨3*k+14,by omega,inc_quadB1 k s⟩
    · exact ⟨3*k+10,by omega,inc_quadB2 k s⟩
  | quadA =>
    have h : d=0 ∨ d=1 ∨ d=2 := by simp [radix] at hd; omega
    rcases h with rfl|rfl|rfl
    · exact ⟨4*k+12,by omega,inc_quadA0 k s⟩
    · exact ⟨4*k+16,by omega,inc_quadA1 k s⟩
    · exact ⟨4*k+12,by omega,inc_quadA2 k s⟩

def valid (v : V) (ds : List Nat) : Prop := ∀ d ∈ ds, d < radix v

theorem radix_pos (v : V) : 1 < radix v := by cases v <;> decide

theorem width_pos (v : V) : 0 < width v := by cases v <;> decide

theorem valid_prefix (v : V) (k d : Nat) (ds : List Nat) (hd : d < radix v)
    (hv : valid v ds) : valid v (List.replicate k 0 ++ d::ds) := by
  intro x hx
  simp only [List.mem_append,List.mem_cons] at hx
  rcases hx with hx|rfl|hx
  · have h : x=0 := List.eq_of_mem_replicate hx
    subst x; have := radix_pos v; omega
  · exact hd
  · exact hv x hx

theorem atF_zero (v : V) (k : Nat) : atF v k (encode v [0]) = atF v k (encode v []) := by
  cases v <;> simp [encode,packet,lo,hi,pre,Box33BinaryCounter.zero_push]

theorem walk (v : V) (ds : List Nat) (k : Nat) (hv : valid v ds) :
    ∃ n es, 0 < n ∧ valid v es ∧ run v n (atF v k (encode v ds)) = some (root (encode v es)) := by
  induction ds generalizing k with
  | nil =>
    obtain ⟨n,hn,hr⟩ := inc v k 0 zeros (by simpa using radix_pos v)
    refine ⟨n,List.replicate k 0 ++ [1],hn,valid_prefix v k 1 [] (radix_pos v) (by simp [valid]),?_⟩
    rw [← atF_zero v k,encode_prefix]
    exact hr
  | cons d ds ih =>
    have hd : d < radix v := hv d (by simp)
    have ht : valid v ds := fun x hx => hv x (by simp [hx])
    by_cases h : d+1 < radix v
    · obtain ⟨n,hn,hr⟩ := inc v k d (encode v ds) h
      exact ⟨n, List.replicate k 0 ++ (d+1)::ds,hn,valid_prefix v k (d+1) ds h ht,
        by rw [encode,encode_prefix]; exact hr⟩
    · have he : d = radix v-1 := by omega
      subst d
      obtain ⟨n,es,hn,he,hr⟩ := ih (k+1) ht
      refine ⟨width v+n,es,by omega,he,?_⟩
      rw [run_add,encode,carry,Option.bind_some,hr]

theorem entry (v : V) : run v (if isQuad v then 13 else 11) blank = some (root zeros) := by
  cases v <;> simp [run,step,isQuad,blank,root,ones,rep,right,left,Box33BinaryCounter.zero_push]

theorem never_root (v : V) (n : Nat) (ds : List Nat) (hv : valid v ds) :
    run v n (root (encode v ds)) ≠ none := by
  induction n using Nat.strongRecOn generalizing ds with
  | ind n ih =>
    obtain ⟨k,es,hk,he,hr⟩ := walk v ds 0 hv
    have hr' : run v k (root (encode v ds)) = some (root (encode v es)) := by simpa [atF,root] using hr
    intro hn
    by_cases hlt : n < k
    · have h := run_add v n (k-n) (root (encode v ds))
      rw [show n+(k-n)=k by omega,hr',hn] at h
      contradiction
    · have h := run_add v k (n-k) (root (encode v ds))
      rw [show k+(n-k)=n by omega,hn,hr'] at h
      exact ih (n-k) (by omega) es he h.symm

theorem never_blank (v : V) (n : Nat) : run v n blank ≠ none := by
  let k := if isQuad v then 13 else 11
  have hr : run v k blank = some (root zeros) := entry v
  intro hn
  by_cases hlt : n < k
  · have h := run_add v n (k-n) blank
    rw [show n+(k-n)=k by omega,hr,hn] at h
    contradiction
  · have h := run_add v k (n-k) blank
    rw [show k+(n-k)=n by omega,hn,hr] at h
    exact never_root v _ [] (by simp [valid]) h.symm

open BB6Coverage

def table (v : V) : Machine := fun s => match s with
  | (0,false) => some ⟨true,true,1⟩
  | (0,true) => if isQuad v then some ⟨true,false,3⟩ else some ⟨true,true,5⟩
  | (1,false) => some ⟨true,false,2⟩
  | (1,true) => if isQuad v then some ⟨true,true,4⟩ else some ⟨false,false,4⟩
  | (2,false) => some ⟨false,false,0⟩
  | (2,true) => some ⟨false,false,3⟩
  | (3,false) => some ⟨false,true,4⟩
  | (3,true) => some ⟨false,false,3⟩
  | (4,false) => some ⟨true,true,2⟩
  | (4,true) => if isQuad v then some ⟨true,true,5⟩ else some ⟨true,false,if v = .ternaryC then 2 else 3⟩
  | (5,false) => some ⟨true,true,if v = .quadB then 1 else 0⟩
  | (5,true) => none
  | _ => none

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
end BB6.Agent13.Box33D18V12CounterFamily
