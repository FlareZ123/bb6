import Box33SourceBridge

namespace BB6.Agent13.Box33D18V12QuadCounter
open BB6Coverage C9Pair
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev zeros := Box33BinaryCounter.zeros
abbrev rep := Box33BinaryCounter.rep
abbrev ones (n : Nat) := rep true n zeros
@[simp] theorem rep_zero (b : Bool) (s : Stream) : rep b 0 s = s := rfl
@[simp] theorem rep_succ (b : Bool) (n : Nat) (s : Stream) : rep b (n+1) s = push b (rep b n s) := rfl
@[simp] theorem rep_add (b : Bool) (m n : Nat) (s : Stream) :
    rep b (m+n) s = rep b m (rep b n s) := Box33BinaryCounter.rep_add b m n s

theorem rep_push (b : Bool) (n : Nat) (s : Stream) :
    rep b n (push b s) = push b (rep b n s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep_succ,ih]

def step (variant : Bool) (c : C9Pair.Config) : Option C9Pair.Config :=
  match c.q, c.a with
  | .A, false => some (right .B true c)
  | .A, true => some (right .A true c)
  | .B, false => some (left .C true c)
  | .B, true => some (right .F true c)
  | .C, false => some (left .A false c)
  | .C, true => some (left .D false c)
  | .D, false => some (right .E false c)
  | .D, true => some (left .D false c)
  | .E, false => some (right .C true c)
  | .E, true => none
  | .F, false => some (left (if variant then .D else .C) true c)
  | .F, true => some (right .E true c)

def run (b : Bool) : Nat → C9Pair.Config → Option C9Pair.Config
  | 0,c => some c
  | n+1,c => (step b c).bind (run b n)

theorem run_add (b : Bool) (m n : Nat) (c : C9Pair.Config) :
    run b (m+n) c = (run b m c).bind (run b n) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add,run,run]
    cases h : step b c <;> simp [ih]

inductive Digit where | zero | one | two | three deriving DecidableEq, Repr

def packet (a b : Bool) (s : Stream) : Stream := push false (push a (push b (push false s)))
def encode : List Digit → Stream
  | [] => zeros
  | .zero::ds => packet false false (encode ds)
  | .one::ds => packet true false (encode ds)
  | .two::ds => packet false true (encode ds)
  | .three::ds => packet true true (encode ds)

@[simp] theorem encode_head (ds : List Digit) : encode ds 0 = false := by
  cases ds with
  | nil => rfl
  | cons d ds => cases d <;> rfl

theorem encode_prefix (k : Nat) (ds : List Digit) :
    encode (List.replicate k .zero ++ ds) = rep false (4*k) (encode ds) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,encode,ih,show 4*(k+1)=4+4*k by omega,rep_add]
    rfl

def atDigit (k : Nat) (ds : List Digit) : C9Pair.Config := ⟨.A,ones (4*k),true,encode ds⟩
abbrev root := atDigit 0

-- Erase a unary carry prefix and recreate the fixed leftmost marker.
theorem clearD (b : Bool) (n : Nat) (s : Stream) :
    run b (n+4) ⟨.D,ones n,true,push false s⟩ =
      some ⟨.A,zeros,true,rep false n (push false s)⟩ := by
  induction n generalizing s with
  | zero => simp [run,step,left,right,Box33BinaryCounter.zero_push,Box33BinaryCounter.zero_pop]
  | succ n ih =>
    rw [show n+1+4=(n+4)+1 by omega,run]
    simp only [step,left,rep_succ,pop_push,push_zero,Option.bind_some]
    rw [ih]
    rw [rep_push]

theorem enter0 (b : Bool) (k : Nat) (s : Stream) (d : Bool) :
    run b 4 ⟨.A,ones (4*k),true,packet false d s⟩ =
      some ⟨.D,ones (4*k),true,packet true d s⟩ := rfl

theorem enter1 (b : Bool) (k : Nat) (s : Stream) :
    run b 6 ⟨.A,ones (4*k),true,packet true false s⟩ =
      some ⟨.D,ones (4*k),true,packet false true s⟩ := by cases b <;> rfl

theorem carry (b : Bool) (k : Nat) (ds : List Digit) :
    run b 6 (atDigit k (.three::ds)) = some (atDigit (k+1) ds) := by
  have hr : push false (pop (encode ds)) = encode ds := by
    rw [← encode_head ds,push_pop]
  unfold atDigit
  rw [show 4*(k+1)=4+4*k by omega]
  simp only [encode,packet,run,step,right,left,push_zero,pop_push,Option.bind_some,
    encode_head,rep_add]
  rw [hr]
  rfl

theorem stop0 (b : Bool) (k : Nat) (ds : List Digit) :
    run b (4+(4*k+4)) (atDigit k (.zero::ds)) =
      some (root (List.replicate k .zero ++ .one::ds)) := by
  rw [run_add,atDigit,encode,enter0,Option.bind_some]
  unfold packet
  rw [clearD]
  simp [root,atDigit,encode_prefix,encode,packet]

theorem stop2 (b : Bool) (k : Nat) (ds : List Digit) :
    run b (4+(4*k+4)) (atDigit k (.two::ds)) =
      some (root (List.replicate k .zero ++ .three::ds)) := by
  rw [run_add,atDigit,encode,enter0,Option.bind_some]
  unfold packet
  rw [clearD]
  simp [root,atDigit,encode_prefix,encode,packet]

theorem stop1 (b : Bool) (k : Nat) (ds : List Digit) :
    run b (6+(4*k+4)) (atDigit k (.one::ds)) =
      some (root (List.replicate k .zero ++ .two::ds)) := by
  rw [run_add,atDigit,encode,enter1,Option.bind_some]
  unfold packet
  rw [clearD]
  simp [root,atDigit,encode_prefix,encode,packet]

theorem walk (b : Bool) (ds : List Digit) (k : Nat) :
    ∃ n ds', 0 < n ∧ run b n (atDigit k ds) = some (root ds') := by
  induction ds generalizing k with
  | nil =>
    refine ⟨4+(4*k+4),List.replicate k .zero ++ [.one],by omega,?_⟩
    have h : atDigit k [.zero] = atDigit k [] := by simp [atDigit,encode,packet,Box33BinaryCounter.zero_push]
    rw [← h]
    exact stop0 b k []
  | cons d ds ih =>
    cases d with
    | zero => exact ⟨4+(4*k+4),_,by omega,stop0 b k ds⟩
    | one => exact ⟨6+(4*k+4),_,by omega,stop1 b k ds⟩
    | two => exact ⟨4+(4*k+4),_,by omega,stop2 b k ds⟩
    | three =>
      obtain ⟨n,ds',hn,hr⟩ := ih (k+1)
      exact ⟨6+n,ds',by omega,by rw [run_add,carry,Option.bind_some,hr]⟩

theorem never_root (b : Bool) (n : Nat) (ds : List Digit) : run b n (root ds) ≠ none := by
  induction n using Nat.strongRecOn generalizing ds with
  | ind n ih =>
    intro h
    obtain ⟨k,ds',hk,hr⟩ := walk b ds 0
    by_cases hnk : n ≤ k
    · rw [show k=n+(k-n) by omega,run_add,h] at hr
      contradiction
    · rw [show n=k+(n-k) by omega,run_add,hr,Option.bind_some] at h
      exact ih (n-k) (by omega) ds' h

def blank : C9Pair.Config := ⟨.A,zeros,false,zeros⟩
theorem entry (b : Bool) : run b 10 blank = some (root []) := by cases b <;> simp [blank,root,atDigit,encode,run,step,right,left,Box33BinaryCounter.zero_push,Box33BinaryCounter.zero_pop]

theorem never_blank (b : Bool) (n : Nat) : run b n blank ≠ none := by
  intro h
  by_cases hn : n ≤ 10
  · have he := entry b
    rw [show 10=n+(10-n) by omega,run_add,h] at he
    contradiction
  · rw [show n=10+(n-10) by omega,run_add,entry,Option.bind_some] at h
    exact never_root b (n-10) [] h

-- Exact source tables differ only at F0: 1LC versus 1LD.
def table (b : Bool) : Machine := fun s => match s with
  | (0,false) => some ⟨true,true,1⟩
  | (0,true) => some ⟨true,true,0⟩
  | (1,false) => some ⟨true,false,2⟩
  | (1,true) => some ⟨true,true,5⟩
  | (2,false) => some ⟨false,false,0⟩
  | (2,true) => some ⟨false,false,3⟩
  | (3,false) => some ⟨false,true,4⟩
  | (3,true) => some ⟨false,false,3⟩
  | (4,false) => some ⟨true,true,2⟩
  | (4,true) => none
  | (5,false) => some ⟨true,false,if b then 3 else 2⟩
  | (5,true) => some ⟨true,true,4⟩
  | _ => none

def partialTable (b : Bool) : PartialMachine := fun s => some (table b s)
abbrev project := Box33Source.project false

theorem project_step (b : Bool) (z : BB6Coverage.Config) :
    (rawStep (table b) z).map project = step b (project z) := by
  rcases z with ⟨s,h,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t h <;> cases b <;>
    simp only [rawStep,readSlot,table,hb,Option.map_some,Option.map_none]
  all_goals
    simp only [project,Box33Source.project_applyMove]
    simp [step,Box33Source.project,Box33Source.q,Box33Source.perm,hb] <;> rfl

theorem project_run (b : Bool) (n : Nat) (z : BB6Coverage.Config) :
    (BB6Coverage.run (table b) n z).map project = run b n (project z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_add b n 1,← ih]
    simp only [BB6Coverage.run]
    cases h : BB6Coverage.run (table b) n z with
    | none => rfl
    | some c =>
      simp only [Option.bind_some,Option.map_some]
      rw [project_step]
      simp [run]

theorem compatible_never (b : Bool) (m : Machine) (hm : compatible (partialTable b) m) : NeverHalts m := by
  have he : m = table b := funext fun s => hm s _ rfl
  rw [he]
  intro n
  have h := project_run b n BB6Coverage.blank
  have hblank : project BB6Coverage.blank = blank := rfl
  rw [hblank] at h
  cases hr : BB6Coverage.run (table b) n BB6Coverage.blank with
  | none => exact False.elim (never_blank b n (by simpa [hr] using h.symm))
  | some c => rfl

#print axioms compatible_never
end BB6.Agent13.Box33D18V12QuadCounter
