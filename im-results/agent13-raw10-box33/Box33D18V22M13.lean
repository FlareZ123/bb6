import Box33SourceBridge
import Box33D18V22M13Transducer

namespace BB6.Agent13.Box33D18V22M13
open C9Pair
open Box33D18V22M13Transducer (PhiRel good padding)
open Box33BinaryCounter (zeros rep ones rep_add)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

inductive V where | m13 deriving DecidableEq, Repr

def step (v : V) (c : Config) : Option Config :=
  match v,c.q,c.a with
  | .m13,.A,false => some (right .B true c)
  | .m13,.A,true => some (right .F false c)
  | .m13,.B,false => some (left .C true c)
  | .m13,.B,true => some (right .A true c)
  | .m13,.C,false => some (left .A false c)
  | .m13,.C,true => some (left .D false c)
  | .m13,.D,false => some (right .E false c)
  | .m13,.D,true => some (left .D true c)
  | .m13,.E,false => some (right .F false c)
  | .m13,.E,true => some (left .C false c)
  | .m13,.F,false => none
  | .m13,.F,true => some (right .B false c)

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

def bits (w : List Bool) : Stream := pre w zeros

theorem pre_append (u v : List Bool) (s : Stream) :
    pre (u++v) s = pre u (pre v s) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [pre,ih]

theorem bits_pad (w : List Bool) : bits (w++padding) = bits w := by
  unfold bits
  rw [pre_append]
  have h : pre padding zeros = zeros := by simp [padding,pre,Box33BinaryCounter.zero_push]
  rw [h]

def atA (l w : Stream) : Config := ⟨.A,l,w 0,pop w⟩
def L (k : Nat) (l w : Stream) : Config :=
  atA (rep true (k+1) (push false l)) w
def done (k : Nat) (l w : Stream) : Config :=
  ⟨.A,pop l,l 0,pre [false,false] (rep true k w)⟩

theorem clearD (v : V) (n : Nat) (l s : Stream) :
    run v (n+1) ⟨.D,rep true n (push false l),true,s⟩ =
      some ⟨.D,l,false,rep true (n+1) s⟩ := by
  induction n generalizing s with
  | zero => cases v <;> rfl
  | succ n ih =>
    rw [show n+1+1=(n+1)+1 by omega,run]
    have hs : step v ⟨.D,rep true (n+1) (push false l),true,s⟩ =
        some ⟨.D,rep true n (push false l),true,push true s⟩ := by cases v <;> rfl
    rw [hs,Option.bind_some,ih,← show rep true 1 s = push true s by rfl,← rep_add]

theorem reset (v : V) (n : Nat) (l s : Stream) :
    run v 3 ⟨.D,l,false,rep true (n+1) s⟩ =
      some (done n l s) := by cases v <;> rfl

theorem stop00 (v : V) (n : Nat) (l s : Stream) :
    run v (3+(n+1)+3) (L n l (pre [false,false] s)) =
      some (done n l (pre [false,true] s)) := by
  rw [show 3+(n+1)+3 = 3+((n+1)+3) by omega,run_add]
  have h : run v 3 (L n l (pre [false,false] s)) =
      some ⟨.D,rep true n (push false l),true,pre [false,true] s⟩ := by cases v <;> rfl
  rw [h,Option.bind_some,run_add,clearD,Option.bind_some,reset]

theorem pre110 (v : V) (n : Nat) (l s : Stream) :
    run v 4 (L n l (pre [true,true,false] s)) =
      some (L n l (pre [false,false,true] s)) := by cases v <;> rfl

theorem skip01 (v : V) (n : Nat) (l s : Stream) :
    run v 2 (L n l (pre [false,true] s)) = some (L (n+2) l s) := by
  cases v <;> rfl

theorem enter111 (v : V) (n : Nat) (l s : Stream) :
    run v 3 (L n l (pre [true,true,true] s)) =
      some (L 0 (push false (rep true (n+1) (push false l))) s) := by cases v <;> rfl

theorem done_more (n j : Nat) (l w : Stream) :
    done (n+j) l w = done n l (rep true j w) := by
  unfold done
  rw [rep_add]

theorem nested_done (n : Nat) (l w : Stream) :
    done 0 (push false (rep true (n+1) (push false l))) w =
      L n l (pre [false,false,false] w) := by rfl

theorem phi_run (x : V) {w v : List Bool} (h : PhiRel w v) (k : Nat) (l : Stream) :
    ∃ n, 0 < n ∧ run x n (L k l (bits w)) = some (done k l (bits v)) := by
  induction h generalizing k l with
  | stop00 s => exact ⟨3+(k+1)+3,by omega,stop00 x k l (bits s)⟩
  | stop110 s =>
    refine ⟨4+(3+(k+1)+3),by omega,?_⟩
    rw [run_add,show bits (true::true::false::s) = pre [true,true,false] (bits s) by rfl,
      pre110,Option.bind_some]
    exact stop00 x k l (push true (bits s))
  | carry01 h ih =>
    obtain ⟨n,hn,hr⟩ := ih (k+2) l
    refine ⟨2+n,by omega,?_⟩
    rw [run_add,show bits (false::true::_) = pre [false,true] (bits _) by rfl,skip01,
      Option.bind_some,hr,done_more]
    rfl
  | carry111 h ih =>
    obtain ⟨n,hn,hr⟩ := ih 0 (push false (rep true (k+1) (push false l)))
    refine ⟨3+(n+(3+(k+1)+3)),by omega,?_⟩
    rw [run_add,show bits (true::true::true::_) = pre [true,true,true] (bits _) by rfl,enter111,
      Option.bind_some,run_add,hr,nested_done,Option.bind_some]
    exact stop00 x k l (push false (bits _))

def root (b : Bool) (w : List Bool) : Config :=
  ⟨.A,zeros,false,pre [false,b] (bits w)⟩
def blank : Config := ⟨.A,zeros,false,zeros⟩

theorem toggle (v : V) (w : List Bool) :
    run v 8 (root false w) = some (root true w) := by
  cases v <;> simp [run,step,root,pre,right,left,Box33BinaryCounter.zero_push]

theorem enter (v : V) (w : List Bool) :
    run v 7 (root true w) = some (L 0 zeros (bits w)) := by
  cases v <;> simp [run,step,root,L,atA,rep,pre,right,left,Box33BinaryCounter.zero_push]

theorem done_root (w : List Bool) : done 0 zeros (bits w) = root false w := by rfl

theorem progress (x : V) (w : List Bool) (hw : good w) :
    ∃ n v, 0 < n ∧ good v ∧ run x n (root false w) = some (root false v) := by
  obtain ⟨v,hv,hr⟩ := Box33D18V22M13Transducer.good_progress w hw
  obtain ⟨n,hn,hs⟩ := phi_run x hr 0 zeros
  rw [bits_pad,done_root] at hs
  refine ⟨8+(7+n),v,by omega,hv,?_⟩
  rw [run_add,toggle,Option.bind_some,run_add,enter,Option.bind_some,hs]

theorem never_root (x : V) (n : Nat) (w : List Bool) (hw : good w) :
    run x n (root false w) ≠ none := by
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    obtain ⟨k,v,hk,hv,hr⟩ := progress x w hw
    intro hn
    by_cases hlt : n < k
    · have he := run_add x n (k-n) (root false w)
      rw [show n+(k-n)=k by omega,hr,hn] at he
      contradiction
    · have he := run_add x k (n-k) (root false w)
      rw [show k+(n-k)=n by omega,hn,hr] at he
      exact ih (n-k) (by omega) v hv he.symm

theorem never_blank (v : V) (n : Nat) : run v n blank ≠ none := by
  have h : root false [] = blank := by simp [root,bits,pre,blank,Box33BinaryCounter.zero_push]
  rw [← h]
  exact never_root v n [] Box33D18V22M13Transducer.seed_good

open BB6Coverage

def table (v : V) : Machine := fun s => match v,s with
  | .m13,(0,false) => some ⟨true,true,1⟩
  | .m13,(0,true) => some ⟨false,true,5⟩
  | .m13,(1,false) => some ⟨true,false,2⟩
  | .m13,(1,true) => some ⟨true,true,0⟩
  | .m13,(2,false) => some ⟨false,false,0⟩
  | .m13,(2,true) => some ⟨false,false,3⟩
  | .m13,(3,false) => some ⟨false,true,4⟩
  | .m13,(3,true) => some ⟨true,false,3⟩
  | .m13,(4,false) => some ⟨false,true,5⟩
  | .m13,(4,true) => some ⟨false,false,2⟩
  | .m13,(5,false) => none
  | .m13,(5,true) => some ⟨false,true,1⟩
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
end BB6.Agent13.Box33D18V22M13
