import Box33SourceBridge
import Box33D18V12Transducer

namespace BB6.Agent13.Box33D18V12LeftCounter
open Box33BinaryCounter (zeros rep ones rep_add)
open C9Pair
open Box33D18V12Transducer (PhiRel GRel good padding)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def step (c : Config) : Option Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (right .F true c)
  | .B,false => some (left .C true c)
  | .B,true => some (right .E false c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .A true c)
  | .E,false => some (right .C true c)
  | .E,true => none
  | .F,false => some (right .A true c)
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

def bits (w : List Bool) : Stream := pre w zeros

theorem pre_append (u v : List Bool) (s : Stream) :
    pre (u++v) s = pre u (pre v s) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [pre,ih]

theorem bits_pad (w : List Bool) : bits (w++padding) = bits w := by
  unfold bits
  rw [pre_append]
  have h : pre padding zeros = zeros := by simp [padding,pre]
  rw [h]

def atA (l w : Stream) : Config := ⟨.A,l,w 0,pop w⟩
def L (k : Nat) (l w : Stream) : Config := atA (rep true (k+2) (push false l)) w
def done (k : Nat) (l v : Stream) : Config := ⟨.A,push true l,false,rep false (k+1) v⟩

theorem clearF (n : Nat) (l s : Stream) :
    run (n+2) ⟨.F,rep true n (push false l),true,s⟩ =
      some ⟨.A,push true l,false,rep false n s⟩ := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [show n+1+2 = (n+2)+1 by omega,run]
    simp only [step,left,rep,pop_push,push_zero,Option.bind_some]
    rw [ih,← show rep false 1 s = push false s by rfl,← rep_add false n 1 s]
    rfl

theorem sweep (m : Nat) (l s : Stream) :
    run (m+4) (atA (rep true m (push false l)) (pre [true,true] s)) =
      some ⟨.A,push true l,false,rep false (m+1) s⟩ := by
  rw [show m+4 = (m+1+2)+1 by omega,run]
  exact clearF (m+1) l s

theorem done_more (k n : Nat) (l v : Stream) :
    done (k+n) l v = done k l (rep false n v) := by
  unfold done
  rw [show k+n+1 = k+1+n by omega, rep_add]

theorem return11 (k : Nat) (l s : Stream) :
    run (k+6) (L k l (pre [true,true] s)) = some (done k l (pre [false,false] s)) := by
  rw [show k+6 = k+2+4 by omega,L,sweep,done,show k+2+1 = k+1+2 by omega,rep_add]
  rfl

theorem enter00 (k : Nat) (l s : Stream) :
    run 4 (L k l (pre [false,false] s)) =
      some (atA (rep true k (push false l)) (pre [true,true,false,true] s)) := by rfl

theorem return00 (k : Nat) (l s : Stream) :
    run (k+8) (L k l (pre [false,false] s)) = some (done k l (pre [false,true] s)) := by
  rw [show k+8 = 4+(k+4) by omega,run_add,enter00]
  exact sweep k l (pre [false,true] s)

theorem skip10 (k : Nat) (l s : Stream) :
    run 2 (L k l (pre [true,false] s)) = some (L (k+2) l s) := by
  unfold L
  rw [show k+2+2 = (k+2)+2 by omega]
  rfl

theorem enter0100 (k : Nat) (l s : Stream) :
    run 6 (L k l (pre [false,true,false,false] s)) =
      some (L 0 (push true (rep true (k+2) (push false l))) s) := by rfl

theorem nested_done (k : Nat) (l s : Stream) :
    done 0 (push true (rep true (k+2) (push false l))) s =
      L (k+2) l (pre [false,false] s) := by rfl

theorem enter0101 (k : Nat) (l s : Stream) :
    run 5 (L k l (pre [false,true,false,true] s)) =
      some (L (k+1) l (pre [false,true,false] s)) := by rfl

theorem phi_run {w v : List Bool} (h : PhiRel w v) (k : Nat) (l : Stream) :
    ∃ n, 0 < n ∧ run n (L k l (bits w)) = some (done k l (bits v)) := by
  induction h generalizing k l with
  | stop0 s => exact ⟨k+8,by omega,return00 k l (bits s)⟩
  | stop1 s => exact ⟨k+6,by omega,return11 k l (bits s)⟩
  | skip h ih =>
    obtain ⟨n,hn,hr⟩ := ih (k+2) l
    refine ⟨2+n,by omega,?_⟩
    rw [run_add]
    rw [show bits (true::false::_) = pre [true,false] (bits _) by rfl,skip10]
    simp only [Option.bind_some]
    rw [hr,done_more]
    rfl
  | branch h ih =>
    obtain ⟨n,hn,hr⟩ := ih 0 (push true (rep true (k+2) (push false l)))
    refine ⟨6+n+(k+2+8),by omega,?_⟩
    rw [show 6+n+(k+2+8) = 6+(n+(k+2+8)) by omega,run_add]
    rw [show bits (false::true::false::false::_) = pre [false,true,false,false] (bits _) by rfl,enter0100]
    simp only [Option.bind_some]
    rw [run_add,hr,nested_done]
    simp only [Option.bind_some]
    rw [return00,done_more]
    rfl
  | delay h ih =>
    obtain ⟨n,hn,hr⟩ := ih (k+1) l
    refine ⟨5+n,by omega,?_⟩
    rw [run_add]
    rw [show bits (false::true::false::true::_) = pre [false,true,false,true] (bits _) by rfl,enter0101]
    simp only [Option.bind_some]
    exact hr.trans (congrArg some (done_more k 1 l _))

def root (w : List Bool) : Config := atA zeros (pre [false,true,false,true] (bits w))
def blank : Config := ⟨.A,zeros,false,zeros⟩

theorem entry : run 33 blank = some (root [false,true,false,true]) := by rfl

theorem root0 (s : List Bool) :
    run 11 (root (false::s)) = some (L 0 (ones 2) (bits s)) := by rfl

theorem root1 (s : List Bool) :
    run 10 (root (true::s)) = some (L 0 zeros (bits (false::true::false::s))) := by
  simp [run,root,L,atA,bits,pre,step,right,left,rep,Box33BinaryCounter.zero_push]

theorem root0_sweep (v : List Bool) :
    done 0 (ones 2) (bits v) = L 1 zeros (pre [false,false] (bits v)) := by
  simp [done,L,atA,pre,ones,rep,Box33BinaryCounter.zero_push]

theorem reset1 (v : List Bool) :
    run 4 (done 0 zeros (bits v)) = some (root v) := by rfl

theorem reset0 (v : List Bool) :
    run 4 (done 1 zeros (pre [false,true] (bits v))) =
      some (root (false::false::true::v)) := by rfl

theorem g_run {w v : List Bool} (h : GRel w v) :
    ∃ n, 0 < n ∧ run n (root w) = some (root v) := by
  cases h with
  | zero h =>
    obtain ⟨n,hn,hr⟩ := phi_run h 0 (ones 2)
    refine ⟨11+n+9+4,by omega,?_⟩
    rw [run_add,run_add,run_add,root0]
    simp only [Option.bind_some]
    rw [hr,root0_sweep]
    simp only [Option.bind_some]
    rw [show 9 = 1+8 by decide,return00]
    exact reset0 _
  | one h =>
    obtain ⟨n,hn,hr⟩ := phi_run h 0 zeros
    refine ⟨10+n+4,by omega,?_⟩
    rw [run_add,run_add,root1]
    simp only [Option.bind_some]
    rw [hr]
    exact reset1 _

theorem progress (w : List Bool) (hw : good w) :
    ∃ n v, 0 < n ∧ good v ∧ run n (root w) = some (root v) := by
  obtain ⟨v,hv,hr⟩ := Box33D18V12Transducer.good_progress w hw
  obtain ⟨n,hn,hs⟩ := g_run hr
  refine ⟨n,v,hn,hv,?_⟩
  simpa only [root,bits_pad] using hs

theorem never_root (n : Nat) (w : List Bool) (hw : good w) : run n (root w) ≠ none := by
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    obtain ⟨k,v,hk,hv,hr⟩ := progress w hw
    intro hn
    by_cases hlt : n < k
    · have he := run_add n (k-n) (root w)
      rw [show n+(k-n)=k by omega,hr,hn] at he
      contradiction
    · have he := run_add k (n-k) (root w)
      rw [show k+(n-k)=n by omega,hn,hr] at he
      exact ih (n-k) (by omega) v hv he.symm

theorem never_blank (n : Nat) : run n blank ≠ none := by
  intro hn
  by_cases hlt : n < 33
  · have he := run_add n (33-n) blank
    rw [show n+(33-n)=33 by omega,entry,hn] at he
    contradiction
  · have he := run_add 33 (n-33) blank
    rw [show 33+(n-33)=n by omega,hn,entry] at he
    exact never_root _ _ Box33D18V12Transducer.seed_good he.symm


open BB6Coverage

def table : Machine := fun s => match s with
  | (0,false) => some ⟨true,true,1⟩
  | (0,true) => some ⟨true,true,5⟩
  | (1,false) => some ⟨true,false,2⟩
  | (1,true) => some ⟨false,true,4⟩
  | (2,false) => some ⟨false,false,0⟩
  | (2,true) => some ⟨false,false,3⟩
  | (3,false) => some ⟨false,true,4⟩
  | (3,true) => some ⟨true,false,0⟩
  | (4,false) => some ⟨true,true,2⟩
  | (4,true) => none
  | (5,false) => some ⟨true,true,0⟩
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
    (rawStep table z).map project = step (project z) := by
  rw [map_step]
  rcases z with ⟨s,h,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t h <;>
    simp only [readSlot,project,Box33Source.project,hb] <;> rfl

theorem project_run (n : Nat) (z : BB6Coverage.Config) :
    (BB6Coverage.run table n z).map project = run n (project z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_add n 1,← ih]
    simp only [BB6Coverage.run]
    cases h : BB6Coverage.run table n z with
    | none => rfl
    | some c =>
      simp only [Option.bind_some,Option.map_some]
      rw [project_step]
      simp [run]

theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m := by
  have he : m = table := funext fun s => hm s _ rfl
  rw [he]
  intro n
  have h := project_run n BB6Coverage.blank
  have hblank : project BB6Coverage.blank = blank := rfl
  rw [hblank] at h
  cases hr : BB6Coverage.run table n BB6Coverage.blank with
  | none => exact False.elim (never_blank n (by simpa [hr] using h.symm))
  | some c => rfl

#print axioms compatible_never
end BB6.Agent13.Box33D18V12LeftCounter
