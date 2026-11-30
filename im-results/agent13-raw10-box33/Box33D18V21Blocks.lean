import Box33SourceBridge

namespace BB6.Agent13.Box33D18V21Blocks
open C9Pair
open Box33BinaryCounter (zeros rep ones rep_add)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

inductive V where | m1 | m2 deriving DecidableEq, Repr

def step (v : V) (c : Config) : Option Config :=
  match v,c.q,c.a with
  | _,.A,false => some (right .B true c)
  | _,.A,true => some (left .E true c)
  | _,.B,false => some (left .C true c)
  | _,.B,true => some (right .B false c)
  | _,.C,false => some (left .A false c)
  | _,.C,true => some (left .D false c)
  | _,.D,false => some (right .E false c)
  | .m1,.D,true => some (left .E true c)
  | .m2,.D,true => some (right .C true c)
  | _,.E,false => some (left .F false c)
  | _,.E,true => some (left .B true c)
  | _,.F,false => some (right .A true c)
  | _,.F,true => none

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

def w001110 (s : Stream) : Stream := pre [false,false,true,true,true,false] s
def w0011 (s : Stream) : Stream := pre [false,false,true,true] s
def w001 (s : Stream) : Stream := pre [false,false,true] s
def w00 (s : Stream) : Stream := pre [false,false] s
def w11110 (s : Stream) : Stream := pre [true,true,true,true,false] s
def w00110 (s : Stream) : Stream := pre [false,false,true,true,false] s
def w0110 (s : Stream) : Stream := pre [false,true,true,false] s
def w1110 (s : Stream) : Stream := pre [true,true,true,false] s
def w11 (s : Stream) : Stream := pre [true,true] s
def w00111 (s : Stream) : Stream := pre [false,false,true,true,true] s
def w110110 (s : Stream) : Stream := pre [true,true,false,true,true,false] s
def w10110 (s : Stream) : Stream := pre [true,false,true,true,false] s
def w0101110 (s : Stream) : Stream := pre [false,true,false,true,true,true,false] s
def w010 (s : Stream) : Stream := pre [false,true,false] s
def w01 (s : Stream) : Stream := pre [false,true] s
def w0011101110 (s : Stream) : Stream := pre [false,false,true,true,true,false,true,true,true,false] s
def w101110 (s : Stream) : Stream := pre [true,false,true,true,true,false] s
def w110 (s : Stream) : Stream := pre [true,true,false] s
def w11011 (s : Stream) : Stream := pre [true,true,false,true,true] s
def w0011101111011110 (s : Stream) : Stream := pre [false,false,true,true,true,false,true,true,true,true,false,true,true,true,true,false] s
def w010111011 (s : Stream) : Stream := pre [false,true,false,true,true,true,false,true,true] s

def P : Nat → Stream → Stream
  | 0,s => s
  | n+1,s => w00110 (P n s)
def B : Nat → Stream → Stream
  | 0,s => s
  | n+1,s => w11110 (B n s)

def A (l r : Stream) : Config := ⟨.A,l,r 0,pop r⟩
def blank : Config := ⟨.A,zeros,false,zeros⟩
def delta : V → Nat | .m1 => 0 | .m2 => 2

theorem chain (v : V) {a b c : Config} {m n : Nat}
    (h₁ : run v m a = some b) (h₂ : run v n b = some c) :
    run v (m+n) a = some c := by
  rw [run_add,h₁,Option.bind_some,h₂]

theorem start (v : V) (r : Stream) : run v 13 (A zeros (w001110 r)) = some (A (w0011 zeros) (w001 r)) := by
  cases v <;> simp only [run,step,delta,A,w001110,w0011,w001,w00,w11110,w00110,w0110,w1110,w11,w00111,w110110,w10110,w0101110,w010,w01,w0011101110,w101110,w110,w11011,w0011101111011110,w010111011,pre,right,left,push_zero,pop_push,Box33BinaryCounter.zero_head,Box33BinaryCounter.zero_pop,Box33BinaryCounter.zero_push,Option.bind_some]

theorem rightStep (v : V) (l r : Stream) : run v 15 (A (w00 l) (w001 (w11110 r))) = some (A (w00 (w00110 l)) (w001 r)) := by
  cases v <;> rfl

theorem middle (v : V) (l r : Stream) : run v 14 (A (w00 l) (w001 (w1110 r))) = some (A (w00 (w0110 l)) (w001 r)) := by
  cases v <;> rfl

theorem endRight (v : V) (l : Stream) : run v 24 (A (w00 l) (w00111 zeros)) = some (A (w110110 l) (w001 zeros)) := by
  cases v <;> simp only [run,step,delta,A,w001110,w0011,w001,w00,w11110,w00110,w0110,w1110,w11,w00111,w110110,w10110,w0101110,w010,w01,w0011101110,w101110,w110,w11011,w0011101111011110,w010111011,pre,right,left,push_zero,pop_push,Box33BinaryCounter.zero_head,Box33BinaryCounter.zero_pop,Box33BinaryCounter.zero_push,Option.bind_some]

theorem firstLeft (v : V) (l : Stream) : run v (10+2*delta v) (A (w110110 (w00110 l)) (w001 zeros)) = some (A (w10110 l) (w010111011 zeros)) := by
  cases v <;> simp only [run,step,delta,A,w001110,w0011,w001,w00,w11110,w00110,w0110,w1110,w11,w00111,w110110,w10110,w0101110,w010,w01,w0011101110,w101110,w110,w11011,w0011101111011110,w010111011,pre,right,left,push_zero,pop_push,Box33BinaryCounter.zero_head,Box33BinaryCounter.zero_pop,Box33BinaryCounter.zero_push,Option.bind_some]

theorem leftStep (v : V) (l r : Stream) : run v (11+delta v) (A (w10110 (w00110 l)) (w0101110 r)) = some (A (w10110 l) (w0101110 (w11110 r))) := by
  cases v <;> rfl

theorem leftMiddle (v : V) (l r : Stream) : run v (11+delta v) (A (w10110 (w0110 l)) (w0101110 r)) = some (A (w1110 l) (w0101110 (w11110 r))) := by
  cases v <;> rfl

theorem turn (v : V) (l r : Stream) : run v 11 (A (w1110 l) (w0101110 r)) = some (A (w010 l) (w001 (w11110 r))) := by
  cases v <;> rfl

theorem secondRight (v : V) (l r : Stream) : run v 15 (A (w010 l) (w001 (w11110 r))) = some (A (w00 (w001110 l)) (w001 r)) := by
  cases v <;> rfl

theorem leftMiddle2 (v : V) (l r : Stream) : run v (11+delta v) (A (w10110 (w001110 l)) (w0101110 r)) = some (A (w101110 l) (w0101110 (w11110 r))) := by
  cases v <;> rfl

theorem turn2 (v : V) (l r : Stream) : run v (12+delta v) (A (w101110 (w00110 l)) (w0101110 r)) = some (A (w110 l) (w0011101110 (w11110 r))) := by
  cases v <;> rfl

theorem leftStep2 (v : V) (l r : Stream) : run v (7+delta v) (A (w110 (w00110 l)) (w001110 r)) = some (A (w110 l) (w001110 (w11110 r))) := by
  cases v <;> rfl

theorem finish (v : V) (r : Stream) : run v (18+2*delta v) (A (w11011 zeros) (w001110 r)) = some (A zeros (w001110 (w11110 (w11110 r)))) := by
  cases v <;> simp only [run,step,delta,A,w001110,w0011,w001,w00,w11110,w00110,w0110,w1110,w11,w00111,w110110,w10110,w0101110,w010,w01,w0011101110,w101110,w110,w11011,w0011101111011110,w010111011,pre,right,left,push_zero,pop_push,Box33BinaryCounter.zero_head,Box33BinaryCounter.zero_pop,Box33BinaryCounter.zero_push,Option.bind_some]

theorem p_comm (n : Nat) (l : Stream) : P n (w00110 l) = w00110 (P n l) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [P,ih]

theorem b_comm (n : Nat) (r : Stream) : B n (w11110 r) = w11110 (B n r) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [B,ih]

theorem rightAll (v : V) (n : Nat) (l r : Stream) :
    run v (15*n) (A (w00 l) (w001 (B n r))) = some (A (w00 (P n l)) (w001 r)) := by
  induction n generalizing l r with
  | zero => rfl
  | succ n ih =>
    have h := chain v (rightStep v l (B n r)) (ih (w00110 l) r)
    rw [show 15*(n+1) = 15+15*n by omega]
    rw [p_comm] at h
    exact h

theorem leftAll (v : V) (n : Nat) (l r : Stream) :
    run v ((11+delta v)*n) (A (w10110 (P n l)) (w0101110 r)) = some (A (w10110 l) (w0101110 (B n r))) := by
  induction n generalizing l r with
  | zero => rfl
  | succ n ih =>
    have h := chain v (leftStep v (P n l) r) (ih l (w11110 r))
    rw [Nat.mul_succ,Nat.add_comm ((11+delta v)*n)]
    rw [b_comm] at h
    exact h

theorem leftAll2 (v : V) (n : Nat) (l r : Stream) :
    run v ((7+delta v)*n) (A (w110 (P n l)) (w001110 r)) = some (A (w110 l) (w001110 (B n r))) := by
  induction n generalizing l r with
  | zero => rfl
  | succ n ih =>
    have h := chain v (leftStep2 v (P n l) r) (ih l (w11110 r))
    rw [Nat.mul_succ,Nat.add_comm ((7+delta v)*n)]
    rw [b_comm] at h
    exact h

def root (n : Nat) : Config := A zeros (w001110 (B (n+2) (w1110 (B (n+1) (w11 zeros)))))

theorem next (v : V) (n : Nat) : ∃ t, 0 < t ∧ run v t (root n) = some (root (n+1)) := by
  let z := w11 zeros
  let a := P (n+2) z
  have h1 := start v (B (n+2) (w1110 (B (n+1) z)))
  have h2 := rightAll v (n+2) z (w1110 (B (n+1) z))
  have h3 := middle v a (B (n+1) z)
  have h4 := rightAll v (n+1) (w0110 a) z
  have h5 := endRight v (P (n+1) (w0110 a))
  have h6 := firstLeft v (P n (w0110 a))
  have h7 := leftAll v n (w0110 a) z
  have h8 := leftMiddle v a (B n z)
  have h9 := turn v a (B (n+1) z)
  have h10 := secondRight v a (B (n+1) z)
  have h11 := rightAll v (n+1) (w001110 a) z
  have h12 := endRight v (P (n+1) (w001110 a))
  have h13 := firstLeft v (P n (w001110 a))
  have h14 := leftAll v n (w001110 a) z
  have h15 := leftMiddle2 v a (B n z)
  have h16 := turn2 v (P (n+1) z) (B (n+1) z)
  have h17 := leftAll2 v (n+1) z (w1110 (B (n+2) z))
  have h18 := finish v (B (n+1) (w1110 (B (n+2) z)))
  have s2 := chain v h1 h2
  have s3 := chain v s2 h3
  have s4 := chain v s3 h4
  have s5 := chain v s4 h5
  have s6 := chain v s5 h6
  have s7 := chain v s6 h7
  have s8 := chain v s7 h8
  have s9 := chain v s8 h9
  have s10 := chain v s9 h10
  have s11 := chain v s10 h11
  have s12 := chain v s11 h12
  have s13 := chain v s12 h13
  have s14 := chain v s13 h14
  have s15 := chain v s14 h15
  have s16 := chain v s15 h16
  have s17 := chain v s16 h17
  have s18 := chain v s17 h18
  exact ⟨_, by omega, s18⟩

-- The first k=2 phase begins after 272 or 294 steps.
theorem entry (v : V) : run v (if v = .m1 then 272 else 294) blank = some (root 0) := by
  cases v <;> rfl

theorem never_root (v : V) (n k : Nat) : run v n (root k) ≠ none := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    obtain ⟨t,ht,hr⟩ := next v k
    intro hn
    by_cases hlt : n < t
    · have h := run_add v n (t-n) (root k)
      rw [show n+(t-n)=t by omega,hr,hn] at h
      contradiction
    · have h := run_add v t (n-t) (root k)
      rw [show t+(n-t)=n by omega,hn,hr] at h
      exact ih (n-t) (by omega) (k+1) h.symm

theorem never_blank (v : V) (n : Nat) : run v n blank ≠ none := by
  let t := if v = .m1 then 272 else 294
  have hr : run v t blank = some (root 0) := entry v
  intro hn
  by_cases hlt : n < t
  · have h := run_add v n (t-n) blank
    rw [show n+(t-n)=t by omega,hr,hn] at h
    contradiction
  · have h := run_add v t (n-t) blank
    rw [show t+(n-t)=n by omega,hn,hr] at h
    exact never_root v _ _ h.symm

open BB6Coverage

def table (v : V) : Machine := fun s => match s with
  | (0,false) => some ⟨true,true,1⟩
  | (0,true) => some ⟨true,false,4⟩
  | (1,false) => some ⟨true,false,2⟩
  | (1,true) => some ⟨false,true,1⟩
  | (2,false) => some ⟨false,false,0⟩
  | (2,true) => some ⟨false,false,3⟩
  | (3,false) => some ⟨false,true,4⟩
  | (3,true) => some (if v = .m1 then ⟨true,false,4⟩ else ⟨true,true,2⟩)
  | (4,false) => some ⟨false,false,5⟩
  | (4,true) => some ⟨true,false,1⟩
  | (5,false) => some ⟨true,true,0⟩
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
end BB6.Agent13.Box33D18V21Blocks
