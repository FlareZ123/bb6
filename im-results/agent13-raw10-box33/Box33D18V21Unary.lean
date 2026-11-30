import Box33SourceBridge

namespace BB6.Agent13.Box33D18V21Unary
open C9Pair
open Box33BinaryCounter (zeros rep ones rep_add)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

inductive V where | m3 | m4 | m5 deriving DecidableEq, Repr

def step (v : V) (c : Config) : Option Config :=
  match v,c.q,c.a with
  | _,.A,false => some (right .B true c)
  | .m4,.A,true => some (right .F true c)
  | .m3,.A,true | .m5,.A,true => some (right .E true c)
  | _,.B,false => some (left .C true c)
  | _,.B,true => some (right .A true c)
  | _,.C,false => some (left .A false c)
  | _,.C,true => some (left .D false c)
  | _,.D,false => some (right .E false c)
  | _,.D,true => some (right .C false c)
  | _,.E,false => some (left .F false c)
  | .m3,.E,true => some (right .D true c)
  | .m4,.E,true => none
  | .m5,.E,true => some (right .D false c)
  | .m4,.F,false | .m5,.F,false => some (left .A true c)
  | .m3,.F,false => some (right .A true c)
  | .m3,.F,true | .m5,.F,true => none
  | .m4,.F,true => some (right .D false c)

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

def S (m n : Nat) : Config := ⟨.A,ones m,false,push false (ones n)⟩
def Q (m n : Nat) : Config := ⟨.A,ones m,true,ones n⟩
def blank : Config := ⟨.A,zeros,false,zeros⟩
def cost (v : V) : Nat := if v = .m3 then 9 else 11

theorem left_step (v : V) (m n : Nat) : run v 5 (S (m+1) n) = some (S m (n+1)) := by
  cases v <;> rfl

theorem left_all (v : V) (m n : Nat) : run v (5*m) (S m n) = some (S 0 (m+n)) := by
  induction m generalizing n with
  | zero => simp [run]
  | succ m ih =>
    rw [show 5*(m+1) = 5+5*m by omega,run_add,left_step]
    simp only [Option.bind_some]
    rw [ih,show m+(n+1) = m+1+n by omega]

theorem right_step (v : V) (m n : Nat) : run v (cost v) (Q m (n+5)) = some (Q (m+5) n) := by
  cases v <;> rfl

theorem right_all (v : V) (k m n : Nat) :
    run v (cost v*k) (Q m (5*k+n)) = some (Q (m+5*k) n) := by
  induction k generalizing m n with
  | zero => simp [run]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (cost v*k),run_add,show 5*(k+1)+n = (5*k+n)+5 by omega,right_step]
    simp only [Option.bind_some]
    rw [ih,show m+5+5*k = m+5*(k+1) by omega]

theorem enter3 (n : Nat) : run .m3 8 (S 0 (n+1)) = some (Q 3 n) := by rfl

theorem enter4 (v : V) (hv : v ≠ .m3) (n : Nat) : run v 10 (S 0 (n+1)) = some (Q 4 n) := by
  cases v <;> simp_all <;> rfl

theorem turn3a (m : Nat) : run .m3 4 (Q m 2) = some (S (m+2) 0) := by
  rfl

theorem turn3b (m : Nat) : run .m3 9 (Q m 4) = some (S (m+5) 0) := by
  simp only [run,step,Q,S,ones,rep,right,left,push_zero,pop_push,Box33BinaryCounter.zero_head,Box33BinaryCounter.zero_pop,Box33BinaryCounter.zero_push,Option.bind_some]

theorem turn4 (v : V) (hv : v ≠ .m3) (m : Nat) : run v 7 (Q m 1) = some (S (m+3) 0) := by
  cases v
  · exact False.elim (hv rfl)
  all_goals simp only [run,step,Q,S,ones,rep,right,left,push_zero,pop_push,Box33BinaryCounter.zero_head,Box33BinaryCounter.zero_pop,Box33BinaryCounter.zero_push,Option.bind_some]

theorem chain (v : V) {a b c : Config} {m n : Nat}
    (h₁ : run v m a = some b) (h₂ : run v n b = some c) :
    run v (m+n) a = some c := by
  rw [run_add,h₁,Option.bind_some,h₂]

theorem phase3a (k : Nat) :
    run .m3 (8+9*k+4+5*(5*k+5)) (S 0 (5*k+3)) = some (S 0 (5*k+5)) := by
  have h := chain .m3 (chain .m3 (chain .m3 (enter3 (5*k+2)) (right_all .m3 k 3 2))
    (turn3a (3+5*k))) (left_all .m3 (3+5*k+2) 0)
  rw [show 3+5*k+2 = 5*k+5 by omega] at h
  exact h

theorem phase3b (k : Nat) :
    run .m3 (8+9*k+9+5*(5*k+8)) (S 0 (5*k+5)) = some (S 0 (5*k+8)) := by
  have h := chain .m3 (chain .m3 (chain .m3 (enter3 (5*k+4)) (right_all .m3 k 3 4))
    (turn3b (3+5*k))) (left_all .m3 (3+5*k+5) 0)
  rw [show 3+5*k+5 = 5*k+8 by omega] at h
  exact h

theorem phase4 (v : V) (hv : v ≠ .m3) (k : Nat) :
    run v (10+cost v*k+7+5*(5*k+7)) (S 0 (5*k+2)) = some (S 0 (5*k+7)) := by
  have h := chain v (chain v (chain v (enter4 v hv (5*k+1)) (right_all v k 4 1))
    (turn4 v hv (4+5*k))) (left_all v (4+5*k+3) 0)
  rw [show 4+5*k+3 = 5*k+7 by omega] at h
  exact h

def root (v : V) (k : Nat) : Config := S 0 (5*k+(if v = .m3 then 3 else 2))

theorem next (v : V) (k : Nat) : ∃ n, 0 < n ∧ run v n (root v k) = some (root v (k+1)) := by
  by_cases h : v = .m3
  · subst v
    refine ⟨(8+9*k+4+5*(5*k+5))+(8+9*k+9+5*(5*k+8)),by omega,?_⟩
    have he := chain .m3 (phase3a k) (phase3b k)
    change run .m3 _ (S 0 (5*k+3)) = some (S 0 (5*(k+1)+3))
    rw [show 5*(k+1)+3 = 5*k+8 by omega]
    exact he
  · refine ⟨10+cost v*k+7+5*(5*k+7),by omega,?_⟩
    have he := phase4 v h k
    simpa only [root,if_neg h,show 5*(k+1)+2 = 5*k+7 by omega] using he

theorem entry (v : V) : run v (if v = .m3 then 23 else 84) blank = some (root v (if v = .m3 then 0 else 1)) := by
  cases v <;> rfl

theorem never_root (v : V) (n k : Nat) : run v n (root v k) ≠ none := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    obtain ⟨t,ht,hr⟩ := next v k
    intro hn
    by_cases hlt : n < t
    · have h := run_add v n (t-n) (root v k)
      rw [show n+(t-n)=t by omega,hr,hn] at h
      contradiction
    · have h := run_add v t (n-t) (root v k)
      rw [show t+(n-t)=n by omega,hn,hr] at h
      exact ih (n-t) (by omega) (k+1) h.symm

theorem never_blank (v : V) (n : Nat) : run v n blank ≠ none := by
  let t := if v = .m3 then 23 else 84
  have hr : run v t blank = some (root v (if v = .m3 then 0 else 1)) := entry v
  intro hn
  by_cases hlt : n < t
  · have h := run_add v n (t-n) blank
    rw [show n+(t-n)=t by omega,hr,hn] at h
    contradiction
  · have h := run_add v t (n-t) blank
    rw [show t+(n-t)=n by omega,hn,hr] at h
    exact never_root v _ _ h.symm

open BB6Coverage

def table (v : V) : Machine := fun s => match v,s with
  | _,(0,false) => some ⟨true,true,1⟩
  | .m4,(0,true) => some ⟨true,true,5⟩
  | .m3,(0,true) | .m5,(0,true) => some ⟨true,true,4⟩
  | _,(1,false) => some ⟨true,false,2⟩
  | _,(1,true) => some ⟨true,true,0⟩
  | _,(2,false) => some ⟨false,false,0⟩
  | _,(2,true) => some ⟨false,false,3⟩
  | _,(3,false) => some ⟨false,true,4⟩
  | _,(3,true) => some ⟨false,true,2⟩
  | _,(4,false) => some ⟨false,false,5⟩
  | .m3,(4,true) => some ⟨true,true,3⟩
  | .m4,(4,true) => none
  | .m5,(4,true) => some ⟨false,true,3⟩
  | .m4,(5,false) | .m5,(5,false) => some ⟨true,false,0⟩
  | .m3,(5,false) => some ⟨true,true,0⟩
  | .m3,(5,true) | .m5,(5,true) => none
  | .m4,(5,true) => some ⟨false,true,3⟩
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
end BB6.Agent13.Box33D18V21Unary
