import Box33SourceBridge
import C1Code22Physical

namespace BB6.Agent3C1Code22MovingRoot
open BB6.Agent13.C9Pair
open BB6.Agent13.Box33BinaryCounter (zeros)
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def step (c : Config) : Option Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (right .E false c)
  | .B,false => some (right .C true c)
  | .B,true => some (right .F false c)
  | .C,false => some (left .D true c)
  | .C,true => some (left .F true c)
  | .D,false => none
  | .D,true => some (left .E false c)
  | .E,false => some (right .A true c)
  | .E,true => some (right .B true c)
  | .F,false => some (left .E true c)
  | .F,true => some (left .C false c)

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

def atR (q : Q) (l w : Stream) : Config := ⟨q,l,w 0,pop w⟩
def RChain : List (Q × Q) → Stream → Stream → Prop
  | [], w,z => w = z
  | (a,b)::ps,w,z =>
    ∃ mid n, 0 < n ∧
      (∀ l : Stream, run n (atR a l w) = some ⟨b,pop l,l 0,mid⟩) ∧
      RChain ps mid z

theorem join {n m : Nat} {a b c : Config}
    (h : run n a = some b) (k : run m b = some c) :
    run (n+m) a = some c := by rw [run_add,h,Option.bind_some,k]

def history : List (Q × Q) := [(.C,.F),(.A,.E),(.B,.D),(.B,.E),(.B,.C)]
def root (w : Stream) : Config := ⟨.E,zeros,false,pre [true,true,false] w⟩
def seed : Stream := bits [true,false,true,false,true,false,false,true]
def blank : Config := ⟨.A,zeros,false,zeros⟩

/-- Thirty local steps, plus five completed right excursions, shift the
    root three cells to the left and prepend 101 to the output suffix. -/
theorem root_run (w z : Stream) (h : RChain history w z) :
    ∃ n, 0 < n ∧ run n (root w) = some (root (pre [true,false,true] z)) := by
  change RChain [(.C,.F),(.A,.E),(.B,.D),(.B,.E),(.B,.C)] w z at h
  rcases h with ⟨s1,n1,p1,e1,h⟩
  rcases h with ⟨s2,n2,p2,e2,h⟩
  rcases h with ⟨s3,n3,p3,e3,h⟩
  rcases h with ⟨s4,n4,p4,e4,h⟩
  rcases h with ⟨s5,n5,p5,e5,h⟩
  change s5 = z at h
  subst s5
  have h1 : run 4 (⟨.E,(pre [false,false,false] zeros),false,(pre [true,true,false] w)⟩) = some (atR .C (pre [true,true,false,true,false,false,false] zeros) w) := by rfl
  have h2 : run n1 (atR .C (pre [true,true,false,true,false,false,false] zeros) w) = some (⟨.F,(pre [true,false,true,false,false,false] zeros),true,s1⟩) := by exact e1 (pre [true,true,false,true,false,false,false] zeros)
  have h3 : run 15 (⟨.F,(pre [true,false,true,false,false,false] zeros),true,s1⟩) = some (atR .A (pre [true,false,true,true,true,false,false] zeros) s1) := by rfl
  have h4 : run n2 (atR .A (pre [true,false,true,true,true,false,false] zeros) s1) = some (⟨.E,(pre [false,true,true,true,false,false] zeros),true,s2⟩) := by exact e2 (pre [true,false,true,true,true,false,false] zeros)
  have h5 : run 1 (⟨.E,(pre [false,true,true,true,false,false] zeros),true,s2⟩) = some (atR .B (pre [true,false,true,true,true,false,false] zeros) s2) := by rfl
  have h6 : run n3 (atR .B (pre [true,false,true,true,true,false,false] zeros) s2) = some (⟨.D,(pre [false,true,true,true,false,false] zeros),true,s3⟩) := by exact e3 (pre [true,false,true,true,true,false,false] zeros)
  have h7 : run 3 (⟨.D,(pre [false,true,true,true,false,false] zeros),true,s3⟩) = some (atR .B (pre [true,true,true,true,true,false,false] zeros) s3) := by rfl
  have h8 : run n4 (atR .B (pre [true,true,true,true,true,false,false] zeros) s3) = some (⟨.E,(pre [true,true,true,true,false,false] zeros),true,s4⟩) := by exact e4 (pre [true,true,true,true,true,false,false] zeros)
  have h9 : run 1 (⟨.E,(pre [true,true,true,true,false,false] zeros),true,s4⟩) = some (atR .B (pre [true,true,true,true,true,false,false] zeros) s4) := by rfl
  have h10 : run n5 (atR .B (pre [true,true,true,true,true,false,false] zeros) s4) = some (⟨.C,(pre [true,true,true,true,false,false] zeros),true,z⟩) := by exact e5 (pre [true,true,true,true,true,false,false] zeros)
  have h11 : run 6 (⟨.C,(pre [true,true,true,true,false,false] zeros),true,z⟩) = some (⟨.E,zeros,false,(pre [true,true,false,true,false,true] z)⟩) := by rfl
  refine ⟨4+(n1+(15+(n2+(1+(n3+(3+(n4+(1+(n5+(6)))))))))), by omega, ?_⟩
  have hr := join h1 (join h2 (join h3 (join h4 (join h5 (join h6 (join h7 (join h8 (join h9 (join h10 (h11))))))))))
  simpa [root,pre,BB6.Agent13.Box33BinaryCounter.zero_push] using hr

theorem entry : run 71 blank = some (root seed) := by
  simp [run,step,root,seed,blank,bits,pre,right,left,BB6.Agent13.Box33BinaryCounter.zero_push]

theorem never_root (P : Stream → Prop)
    (progress : ∀ w, P w → ∃ z, P (pre [true,false,true] z) ∧ RChain history w z)
    (n : Nat) (w : Stream) (hw : P w) : run n (root w) ≠ none := by
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    obtain ⟨z,hz,hc⟩ := progress w hw
    obtain ⟨k,hk,hr⟩ := root_run w z hc
    intro hn
    by_cases hlt : n < k
    · have he := run_add n (k-n) (root w)
      rw [show n+(k-n)=k by omega,hr,hn] at he
      contradiction
    · have he := run_add k (n-k) (root w)
      rw [show k+(n-k)=n by omega,hn,hr] at he
      exact ih (n-k) (by omega) _ hz he.symm

theorem never_blank (P : Stream → Prop) (hseed : P seed)
    (progress : ∀ w, P w → ∃ z, P (pre [true,false,true] z) ∧ RChain history w z)
    (n : Nat) : run n blank ≠ none := by
  intro hn
  by_cases hlt : n < 71
  · have he := run_add n (71-n) blank
    rw [show n+(71-n)=71 by omega,entry,hn] at he
    contradiction
  · have he := run_add 71 (n-71) blank
    rw [show 71+(n-71)=n by omega,hn,entry] at he
    exact never_root P progress (n-71) seed hseed he.symm

open BB6Coverage
def table : Machine := BB6.Agent3C1Code22.haltCompletion
abbrev project := BB6.Agent13.Box33Source.project false

theorem map_step (z : BB6Coverage.Config) :
    (rawStep table z).map project =
      match table (readSlot z) with
      | none => none
      | some mv => some (if mv.right then BB6.Agent13.C9Pair.right (BB6.Agent13.Box33Source.q false mv.next) mv.write (project z)
                         else BB6.Agent13.C9Pair.left (BB6.Agent13.Box33Source.q false mv.next) mv.write (project z)) := by
  unfold rawStep
  cases h : table (readSlot z) with
  | none => rfl
  | some mv => simp only [Option.map_some, project, BB6.Agent13.Box33Source.project_applyMove]

theorem project_step (z : BB6Coverage.Config) :
    (rawStep table z).map project = step (project z) := by
  rw [map_step]
  rcases z with ⟨s,h,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t h <;>
    simp only [readSlot,project,BB6.Agent13.Box33Source.project,hb] <;> rfl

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

/-- Any inductive right-stream invariant for the five-excursion history
    excludes the D0 hole, simultaneously for all its completions. -/
theorem cover_of_invariant (P : Stream → Prop) (hseed : P seed)
    (progress : ∀ w, P w → ∃ z, P (pre [true,false,true] z) ∧ RChain history w z) :
    Cover NeverHalts BB6.Agent3C1Code22.machine := by
  apply BB6.Agent3C1Code22.cover_iff_safe.mpr
  intro n
  cases hn : (BB6.Agent3C1Code22.trace n).hole with
  | false => rfl
  | true =>
    have hhalt := BB6.Agent3C1Code22.halt_of_hole n hn
    have h := project_run ((BB6.Agent3C1Code22.trace n).steps+1) BB6Coverage.blank
    have hb : project BB6Coverage.blank = blank := rfl
    change BB6Coverage.run table _ _ = none at hhalt
    rw [hhalt,hb] at h
    exact False.elim (never_blank P hseed progress _ h.symm)

#print axioms root_run
#print axioms cover_of_invariant
end BB6.Agent3C1Code22MovingRoot
