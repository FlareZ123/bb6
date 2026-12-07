import Box33PrefixMacro

namespace BB6.Agent13.Box33D18V8M22
open C9Pair
open Box33D14Growth (z word rep rep_add)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def step (c : Config) : Option Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (left .D false c)
  | .B,false => some (left .C true c)
  | .B,true => some (right .F false c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => some (left .C false c)
  | .E,false => some (right .B true c)
  | .E,true => none
  | .F,false => some (left .C true c)
  | .F,true => some (right .E true c)
abbrev run := Box33PrefixMacro.run step
theorem run_add (m n : Nat) (c : Config) :
    run (m+n) c = (run m c).bind (run n) :=
  Box33PrefixMacro.run_add step m n c

abbrev L := rep [true,false,true]
abbrev Z := rep [false,false,false]
def atL (q : Q) (l r : Stream) : Config := ⟨q,pop l,l 0,r⟩
def atScan (e : Bool) (l r : Stream) : Config := ⟨if e then .E else .A,l,false,r⟩
def pad (a b : Bool) (r : Stream) := word [a,b,false] r
def enc : List (Bool × Bool) → Stream
  | [] => z
  | (a,b)::w => pad a b (enc w)
theorem enc_zeroes (k : Nat) (w : List (Bool × Bool)) :
    enc (List.replicate k (false,false) ++ w) = Z k (enc w) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [enc,pad,ih,List.replicate_succ]
theorem enc_nil : enc [] = enc [(false,false)] := by
  simp [enc,pad]
def phase (e : Bool) (k : Nat) (w : List (Bool × Bool)) : Config :=
  atScan e (L k z) (enc w)

theorem clearBlock (l r : Stream) :
    run 3 (atL .D (L 1 l) r) = some (atL .D l (Z 1 r)) := by rfl
theorem clearMany (k : Nat) (l r : Stream) :
    run (3*k) (atL .D (L k l) r) = some (atL .D l (Z k r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [show 3*(k+1)=3+3*k by omega,run_add]
    change (run 3 (atL .D (L 1 (L k l)) r)).bind (run (3*k)) = _
    rw [clearBlock,Option.bind_some,ih]
    change some (atL .D l (rep [false,false,false] k (rep [false,false,false] 1 r))) = _
    rw [←rep_add,show k+1=Nat.succ k by omega]
theorem pre0 (e b : Bool) (l r : Stream) :
    run 3 (atScan e l (pad false b r)) =
    some (atL .D l (push false (pad true b r))) := by
  cases e <;> rfl
theorem pre10 (e : Bool) (l r : Stream) :
    run 5 (atScan e l (pad true false r)) =
    some (atL .D l (push false (pad false true r))) := by
  cases e <;> rfl

theorem commuteZero (k : Nat) (r : Stream) : Z k (push false r) = push false (Z k r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change push false (push false (push false (Z k (push false r)))) =
      push false (push false (push false (push false (Z k r))))
    rw [ih]

theorem finish (k : Nat) (r : Stream) :
    run 1 (atL .D z (Z k (push false r))) = some (atScan true z (Z k r)) := by
  rw [commuteZero]
  simp [Box33PrefixMacro.run,step,atL,atScan,right]

theorem carry0 (e : Bool) (k : Nat) (b : Bool) (w : List (Bool × Bool)) :
    run (3+3*k+1) (phase e k ((false,b)::w)) =
    some (phase true 0 (List.replicate k (false,false) ++ (true,b)::w)) := by
  rw [run_add (3+3*k) 1,run_add 3 (3*k)]
  change ((run 3 (atScan e (L k z) (pad false b (enc w)))).bind (run (3*k))).bind (run 1) = _
  rw [pre0,Option.bind_some,clearMany,Option.bind_some,finish]
  simp only [phase,enc_zeroes,enc]
  rfl

theorem carry10 (e : Bool) (k : Nat) (w : List (Bool × Bool)) :
    run (5+3*k+1) (phase e k ((true,false)::w)) =
    some (phase true 0 (List.replicate k (false,false) ++ (false,true)::w)) := by
  rw [run_add (5+3*k) 1,run_add 5 (3*k)]
  change ((run 5 (atScan e (L k z) (pad true false (enc w)))).bind (run (3*k))).bind (run 1) = _
  rw [pre10,Option.bind_some,clearMany,Option.bind_some,finish]
  simp only [phase,enc_zeroes,enc]
  rfl

theorem carry11 (e : Bool) (k : Nat) (w : List (Bool × Bool)) :
    run 3 (phase e k ((true,true)::w)) = some (phase true (k+1) w) := by
  cases e <;> rfl

theorem progress (e : Bool) (k : Nat) (w : List (Bool × Bool)) :
    ∃ t e' k' w', 0<t ∧ run t (phase e k w) = some (phase e' k' w') := by
  cases w with
  | nil =>
    have h : phase e k [] = phase e k [(false,false)] := by unfold phase; rw [enc_nil]
    rw [h]
    exact ⟨_,_,_,_,by omega,carry0 e k false []⟩
  | cons ab w =>
    rcases ab with ⟨a,b⟩
    cases a
    · exact ⟨_,_,_,_,by omega,carry0 e k b w⟩
    · cases b
      · exact ⟨_,_,_,_,by omega,carry10 e k w⟩
      · exact ⟨_,_,_,_,by omega,carry11 e k w⟩

theorem neverPhase (n : Nat) (e : Bool) (k : Nat) (w : List (Bool × Bool)) :
    run n (phase e k w) ≠ none := by
  induction n using Nat.strongRecOn generalizing e k w with
  | ind n ih =>
    intro h
    obtain ⟨t,e',k',w',ht,he⟩ := progress e k w
    by_cases hn : n≤t
    · rw [←show n+(t-n)=t by omega,run_add,h] at he
      contradiction
    · rw [←show t+(n-t)=n by omega,run_add,he,Option.bind_some] at h
      exact ih _ (by omega) _ _ _ h

open BB6Coverage
open Box17 (index decode)
def codes : List (Fin 25) := [8,13,11,22,1,13,18,9,8,0,11,20]
def table : Machine := fun s => decode (codes.getD (index s).val 0)
def partialTable : PartialMachine := fun s => some (table s)
theorem project_step (c : BB6Coverage.Config) :
    (rawStep table c).map Box33PrefixMacro.project = step (Box33PrefixMacro.project c) := by
  rw [Box33PrefixMacro.map_step]
  rcases c with ⟨s,p,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
    simp only [readSlot,Box33Source.project,hb] <;> rfl
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m := by
  have he : m=table := funext fun s => hm s _ rfl
  rw [he]
  apply Box33PrefixMacro.sourceNever table step project_step
  intro n
  exact neverPhase n false 0 []
#print axioms compatible_never
end BB6.Agent13.Box33D18V8M22

namespace BB6.Agent13.Box33D18V8Ternary
open C9Pair
open Box33D14Growth (z word rep rep_add cfg)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def step (alt : Bool) (c : Config) : Option Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => some (left .D true c)
  | .B,false => some (left .C true c)
  | .B,true => some (left .A false c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => if alt then some (left .C false c) else some (left .D false c)
  | .E,false => some (right .B true c)
  | .E,true => some (right .F true c)
  | .F,false => some (right .E true c)
  | .F,true => none
abbrev run (alt : Bool) := Box33PrefixMacro.run (step alt)
theorem run_add (alt : Bool) (m n : Nat) (c : Config) :
    run alt (m+n) c = (run alt m c).bind (run alt n) :=
  Box33PrefixMacro.run_add (step alt) m n c

inductive Digit where | zero | one | two deriving DecidableEq
def code : Digit → List Bool
  | .zero => [false,false]
  | .one => [false,true]
  | .two => [true,false]
def enc : List Digit → Stream
  | [] => z
  | d::w => word (code d) (enc w)
abbrev L := rep [true,true]
abbrev Z := rep [false,false]
def atL (q : Q) (l r : Stream) : Config := ⟨q,pop l,l 0,r⟩
def low (b : Bool) (w : List Digit) : Config := ⟨.E,z,false,push b (enc w)⟩
def carry (k : Nat) (w : List Digit) : Config := cfg .E (L (k+1) z) (enc w)
theorem enc_zeroes (k : Nat) (w : List Digit) :
    enc (List.replicate k .zero ++ w) = Z k (enc w) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [enc,code,ih,List.replicate_succ]
theorem enc_nil : enc [] = enc [.zero] := by simp [enc,code]
variable (alt : Bool)

theorem clearBlock (l r : Stream) :
    run alt 2 (atL .D (L 1 l) r) = some (atL .D l (Z 1 r)) := by
  cases alt <;> rfl
theorem clearMany (k : Nat) (l r : Stream) :
    run alt (2*k) (atL .D (L k l) r) = some (atL .D l (Z k r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2+2*k by omega,run_add]
    change (run alt 2 (atL .D (L 1 (L k l)) r)).bind (run alt (2*k)) = _
    rw [clearBlock,Option.bind_some,ih]
    change some (atL .D l (rep [false,false] k (rep [false,false] 1 r))) = _
    rw [←rep_add,show k+1=Nat.succ k by omega]

theorem toggle (w : List Digit) :
    run alt 4 (low false w) = some (low true w) := by
  simp [low,Box33PrefixMacro.run,step,left,right]
theorem start (w : List Digit) :
    run alt 6 (low true w) = some (carry 0 w) := by
  simp [low,carry,cfg,Box33PrefixMacro.run,step,left,right]
theorem carry2 (k : Nat) (w : List Digit) :
    run alt 2 (carry k (.two::w)) = some (carry (k+1) w) := by rfl
theorem pre0 (l r : Stream) :
    run alt 3 (cfg .E l (word [false,false] r)) = some (atL .D l (word [false,true] r)) := by rfl
theorem pre1 (l r : Stream) :
    run alt 3 (cfg .E l (word [false,true] r)) = some (atL .D l (word [true,false] r)) := by rfl

theorem finish (k : Nat) (r : Stream) :
    run alt 1 (atL .D z (Z (k+1) r)) =
    some (⟨.E,z,false,push false (Z k r)⟩ : Config) := by
  simp [Box33PrefixMacro.run,step,atL,Z,right]

theorem carry0 (k : Nat) (w : List Digit) :
    run alt (3+2*(k+1)+1) (carry k (.zero::w)) =
    some (low false (List.replicate k .zero ++ .one::w)) := by
  rw [run_add _ (3+2*(k+1)) 1,run_add _ 3 (2*(k+1))]
  change ((run alt 3 (cfg .E (L (k+1) z) (word [false,false] (enc w)))).bind
    (run alt (2*(k+1)))).bind (run alt 1) = _
  rw [pre0,Option.bind_some,clearMany,Option.bind_some,finish]
  simp only [low,enc_zeroes,enc,code]

theorem carry1 (k : Nat) (w : List Digit) :
    run alt (3+2*(k+1)+1) (carry k (.one::w)) =
    some (low false (List.replicate k .zero ++ .two::w)) := by
  rw [run_add _ (3+2*(k+1)) 1,run_add _ 3 (2*(k+1))]
  change ((run alt 3 (cfg .E (L (k+1) z) (word [false,true] (enc w)))).bind
    (run alt (2*(k+1)))).bind (run alt 1) = _
  rw [pre1,Option.bind_some,clearMany,Option.bind_some,finish]
  simp only [low,enc_zeroes,enc,code]

inductive Safe : Config → Prop where
  | lo (b : Bool) (w : List Digit) : Safe (low b w)
  | ca (k : Nat) (w : List Digit) : Safe (carry k w)
theorem progress (c : Config) (hc : Safe c) :
    ∃ t c', 0<t ∧ run alt t c = some c' ∧ Safe c' := by
  cases hc with
  | lo b w =>
    cases b
    · exact ⟨4,_,by decide,toggle alt w,Safe.lo ..⟩
    · exact ⟨6,_,by decide,start alt w,Safe.ca ..⟩
  | ca k w =>
    cases w with
    | nil =>
      have h : carry k [] = carry k [.zero] := by unfold carry; rw [enc_nil]
      rw [h]
      exact ⟨_,_,by omega,carry0 alt k [],Safe.lo ..⟩
    | cons d w =>
      cases d
      · exact ⟨_,_,by omega,carry0 alt k w,Safe.lo ..⟩
      · exact ⟨_,_,by omega,carry1 alt k w,Safe.lo ..⟩
      · exact ⟨2,_,by decide,carry2 alt k w,Safe.ca ..⟩
theorem neverSafe (n : Nat) (c : Config) (hc : Safe c) :
    run alt n c ≠ none := by
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    intro h
    obtain ⟨t,c',ht,he,hc'⟩ := progress alt c hc
    by_cases hn : n≤t
    · rw [←show n+(t-n)=t by omega,run_add,h] at he
      contradiction
    · rw [←show t+(n-t)=n by omega,run_add,he,Option.bind_some] at h
      exact ih _ (by omega) _ hc' h

def blank : Config := ⟨.A,z,false,z⟩
theorem blankEntry : run alt 4 blank = some (low true []) := by
  simp [blank,low,enc,Box33PrefixMacro.run,step,left,right]
theorem neverBlank (n : Nat) : run alt n blank ≠ none := by
  intro h
  by_cases hn : n≤4
  · have he := blankEntry alt
    rw [←show n+(4-n)=4 by omega,run_add,h] at he
    contradiction
  · rw [←show 4+(n-4)=n by omega,run_add,blankEntry,Option.bind_some] at h
    exact neverSafe alt _ _ (Safe.lo true []) h

open BB6Coverage
open Box17 (index decode)
def codes (alt : Bool) : List (Fin 25) :=
  [8,15,11,1,1,13,18,if alt then 9 else 13,8,24,20,0]
def table (alt : Bool) : Machine := fun s => decode ((codes alt).getD (index s).val 0)
def partialTable (alt : Bool) : PartialMachine := fun s => some (table alt s)
theorem project_step (alt : Bool) (c : BB6Coverage.Config) :
    (rawStep (table alt) c).map Box33PrefixMacro.project = step alt (Box33PrefixMacro.project c) := by
  rw [Box33PrefixMacro.map_step]
  rcases c with ⟨s,p,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;> cases alt <;>
    simp only [readSlot,Box33Source.project,hb] <;> rfl
theorem compatible_never (alt : Bool) (m : Machine) (hm : compatible (partialTable alt) m) : NeverHalts m := by
  have he : m=table alt := funext fun s => hm s _ rfl
  rw [he]
  apply Box33PrefixMacro.sourceNever (table alt) (step alt) (project_step alt)
  intro n
  exact neverBlank alt n
#print axioms compatible_never
end BB6.Agent13.Box33D18V8Ternary
