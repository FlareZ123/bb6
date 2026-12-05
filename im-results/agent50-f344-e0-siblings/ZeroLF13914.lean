import SweepPumping
/- The exact same digit-tree rewrite rules as ZeroRD2273 hold for this E0 variant.
   All primitive macro equalities are independently kernel-checked on the new table.
   Only the E0 transition and authentic blank entry time change. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50ZeroLF13914
open BB6Coverage BB6Coverage.Agent31Pump

/-- 1RB0RC0LA---1LD1RD1LE1RA0LF0LF1RC0LF. B1 is not defined. -/
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨false,false,5⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,2⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

abbrev Z (n : Nat) : List Bool := rep [false] n
abbrev O (n : Nat) : List Bool := rep [true] n
abbrev F (l z : List Bool) : Z0 := ⟨5,l,false::z⟩
def block (n : Nat) (L : List Bool) : List Bool := false :: (O n ++ L)

/-- Positive finite primitive execution, on the partial table itself. -/
def Step (a b : Z0) : Prop := ∃ k : Nat, 0 < k ∧ run0 table k a = some b
def Path (a b : Z0) : Prop := ∃ k : Nat, run0 table k a = some b

theorem stepOf {k : Nat} {a b : Z0} (hp : 0 < k)
    (h : run0 table k a = some b) : Step a b := ⟨k,hp,h⟩
theorem Step.trans {a b c : Z0} (h : Step a b) (g : Step b c) : Step a c := by
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨k,hk,g⟩ := g
  exact ⟨n+k,by omega,join0 h g⟩
theorem Step.thenPath {a b c : Z0} (h : Step a b) (g : Path b c) : Step a c := by
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨k,g⟩ := g
  exact ⟨n+k,by omega,join0 h g⟩
theorem Path.trans {a b c : Z0} (h : Path a b) (g : Path b c) : Path a c := by
  obtain ⟨n,h⟩ := h
  obtain ⟨k,g⟩ := g
  exact ⟨n+k,join0 h g⟩

/- All finite macro checks are definitional equalities with arbitrary
   untouched tails; no finite list of samples is a proof premise. -/
theorem inc0 (L R : List Bool) :
    Step (F (false::L) ([true,false]++R)) (F (false::true::L) (true::R)) :=
  stepOf (k:=7) (by decide) (by rfl)
theorem inc2 (L R : List Bool) :
    Step (F (false::L) (O 7++false::R))
      (F (block 2 (block 2 (false::true::L))) (true::R)) :=
  stepOf (k:=13) (by decide) (by rfl)
theorem trip (L R : List Bool) :
    Step (F (false::L) ([true,true,true,false]++R))
      (F (false::true::L) ([false,true,true]++R)) :=
  stepOf (k:=11) (by decide) (by rfl)
theorem term0 (L : List Bool) :
    Step (F (false::L) (O 5))
      (F (block 2 (false::true::L)) [false,true,true]) :=
  stepOf (k:=16) (by decide) (by rfl)
theorem term2 (L : List Bool) :
    Step (F (false::L) (O 9))
      (F (block 2 (block 2 (false::true::L))) [false,true,true]) :=
  stepOf (k:=17) (by decide) (by rfl)
theorem initPush (R : List Bool) :
    Step (F [] (O 4++false::R)) (F (block 2 (block 1 [])) (true::R)) :=
  stepOf (k:=10) (by decide) (by rfl)
theorem popEmpty (R : List Bool) :
    Step (F [] (false::R)) (F [] ([true,true]++R)) :=
  stepOf (k:=7) (by decide) (by rfl)
theorem popStart (L R : List Bool) :
    run0 table 7 (F (false::L) (false::R)) = some (F L ([true,true]++R)) := by rfl
theorem popOne (L R : List Bool) :
    run0 table 1 (F (true::L) R) = some (F L (false::R)) := by rfl

theorem popSweep (n : Nat) (L R : List Bool) :
    run0 table n (F (O n++L) R) = some (F L (Z n++R)) := by
  have H := sweepL table 5 [] [false] [true] [false] 1
    (fun l r => popOne l r) n L R
  simpa only [List.cons_append,List.nil_append,Nat.zero_add,Nat.one_mul,List.nil_append,List.singleton_append,List.cons_append] using H

theorem pop (a : Nat) (L R : List Bool) :
    Step (F (block a L) (false::R)) (F L (Z a++[true,true]++R)) := by
  apply stepOf (k:=7+a) (by omega)
  simpa only [List.cons_append,List.nil_append,Nat.zero_add,block,List.append_assoc] using
    join0 (popStart (O a++L) R) (popSweep a L ([true,true]++R))

theorem incBlock (a : Nat) (L R : List Bool) :
    Step (F (block a L) (true::false::R)) (F (block (a+1) L) (true::R)) := by
  simpa only [List.cons_append,List.nil_append,Nat.zero_add,block,rep,List.singleton_append] using inc0 (O a++L) R

/-- Consume an arbitrary zero run after the leading one, pushing its
    length into the top unary block without touching the suffix. -/
theorem incZeros (g a : Nat) (L R : List Bool) :
    Path (F (block a L) (true::(Z g++R)))
      (F (block (a+g) L) (true::R)) := by
  induction g generalizing a with
  | zero => exact ⟨0,by simp [rep,run0]⟩
  | succ g ih =>
    obtain ⟨k,_,h⟩ := incBlock a L (Z g++R)
    obtain ⟨j,hj⟩ := ih (a+1)
    refine ⟨k+j,?_⟩
    simpa only [List.cons_append,List.nil_append,Nat.zero_add,rep,List.singleton_append,show a+1+g=a+(g+1) by omega]
      using join0 h hj

/-- Gaps use g+1 zeros so positivity is intrinsic. -/
inductive Tree where
  | t0 | t1 | t2
  | d0 (g : Nat) (t : Tree)
  | d1 (g : Nat) (t : Tree)

def enc : Tree → List Bool
  | .t0 => O 4
  | .t1 => [true,true,false,true,true,true,true]
  | .t2 => O 8
  | .d0 g t => [true,true,false,true,true] ++ Z (g+1) ++ enc t
  | .d1 g t => O 6 ++ Z (g+1) ++ enc t

def next : Tree → Tree
  | .t0 => .t1
  | .t1 => .t2
  | .t2 => .d0 0 .t0
  | .d0 g t => .d1 g t
  | .d1 g t => .d0 (g+1) (next t)

/-- Scan any finite digit tree, consume exactly the top unary block,
    and increment the digit tree. The stack suffix is arbitrary. -/
theorem scan (t : Tree) (a : Nat) (L : List Bool) :
    Step (F (block a L) (true::enc t))
      (F L (Z (a+1)++enc (next t))) := by
  induction t generalizing a L with
  | t0 =>
    have h0 := term0 (O a++L)
    have h1 := pop 2 (block (a+1) L) [true,true]
    have h2 := pop (a+1) L [false,true,true,true,true]
    have h0' : Step (F (block a L) (true::enc .t0))
      (F (block 2 (block (a+1) L)) [false,true,true]) := by
      simpa only [List.cons_append,List.nil_append,Nat.zero_add,enc,block,rep,List.singleton_append] using h0
    simpa only [List.cons_append,List.nil_append,Nat.zero_add,enc,next,rep,List.append_assoc] using h0'.trans (h1.trans h2)
  | t1 =>
    have h0 := trip (O a++L) [true,true,true,true]
    have h1 := pop (a+1) L (O 6)
    have h0' : Step (F (block a L) (true::enc .t1))
      (F (block (a+1) L) (false::O 6)) := by
      simpa only [List.cons_append,List.nil_append,Nat.zero_add,enc,block,rep,List.singleton_append] using h0
    have H := h0'.trans h1
    simpa only [List.cons_append,List.nil_append,Nat.zero_add,enc,next,rep,List.singleton_append,List.append_assoc] using H
  | t2 =>
    have h0 := term2 (O a++L)
    have h1 := pop 2 (block 2 (block (a+1) L)) [true,true]
    have h2 := pop 2 (block (a+1) L) [false,true,true,true,true]
    have h3 := pop (a+1) L [false,true,true,false,true,true,true,true]
    have h0' : Step (F (block a L) (true::enc .t2))
      (F (block 2 (block 2 (block (a+1) L))) [false,true,true]) := by
      simpa only [List.cons_append,List.nil_append,Nat.zero_add,enc,block,rep,List.singleton_append] using h0
    simpa only [List.cons_append,List.nil_append,Nat.zero_add,enc,next,rep,List.append_assoc] using h0'.trans (h1.trans (h2.trans h3))
  | d0 g t ih =>
    have h0 := trip (O a++L) ([true,true]++Z (g+1)++enc t)
    have h1 := pop (a+1) L (O 4++Z (g+1)++enc t)
    have h0' : Step (F (block a L) (true::enc (.d0 g t)))
      (F (block (a+1) L) (false::(O 4++Z (g+1)++enc t))) := by
      simpa only [List.cons_append,List.nil_append,Nat.zero_add,enc,block,rep,List.singleton_append,List.append_assoc] using h0
    have H := h0'.trans h1
    simpa only [List.cons_append,List.nil_append,Nat.zero_add,enc,next,rep,List.singleton_append,List.append_assoc] using H
  | d1 g t ih =>
    have h0 := inc2 (O a++L) (Z g++enc t)
    have h0' : Step (F (block a L) (true::enc (.d1 g t)))
      (F (block 2 (block 2 (block (a+1) L))) (true::(Z g++enc t))) := by
      simpa only [List.cons_append,List.nil_append,Nat.zero_add,enc,block,rep,List.singleton_append,List.append_assoc] using h0
    have h1 := incZeros g 2 (block 2 (block (a+1) L)) (enc t)
    have h2 := ih (2+g) (block 2 (block (a+1) L))
    have h3 := pop 2 (block (a+1) L) (Z (g+2)++enc (next t))
    have h2' : Step (F (block (2+g) (block 2 (block (a+1) L))) (true::enc t))
      (F (block 2 (block (a+1) L)) (false::(Z (g+2)++enc (next t)))) := by
      rw [show 2+g+1=(g+2)+1 by omega] at h2
      simpa only [List.cons_append,List.nil_append,Nat.zero_add,rep,List.singleton_append,List.append_assoc] using h2
    have h4 := pop (a+1) L ([false,true,true]++Z (g+2)++enc (next t))
    have H := (h0'.thenPath h1).trans (h2'.trans (h3.trans h4))
    simpa only [List.cons_append,List.nil_append,Nat.zero_add,enc,next,rep,List.append_assoc] using H

def home (n : Nat) (t : Tree) : Z0 :=
  F [] (O 4++Z (n+1)++enc t)

/-- Canonical return: increase the external gap and advance the tree. -/
theorem advance (n : Nat) (t : Tree) :
    Step (home n t) (home (n+1) (next t)) := by
  have h0 : Step (home n t) (F (block 2 (block 1 [])) (true::(Z n++enc t))) := by
    simpa only [List.cons_append,List.nil_append,Nat.zero_add,home,rep,List.singleton_append,List.append_assoc] using
      initPush (Z n++enc t)
  have h1 := incZeros n 2 (block 1 []) (enc t)
  have h2 := scan t (2+n) (block 1 [])
  have h2' : Step (F (block (2+n) (block 1 [])) (true::enc t))
    (F (block 1 []) (false::(Z (n+2)++enc (next t)))) := by
    rw [show 2+n+1=(n+2)+1 by omega] at h2
    simpa only [List.cons_append,List.nil_append,Nat.zero_add,rep,List.singleton_append,List.append_assoc] using h2
  have h3 := pop 1 [] (Z (n+2)++enc (next t))
  have h4 := popEmpty ([true,true]++Z (n+2)++enc (next t))
  have H := (h0.thenPath h1).trans (h2'.trans (h3.trans h4))
  simpa only [List.cons_append,List.nil_append,Nat.zero_add,home,rep,List.singleton_append,List.append_assoc] using H

theorem first : run0 table 72 ⟨0,[],[]⟩ = some (home 0 .t0) := by decide

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k : Nat, ∃ t n d, k ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some (home n d) := by
    intro k
    induction k with
    | zero => exact ⟨72,0,.t0,by omega,first⟩
    | succ k ih =>
      obtain ⟨t,n,d,ht,hr⟩ := ih
      obtain ⟨c,hc,he⟩ := advance n d
      exact ⟨t+c,n+1,next d,by omega,join0 hr he⟩
  intro n
  obtain ⟨t,k,d,ht,hr⟩ := arbitrary n
  have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some (home k d) :=
    (run_project table t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms scan
#print axioms advance
#print axioms never
end BB6.Agent50ZeroLF13914
