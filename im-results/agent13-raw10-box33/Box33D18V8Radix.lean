import Box33PrefixMacro

namespace BB6.Agent13.Box33D18V8Radix
open C9Pair
open Box33BinaryCounter (zeros rep rep_add)
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

-- These indices are the first 22 entries in d18-candidate-parameters.json["8"]["missing"].
inductive Variant where
  | m0 | m1 | m2 | m3 | m4 | m5 | m6 | m7 | m8 | m9 | m10 | m11 | m12 | m13 | m14 | m15 | m16 | m17 | m18 | m19 | m20 | m21
  deriving DecidableEq

def step (v : Variant) (a1 e1 : Config → Option Config) (c : Config) : Option Config :=
  match c.q,c.a with
  | .A,false => some (right .B true c)
  | .A,true => 
    match v with
    | .m0 => none
    | .m1 => none
    | .m2 => none
    | .m3 => none
    | .m4 => none
    | .m5 => none
    | .m6 => none
    | .m7 => a1 c
    | .m8 => a1 c
    | .m9 => some (left .D true c)
    | .m10 => some (left .C true c)
    | .m11 => a1 c
    | .m12 => a1 c
    | .m13 => some (left .D false c)
    | .m14 => some (left .D false c)
    | .m15 => some (left .D false c)
    | .m16 => some (left .C false c)
    | .m17 => some (left .C false c)
    | .m18 => some (right .F false c)
    | .m19 => some (left .F false c)
    | .m20 => some (right .C false c)
    | .m21 => some (right .B true c)
  | .B,false => some (left .C true c)
  | .B,true => some (right .F true c)
  | .C,false => some (left .A false c)
  | .C,true => some (left .D false c)
  | .D,false => some (right .E false c)
  | .D,true => 
    match v with
    | .m0 => some (left .D false c)
    | .m1 => some (left .E false c)
    | .m2 => some (left .D false c)
    | .m3 => some (left .D false c)
    | .m4 => some (left .D false c)
    | .m5 => some (left .D false c)
    | .m6 => some (left .D false c)
    | .m7 => some (left .D false c)
    | .m8 => some (left .D false c)
    | .m9 => some (left .D false c)
    | .m10 => some (left .D false c)
    | .m11 => some (left .D false c)
    | .m12 => some (left .D false c)
    | .m13 => some (right .C true c)
    | .m14 => some (left .D false c)
    | .m15 => some (right .C true c)
    | .m16 => some (left .D false c)
    | .m17 => some (left .A false c)
    | .m18 => some (left .D false c)
    | .m19 => some (left .D false c)
    | .m20 => some (left .D false c)
    | .m21 => some (left .D false c)
  | .E,false => some (right .B true c)
  | .E,true => 
    match v with
    | .m0 => some (left .D false c)
    | .m1 => some (left .C false c)
    | .m2 => some (left .C false c)
    | .m3 => some (right .F false c)
    | .m4 => some (left .F false c)
    | .m5 => some (right .C false c)
    | .m6 => some (right .B true c)
    | .m7 => e1 c
    | .m8 => e1 c
    | .m9 => none
    | .m10 => none
    | .m11 => e1 c
    | .m12 => e1 c
    | .m13 => none
    | .m14 => none
    | .m15 => none
    | .m16 => none
    | .m17 => none
    | .m18 => none
    | .m19 => none
    | .m20 => none
    | .m21 => none
  | .F,false => 
    match v with
    | .m0 => some (left .E true c)
    | .m1 => some (left .E true c)
    | .m2 => some (left .E true c)
    | .m3 => some (left .E false c)
    | .m4 => some (left .E false c)
    | .m5 => some (left .E false c)
    | .m6 => some (left .E false c)
    | .m7 => some (left .D true c)
    | .m8 => some (left .D true c)
    | .m9 => some (right .C true c)
    | .m10 => some (right .C true c)
    | .m11 => some (left .C true c)
    | .m12 => some (left .C true c)
    | .m13 => some (left .C true c)
    | .m14 => some (left .A true c)
    | .m15 => some (left .A true c)
    | .m16 => some (left .A true c)
    | .m17 => some (left .A true c)
    | .m18 => some (left .A false c)
    | .m19 => some (left .A false c)
    | .m20 => some (left .A false c)
    | .m21 => some (left .A false c)
  | .F,true => 
    match v with
    | .m0 => some (right .A true c)
    | .m1 => some (right .A true c)
    | .m2 => some (right .A true c)
    | .m3 => some (right .A true c)
    | .m4 => some (right .A true c)
    | .m5 => some (right .A true c)
    | .m6 => some (right .A true c)
    | .m7 => some (right .E true c)
    | .m8 => some (right .A true c)
    | .m9 => some (right .E true c)
    | .m10 => some (right .E true c)
    | .m11 => some (right .E true c)
    | .m12 => some (right .A true c)
    | .m13 => some (right .E true c)
    | .m14 => some (right .E true c)
    | .m15 => some (right .E true c)
    | .m16 => some (right .E true c)
    | .m17 => some (right .E true c)
    | .m18 => some (right .E true c)
    | .m19 => some (right .E true c)
    | .m20 => some (right .E true c)
    | .m21 => some (right .E true c)

abbrev run (v : Variant) (a1 e1 : Config → Option Config) :=
  Box33PrefixMacro.run (step v a1 e1)

theorem run_add (v : Variant) (a1 e1 : Config → Option Config) (m n : Nat) (c : Config) :
    run v a1 e1 (m+n) c = (run v a1 e1 m c).bind (run v a1 e1 n) :=
  Box33PrefixMacro.run_add (step v a1 e1) m n c

def atL (q : Q) (l r : Stream) : Config := ⟨q,pop l,l 0,r⟩
def atScan (e : Bool) (l r : Stream) : Config := ⟨if e then .E else .A,l,false,r⟩
def pad (a b : Bool) (r : Stream) := push a (push b (push false r))

def enc : List (Bool × Bool) → Stream
  | [] => zeros
  | (a,b)::w => pad a b (enc w)

theorem enc_zeroes (k : Nat) (w : List (Bool × Bool)) :
    enc (List.replicate k (false,false) ++ w) = rep false (3*k) (enc w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,enc,ih,show 3*(k+1)=3*k+3 by omega]
    rfl

theorem enc_nil : enc [] = enc [(false,false)] := by
  simp [enc,pad,Box33BinaryCounter.zero_push]

def phase (e : Bool) (k : Nat) (w : List (Bool × Bool)) : Config :=
  atScan e (rep true (3*k) zeros) (enc w)

def blockCost : Variant → Nat
  | .m0 => 3
  | .m1 => 3
  | .m2 => 3
  | .m3 => 3
  | .m4 => 3
  | .m5 => 3
  | .m6 => 3
  | .m7 => 3
  | .m8 => 3
  | .m9 => 3
  | .m10 => 3
  | .m11 => 3
  | .m12 => 3
  | .m13 => 9
  | .m14 => 3
  | .m15 => 9
  | .m16 => 3
  | .m17 => 3
  | .m18 => 3
  | .m19 => 3
  | .m20 => 3
  | .m21 => 3

def preCost : Variant → Nat
  | .m0 => 5
  | .m1 => 5
  | .m2 => 5
  | .m3 => 9
  | .m4 => 9
  | .m5 => 9
  | .m6 => 7
  | .m7 => 5
  | .m8 => 5
  | .m9 => 7
  | .m10 => 7
  | .m11 => 5
  | .m12 => 5
  | .m13 => 7
  | .m14 => 5
  | .m15 => 7
  | .m16 => 5
  | .m17 => 5
  | .m18 => 9
  | .m19 => 9
  | .m20 => 9
  | .m21 => 7

def nextE : Variant → Bool
  | .m0 => false
  | .m1 => false
  | .m2 => false
  | .m3 => false
  | .m4 => false
  | .m5 => false
  | .m6 => false
  | .m7 => true
  | .m8 => false
  | .m9 => true
  | .m10 => true
  | .m11 => true
  | .m12 => false
  | .m13 => true
  | .m14 => true
  | .m15 => true
  | .m16 => true
  | .m17 => true
  | .m18 => true
  | .m19 => true
  | .m20 => true
  | .m21 => true

variable (v : Variant) (a1 e1 : Config → Option Config)

-- Exact local excursion, with arbitrary unread right tail and arbitrary left tail.
theorem clearBlock (l r : Stream) :
    run v a1 e1 (blockCost v)
      (atL .D (rep true 3 l) (push false r)) =
    some (atL .D l (push false (rep false 3 r))) := by
  cases v <;> rfl

theorem clearMany (k : Nat) (l r : Stream) :
    run v a1 e1 (blockCost v*k)
      (atL .D (rep true (3*k) l) (push false r)) =
    some (atL .D l (push false (rep false (3*k) r))) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [show blockCost v*(k+1)=blockCost v+blockCost v*k by
          simp [Nat.mul_succ,Nat.add_comm],run_add]
    rw [show 3*(k+1)=3+3*k by omega,rep_add true 3 (3*k)]
    rw [clearBlock,Option.bind_some,ih,←rep_add]
    rw [show 3*k+3=3+3*k by omega]

theorem pre0 (e b : Bool) (l r : Stream) :
    run v a1 e1 3 (atScan e l (pad false b r)) =
    some (atL .D l (push false (pad true b r))) := by
  cases e <;> rfl

theorem pre10 (e : Bool) (l r : Stream) :
    run v a1 e1 (preCost v) (atScan e l (pad true false r)) =
    some (atL .D l (push false (pad false true r))) := by
  cases v <;> cases e <;> rfl

theorem finish (k : Nat) (r : Stream) :
    run v a1 e1 1 (atL .D zeros (push false (rep false (3*k) r))) =
    some (atScan true zeros (rep false (3*k) r)) := by
  simp [Box33PrefixMacro.run,step,atL,atScan,right,Box33BinaryCounter.zero_push]

theorem carry0 (e : Bool) (k : Nat) (b : Bool) (w : List (Bool × Bool)) :
    run v a1 e1 (3+blockCost v*k+1) (phase e k ((false,b)::w)) =
    some (phase true 0 (List.replicate k (false,false) ++ (true,b)::w)) := by
  rw [run_add _ _ _ (3+blockCost v*k) 1,run_add _ _ _ 3 (blockCost v*k)]
  change ((run v a1 e1 3 (atScan e (rep true (3*k) zeros) (pad false b (enc w)))).bind
    (run v a1 e1 (blockCost v*k))).bind (run v a1 e1 1) = _
  rw [pre0,Option.bind_some,clearMany,Option.bind_some,finish]
  simp only [phase,enc_zeroes,enc,rep,Nat.mul_zero]

theorem carry10 (e : Bool) (k : Nat) (w : List (Bool × Bool)) :
    run v a1 e1 (preCost v+blockCost v*k+1) (phase e k ((true,false)::w)) =
    some (phase true 0 (List.replicate k (false,false) ++ (false,true)::w)) := by
  rw [run_add _ _ _ (preCost v+blockCost v*k) 1,run_add _ _ _ (preCost v) (blockCost v*k)]
  change ((run v a1 e1 (preCost v) (atScan e (rep true (3*k) zeros) (pad true false (enc w)))).bind
    (run v a1 e1 (blockCost v*k))).bind (run v a1 e1 1) = _
  rw [pre10,Option.bind_some,clearMany,Option.bind_some,finish]
  simp only [phase,enc_zeroes,enc,rep,Nat.mul_zero]

theorem carry11 (e : Bool) (k : Nat) (w : List (Bool × Bool)) :
    run v a1 e1 3 (phase e k ((true,true)::w)) =
    some (phase (nextE v) (k+1) w) := by
  unfold phase
  rw [show 3*(k+1)=3+3*k by omega,rep_add true 3 (3*k)]
  cases v <;> cases e <;> rfl

theorem progress (e : Bool) (k : Nat) (w : List (Bool × Bool)) :
    ∃ t e' k' w', 0<t ∧ run v a1 e1 t (phase e k w) = some (phase e' k' w') := by
  cases w with
  | nil =>
    have h : phase e k [] = phase e k [(false,false)] := by unfold phase; rw [enc_nil]
    rw [h]
    exact ⟨_,_,_,_,by omega,carry0 v a1 e1 e k false []⟩
  | cons ab w =>
    rcases ab with ⟨a,b⟩
    cases a
    · exact ⟨_,_,_,_,by omega,carry0 v a1 e1 e k b w⟩
    · cases b
      · exact ⟨_,_,_,_,by omega,carry10 v a1 e1 e k w⟩
      · exact ⟨_,_,_,_,by omega,carry11 v a1 e1 e k w⟩

theorem neverPhase (n : Nat) (e : Bool) (k : Nat) (w : List (Bool × Bool)) :
    run v a1 e1 n (phase e k w) ≠ none := by
  induction n using Nat.strongRecOn generalizing e k w with
  | ind n ih =>
    intro h
    obtain ⟨t,e',k',w',ht,he⟩ := progress v a1 e1 e k w
    by_cases hn : n≤t
    · rw [←show n+(t-n)=t by omega,run_add,h] at he
      contradiction
    · rw [←show t+(n-t)=n by omega,run_add,he,Option.bind_some] at h
      exact ih _ (by omega) _ _ _ h

theorem neverBlank (n : Nat) : run v a1 e1 n (⟨.A,zeros,false,zeros⟩ : Config) ≠ none := by
  exact neverPhase v a1 e1 n false 0 []

open BB6Coverage
open Box17 (index decode)

def codes : Variant → List (Option (Fin 25))
  | .m0 => [some 8,some 0,some 11,some 24,some 1,some 13,some 18,some 13,some 8,some 13,some 19,some 4]
  | .m1 => [some 8,some 0,some 11,some 24,some 1,some 13,some 18,some 17,some 8,some 9,some 19,some 4]
  | .m2 => [some 8,some 0,some 11,some 24,some 1,some 13,some 18,some 13,some 8,some 9,some 19,some 4]
  | .m3 => [some 8,some 0,some 11,some 24,some 1,some 13,some 18,some 13,some 8,some 22,some 17,some 4]
  | .m4 => [some 8,some 0,some 11,some 24,some 1,some 13,some 18,some 13,some 8,some 21,some 17,some 4]
  | .m5 => [some 8,some 0,some 11,some 24,some 1,some 13,some 18,some 13,some 8,some 10,some 17,some 4]
  | .m6 => [some 8,some 0,some 11,some 24,some 1,some 13,some 18,some 13,some 8,some 8,some 17,some 4]
  | .m7 => [some 8,none,some 11,some 24,some 1,some 13,some 18,some 13,some 8,none,some 15,some 20]
  | .m8 => [some 8,none,some 11,some 24,some 1,some 13,some 18,some 13,some 8,none,some 15,some 4]
  | .m9 => [some 8,some 15,some 11,some 24,some 1,some 13,some 18,some 13,some 8,some 0,some 12,some 20]
  | .m10 => [some 8,some 11,some 11,some 24,some 1,some 13,some 18,some 13,some 8,some 0,some 12,some 20]
  | .m11 => [some 8,none,some 11,some 24,some 1,some 13,some 18,some 13,some 8,none,some 11,some 20]
  | .m12 => [some 8,none,some 11,some 24,some 1,some 13,some 18,some 13,some 8,none,some 11,some 4]
  | .m13 => [some 8,some 13,some 11,some 24,some 1,some 13,some 18,some 12,some 8,some 0,some 11,some 20]
  | .m14 => [some 8,some 13,some 11,some 24,some 1,some 13,some 18,some 13,some 8,some 0,some 3,some 20]
  | .m15 => [some 8,some 13,some 11,some 24,some 1,some 13,some 18,some 12,some 8,some 0,some 3,some 20]
  | .m16 => [some 8,some 9,some 11,some 24,some 1,some 13,some 18,some 13,some 8,some 0,some 3,some 20]
  | .m17 => [some 8,some 9,some 11,some 24,some 1,some 13,some 18,some 1,some 8,some 0,some 3,some 20]
  | .m18 => [some 8,some 22,some 11,some 24,some 1,some 13,some 18,some 13,some 8,some 0,some 1,some 20]
  | .m19 => [some 8,some 21,some 11,some 24,some 1,some 13,some 18,some 13,some 8,some 0,some 1,some 20]
  | .m20 => [some 8,some 10,some 11,some 24,some 1,some 13,some 18,some 13,some 8,some 0,some 1,some 20]
  | .m21 => [some 8,some 8,some 11,some 24,some 1,some 13,some 18,some 13,some 8,some 0,some 1,some 20]

def partialTable (v : Variant) : PartialMachine := fun s => (codes v |>.getD (index s).val none).map decode

abbrev project := Box33Source.project false
def unknown (mv : Option Move) (c : C9Pair.Config) : Option C9Pair.Config :=
  mv.map fun x => if x.right then C9Pair.right (Box33Source.q false x.next) x.write c
                    else C9Pair.left (Box33Source.q false x.next) x.write c

theorem map_step (m : Machine) (c : BB6Coverage.Config) :
    (rawStep m c).map project = unknown (m (readSlot c)) (project c) := by
  unfold rawStep unknown
  cases ht : m (readSlot c) with
  | none => rfl
  | some mv => simp only [Option.map_some,Box33Source.project_applyMove]

theorem project_step (v : Variant) (m : Machine) (hm : compatible (partialTable v) m)
    (c : BB6Coverage.Config) :
    (rawStep m c).map project =
      step v (unknown (m (0,true))) (unknown (m (4,true))) (project c) := by
  rw [map_step]
  rcases c with ⟨s,p,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  cases v with
  | m0 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h1 := hm (0,true) (decode 0) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 13) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h9 := hm (4,true) (decode 13) (by decide)
    have h10 := hm (5,false) (decode 19) (by decide)
    have h11 := hm (5,true) (decode 4) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] <;> rfl
  | m1 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h1 := hm (0,true) (decode 0) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 17) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h9 := hm (4,true) (decode 9) (by decide)
    have h10 := hm (5,false) (decode 19) (by decide)
    have h11 := hm (5,true) (decode 4) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] <;> rfl
  | m2 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h1 := hm (0,true) (decode 0) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 13) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h9 := hm (4,true) (decode 9) (by decide)
    have h10 := hm (5,false) (decode 19) (by decide)
    have h11 := hm (5,true) (decode 4) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] <;> rfl
  | m3 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h1 := hm (0,true) (decode 0) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 13) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h9 := hm (4,true) (decode 22) (by decide)
    have h10 := hm (5,false) (decode 17) (by decide)
    have h11 := hm (5,true) (decode 4) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] <;> rfl
  | m4 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h1 := hm (0,true) (decode 0) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 13) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h9 := hm (4,true) (decode 21) (by decide)
    have h10 := hm (5,false) (decode 17) (by decide)
    have h11 := hm (5,true) (decode 4) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] <;> rfl
  | m5 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h1 := hm (0,true) (decode 0) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 13) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h9 := hm (4,true) (decode 10) (by decide)
    have h10 := hm (5,false) (decode 17) (by decide)
    have h11 := hm (5,true) (decode 4) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] <;> rfl
  | m6 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h1 := hm (0,true) (decode 0) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 13) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h9 := hm (4,true) (decode 8) (by decide)
    have h10 := hm (5,false) (decode 17) (by decide)
    have h11 := hm (5,true) (decode 4) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] <;> rfl
  | m7 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 13) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h10 := hm (5,false) (decode 15) (by decide)
    have h11 := hm (5,true) (decode 20) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h2,h3,h4,h5,h6,h7,h8,h10,h11] <;> rfl
  | m8 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 13) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h10 := hm (5,false) (decode 15) (by decide)
    have h11 := hm (5,true) (decode 4) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h2,h3,h4,h5,h6,h7,h8,h10,h11] <;> rfl
  | m9 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h1 := hm (0,true) (decode 15) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 13) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h9 := hm (4,true) (decode 0) (by decide)
    have h10 := hm (5,false) (decode 12) (by decide)
    have h11 := hm (5,true) (decode 20) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] <;> rfl
  | m10 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h1 := hm (0,true) (decode 11) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 13) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h9 := hm (4,true) (decode 0) (by decide)
    have h10 := hm (5,false) (decode 12) (by decide)
    have h11 := hm (5,true) (decode 20) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] <;> rfl
  | m11 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 13) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h10 := hm (5,false) (decode 11) (by decide)
    have h11 := hm (5,true) (decode 20) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h2,h3,h4,h5,h6,h7,h8,h10,h11] <;> rfl
  | m12 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 13) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h10 := hm (5,false) (decode 11) (by decide)
    have h11 := hm (5,true) (decode 4) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h2,h3,h4,h5,h6,h7,h8,h10,h11] <;> rfl
  | m13 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h1 := hm (0,true) (decode 13) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 12) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h9 := hm (4,true) (decode 0) (by decide)
    have h10 := hm (5,false) (decode 11) (by decide)
    have h11 := hm (5,true) (decode 20) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] <;> rfl
  | m14 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h1 := hm (0,true) (decode 13) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 13) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h9 := hm (4,true) (decode 0) (by decide)
    have h10 := hm (5,false) (decode 3) (by decide)
    have h11 := hm (5,true) (decode 20) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] <;> rfl
  | m15 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h1 := hm (0,true) (decode 13) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 12) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h9 := hm (4,true) (decode 0) (by decide)
    have h10 := hm (5,false) (decode 3) (by decide)
    have h11 := hm (5,true) (decode 20) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] <;> rfl
  | m16 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h1 := hm (0,true) (decode 9) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 13) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h9 := hm (4,true) (decode 0) (by decide)
    have h10 := hm (5,false) (decode 3) (by decide)
    have h11 := hm (5,true) (decode 20) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] <;> rfl
  | m17 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h1 := hm (0,true) (decode 9) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 1) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h9 := hm (4,true) (decode 0) (by decide)
    have h10 := hm (5,false) (decode 3) (by decide)
    have h11 := hm (5,true) (decode 20) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] <;> rfl
  | m18 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h1 := hm (0,true) (decode 22) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 13) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h9 := hm (4,true) (decode 0) (by decide)
    have h10 := hm (5,false) (decode 1) (by decide)
    have h11 := hm (5,true) (decode 20) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] <;> rfl
  | m19 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h1 := hm (0,true) (decode 21) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 13) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h9 := hm (4,true) (decode 0) (by decide)
    have h10 := hm (5,false) (decode 1) (by decide)
    have h11 := hm (5,true) (decode 20) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] <;> rfl
  | m20 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h1 := hm (0,true) (decode 10) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 13) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h9 := hm (4,true) (decode 0) (by decide)
    have h10 := hm (5,false) (decode 1) (by decide)
    have h11 := hm (5,true) (decode 20) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] <;> rfl
  | m21 =>
    have h0 := hm (0,false) (decode 8) (by decide)
    have h1 := hm (0,true) (decode 8) (by decide)
    have h2 := hm (1,false) (decode 11) (by decide)
    have h3 := hm (1,true) (decode 24) (by decide)
    have h4 := hm (2,false) (decode 1) (by decide)
    have h5 := hm (2,true) (decode 13) (by decide)
    have h6 := hm (3,false) (decode 18) (by decide)
    have h7 := hm (3,true) (decode 13) (by decide)
    have h8 := hm (4,false) (decode 8) (by decide)
    have h9 := hm (4,true) (decode 0) (by decide)
    have h10 := hm (5,false) (decode 1) (by decide)
    have h11 := hm (5,true) (decode 20) (by decide)
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> cases hb : t p <;>
      simp only [readSlot,Box33Source.project,hb,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] <;> rfl

theorem compatible_never (v : Variant) (m : Machine) (hm : compatible (partialTable v) m) : NeverHalts m := by
  apply Box33PrefixMacro.sourceNever m (step v (unknown (m (0,true))) (unknown (m (4,true)))) (project_step v m hm)
  intro n
  exact neverBlank v _ _ n

#print axioms neverBlank
#print axioms compatible_never
end BB6.Agent13.Box33D18V8Radix
