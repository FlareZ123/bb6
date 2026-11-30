import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent20Raw132LDLECarry
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- Three residual cylinders of Raw132/E0=1LD/E1=1LE.
    r21 has B1 and F0 unassigned; r44 has F0 unassigned;
    r11861 has B1 unassigned. -/
inductive Variant where
  | r21 | r44 | r11861
  deriving DecidableEq, Repr

def table : Variant → PartialMachine
  | .r21 => fun s =>
    match s.1.val, s.2 with
    | 0, false => some (some ⟨true,true,1⟩)
    | 0, true => some (some ⟨false,false,0⟩)
    | 1, false => some (some ⟨true,true,2⟩)
    | 2, false => some (some ⟨false,true,3⟩)
    | 2, true => some (some ⟨false,true,5⟩)
    | 3, false => some (some ⟨false,true,4⟩)
    | 3, true => some (some ⟨false,false,0⟩)
    | 4, false => some (some ⟨true,false,3⟩)
    | 4, true => some (some ⟨true,false,4⟩)
    | 5, true => some (some ⟨false,true,3⟩)
    | _, _ => none
  | .r44 => fun s =>
    match s.1.val, s.2 with
    | 0, false => some (some ⟨true,true,1⟩)
    | 0, true => some (some ⟨false,false,0⟩)
    | 1, false => some (some ⟨true,true,2⟩)
    | 1, true => some (some ⟨false,true,2⟩)
    | 2, false => some (some ⟨false,true,3⟩)
    | 2, true => some (some ⟨true,true,5⟩)
    | 3, false => some (some ⟨false,true,4⟩)
    | 3, true => some (some ⟨false,false,0⟩)
    | 4, false => some (some ⟨true,false,3⟩)
    | 4, true => some (some ⟨true,false,4⟩)
    | 5, true => some (some ⟨false,false,1⟩)
    | _, _ => none
  | .r11861 => fun s =>
    match s.1.val, s.2 with
    | 0, false => some (some ⟨true,true,1⟩)
    | 0, true => some (some ⟨false,true,3⟩)
    | 1, false => some (some ⟨true,true,2⟩)
    | 2, false => some (some ⟨false,true,3⟩)
    | 2, true => some (some ⟨false,true,0⟩)
    | 3, false => some (some ⟨false,true,4⟩)
    | 3, true => some (some ⟨false,false,5⟩)
    | 4, false => some (some ⟨true,false,3⟩)
    | 4, true => some (some ⟨true,false,4⟩)
    | 5, false => some (some ⟨true,true,1⟩)
    | 5, true => some (some ⟨false,false,5⟩)
    | _, _ => none

def left : Variant → Fin 6
  | .r11861 => 5
  | _ => 0

def triple : List Bool := [true,true,true]
def block : List Bool := [true,true,false]
def frame : List Bool := [false,true,false]
def z2 : List Bool := [false,false]
def z4 : List Bool := [false,false,false,false]
def z5 : List Bool := [false,false,false,false,false]
def z6 : List Bool := [false,false,false,false,false,false]
def z7 : List Bool := [false,false,false,false,false,false,false]
def z10 : List Bool := [false,false,false,false,false,false,false,false,false,false]
def z12 : List Bool := [false,false,false,false,false,false,false,false,false,false,false,false]
def ones4 : List Bool := [true,true,true,true]
def ones12 : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true]

/-- A finite recursively encoded counter tail. Width n represents 3(n+1)
    ones in low/bridge and 3(n+1)+1 in long/carry. -/
inductive Word where
  | empty
  | short
  | low (n : Nat) (w : Word)
  | bridge (n : Nat) (w : Word)
  | long (n : Nat) (w : Word)
  | carry (n : Nat) (w : Word)
  deriving Repr

def encode : Word → List Bool
  | .empty => []
  | .short => z2 ++ ones4
  | .low n w => z12 ++ triple ++ rep triple n ++ encode w
  | .bridge n w => z2 ++ ones4 ++ z7 ++ triple ++ rep triple n ++ encode w
  | .long n w => z10 ++ ones4 ++ rep triple n ++ encode w
  | .carry n w => z2 ++ ones4 ++ z5 ++ ones4 ++ rep triple n ++ encode w

/-- Recursive carry on a finite word, extending at the empty suffix. -/
def next : Word → Word
  | .empty => .short
  | .short => .long 0 .empty
  | .low n w => .bridge n w
  | .bridge n w => .long (n+1) w
  | .long n w => .carry n w
  | .carry n w => .low n (next w)

def entryCost : Variant → Nat
  | .r44 => 70
  | _ => 64

def pushCost : Variant → Nat
  | .r44 => 7
  | _ => 5

def stopCost : Variant → Nat
  | .r44 => 37
  | _ => 35

def mergeCost : Variant → Nat
  | .r44 => 97
  | _ => 89

def carryCost : Variant → Nat
  | .r44 => 76
  | _ => 68

def firstCost : Variant → Nat
  | .r44 => 126
  | _ => 118

theorem entry (v : Variant) (R : List Bool) :
    run0 (table v) (entryCost v) ⟨left v,[],z6 ++ R⟩ =
      some ⟨1,frame ++ block ++ ones4,R⟩ := by cases v <;> rfl

theorem push (v : Variant) (L R : List Bool) :
    run0 (table v) (pushCost v) ⟨1,frame ++ L,triple ++ R⟩ =
      some ⟨1,frame ++ block ++ L,R⟩ := by cases v <;> rfl

theorem pop (v : Variant) (L R : List Bool) :
    run0 (table v) 15 ⟨left v,block ++ L,z2 ++ R⟩ =
      some ⟨left v,L,z2 ++ triple ++ R⟩ := by cases v <;> rfl

theorem clear4 (v : Variant) (L R : List Bool) :
    run0 (table v) 4 ⟨left v,ones4 ++ L,R⟩ =
      some ⟨left v,L,z4 ++ R⟩ := by cases v <;> rfl

theorem clear12 (v : Variant) (L R : List Bool) :
    run0 (table v) 12 ⟨left v,ones12 ++ L,R⟩ =
      some ⟨left v,L,z12 ++ R⟩ := by cases v <;> rfl

theorem stop (v : Variant) (L R : List Bool) :
    run0 (table v) (stopCost v) ⟨1,frame ++ L,z5 ++ R⟩ =
      some ⟨left v,L,z4 ++ ones4 ++ R⟩ := by cases v <;> rfl

theorem stopEmpty (v : Variant) (L : List Bool) :
    run0 (table v) (stopCost v) ⟨1,frame ++ L,[]⟩ =
      some ⟨left v,L,z2 ++ encode .short⟩ := by cases v <;> rfl

theorem stopShort (v : Variant) (L : List Bool) :
    run0 (table v) (mergeCost v) ⟨1,frame ++ L,encode .short⟩ =
      some ⟨left v,L,z2 ++ encode (.long 0 .empty)⟩ := by cases v <;> rfl

theorem merge (v : Variant) (L R : List Bool) :
    run0 (table v) (mergeCost v) ⟨1,frame ++ L,z2 ++ ones4 ++ z7 ++ R⟩ =
      some ⟨left v,L,z2 ++ z10 ++ ones4 ++ R⟩ := by cases v <;> rfl

theorem carryEntry (v : Variant) (L R : List Bool) :
    run0 (table v) (carryCost v) ⟨1,frame ++ L,z2 ++ ones4 ++ z5 ++ [true] ++ R⟩ =
      some ⟨1,frame ++ ones12 ++ L,R⟩ := by cases v <;> rfl

theorem pushN (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (table v) (pushCost v*n) ⟨1,frame ++ L,rep triple n ++ R⟩ =
      some ⟨1,frame ++ rep block n ++ L,R⟩ := by
  simpa only [List.nil_append,List.append_nil,List.append_assoc] using
    sweepR (table v) 1 frame [] triple block (pushCost v) (push v) n L R

theorem popN (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (table v) (15*n) ⟨left v,rep block n ++ L,z2 ++ R⟩ =
      some ⟨left v,L,z2 ++ rep triple n ++ R⟩ := by
  simpa only [List.nil_append,List.append_nil,List.append_assoc] using
    sweepL (table v) (left v) [] z2 block triple 15 (pop v) n L R

/-- Exact scanner/return identity for every finite counter word and every
    untouched left tail. Recursive carry uses only the proper suffix. -/
theorem wordRun (v : Variant) (w : Word) (L : List Bool) :
    ∃ k, run0 (table v) k ⟨1,frame ++ L,encode w⟩ =
      some ⟨left v,L,z2 ++ encode (next w)⟩ := by
  induction w generalizing L with
  | empty => exact ⟨stopCost v,stopEmpty v L⟩
  | short => exact ⟨mergeCost v,stopShort v L⟩
  | low n w ih =>
    refine ⟨stopCost v,?_⟩
    simpa [encode,next,z2,z4,z5,z7,z12,ones4,List.append_assoc] using
      stop v L (z7 ++ triple ++ rep triple n ++ encode w)
  | bridge n w ih =>
    refine ⟨mergeCost v,?_⟩
    simpa only [encode,next,rep,List.append_assoc] using
      merge v L (triple ++ rep triple n ++ encode w)
  | long n w ih =>
    refine ⟨stopCost v,?_⟩
    simpa [encode,next,z2,z4,z5,z10,ones4,List.append_assoc] using
      stop v L (z5 ++ ones4 ++ rep triple n ++ encode w)
  | carry n w ih =>
    obtain ⟨k,hk⟩ := ih (rep block (n+1) ++ ones12 ++ L)
    have h0 := carryEntry v L (rep triple (n+1) ++ encode w)
    have h1 := pushN v (n+1) (ones12 ++ L) (encode w)
    have h2 := popN v (n+1) (ones12 ++ L) (encode (next w))
    have h3 := clear12 v L (z2 ++ rep triple (n+1) ++ encode (next w))
    simp only [List.append_assoc] at h0 h1 hk h2 h3
    have h := join0 (join0 (join0 (join0 h0 h1) hk) h2) h3
    refine ⟨carryCost v + (pushCost v*(n+1) + (k + (15*(n+1) + 12))),?_⟩
    have hc : carryCost v + pushCost v*(n+1) + k + 15*(n+1) + 12 =
        carryCost v + (pushCost v*(n+1) + (k + (15*(n+1) + 12))) := by omega
    rw [hc] at h
    simpa only [encode,next,rep,ones4,triple,z2,z12,List.append_assoc,List.cons_append,List.nil_append] using h

def config (v : Variant) (n : Nat) (w : Word) : Z0 :=
  ⟨left v,[],z6 ++ rep triple n ++ encode w⟩

/-- Each macro increases the leading run by exactly three ones and
    increments the recursively encoded tail. -/
theorem macroRun (v : Variant) (n : Nat) (w : Word) :
    ∃ k, 0 < k ∧ run0 (table v) k (config v n w) =
      some (config v (n+1) (next w)) := by
  have h0 := entry v (rep triple n ++ encode w)
  have h1 := pushN v n (block ++ ones4) (encode w)
  obtain ⟨k,hk⟩ := wordRun v w (rep block n ++ block ++ ones4)
  have h2 := popN v n (block ++ ones4) (encode (next w))
  have h3 := pop v ones4 (rep triple n ++ encode (next w))
  have h4 := clear4 v [] (z2 ++ triple ++ rep triple n ++ encode (next w))
  simp only [List.append_assoc] at h0 h1 hk h2 h3 h4
  have h := join0 (join0 (join0 (join0 (join0 h0 h1) hk) h2) h3) h4
  refine ⟨entryCost v + pushCost v*n + k + 15*n + 15 + 4,by omega,?_⟩
  simpa only [config,rep,z6,z4,z2,List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem first (v : Variant) :
    run0 (table v) (firstCost v) ⟨0,[],[]⟩ =
      some (config v 1 .short) := by cases v <;> rfl

theorem unbounded_prefixes (v : Variant) (n : Nat) :
    ∃ t b w, n ≤ t ∧ run0 (table v) t ⟨0,[],[]⟩ = some (config v b w) := by
  induction n with
  | zero => exact ⟨firstCost v,1,.short,by omega,first v⟩
  | succ n ih =>
    obtain ⟨t,b,w,ht,he⟩ := ih
    obtain ⟨k,hk,hr⟩ := macroRun v b w
    exact ⟨t+k,b+1,next w,by omega,join0 he hr⟩

theorem never (v : Variant) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,b,w,ht,hr⟩ := unbounded_prefixes v n
  have hz : (zrun (table v) t start).map project = some (config v b w) :=
    (run_project (table v) t start).trans hr
  cases h : zrun (table v) t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound (table v) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    change (run m n blank).bind (run m (t-n)) = some (embed z) at H
    cases he : run m n blank with
    | none => rw [he] at H; contradiction
    | some c => rfl

#print axioms wordRun
#print axioms macroRun
#print axioms never
end BB6.Agent20Raw132LDLECarry
