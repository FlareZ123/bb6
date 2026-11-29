import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent20Raw132LDLEPair
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- false = residual4517 (B1=0RD), true = residual4518 (B1=0RF).
    C1 remains unassigned in both exact cylinders. -/
def table (variant : Bool) : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => some (some ⟨true,false,5⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨false,true,if variant then 5 else 3⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 3, false => some (some ⟨false,true,4⟩)
  | 3, true => some (some ⟨true,true,0⟩)
  | 4, false => some (some ⟨true,false,3⟩)
  | 4, true => some (some ⟨true,false,4⟩)
  | 5, false => some (some ⟨true,true,2⟩)
  | 5, true => some (some ⟨false,false,5⟩)
  | _, _ => none

/-- The same width parameter denotes a one-run of 3+5n or 6+5n,
    or the associated zero-gap of 1+5n or 4+5n. -/
inductive Width where
  | a (n : Nat)
  | b (n : Nat)
  deriving DecidableEq, Repr

def extra : Width → Nat
  | .a n => 5*n
  | .b n => 3+5*n

def ones (w : Width) : List Bool := [true,true,true] ++ rep [true] (extra w)
def gap (w : Width) : List Bool := [false] ++ rep [false] (extra w)
def block (w : Width) : List Bool := rep [true] (extra w) ++ [true,true,true,false]

def incWidth : Width → Width
  | .a n => .a (n+1)
  | .b n => .b (n+1)

/-- A finite, nonempty alternating word. The terminal blank tail is implicit. -/
inductive Word where
  | last (b : Width)
  | cons (b g : Width) (w : Word)
  deriving Repr

def encode : Word → List Bool
  | .last b => ones b
  | .cons b g w => ones b ++ gap g ++ encode w

def head : Word → Width
  | .last b | .cons b _ _ => b

def rest : Word → List Bool
  | .last _ => []
  | .cons _ g w => gap g ++ encode w

def incWord : Word → Word
  | .last b => .last (incWidth b)
  | .cons b g w => .cons (incWidth b) g w

/-- Exact macro rewrite: scan gap1; merge at gap4; subtract five at a
    larger gap; append a six-one run at the terminal blank tail.
    Each processed one-run b becomes a three-one run and gap b. -/
def next : Word → Word
  | .last b => .cons (.a 0) b (.last (.b 0))
  | .cons b (.a 0) w => .cons (.a 0) b (next w)
  | .cons b (.a (n+1)) w => .cons (.a 0) b (.cons (.b 0) (.a n) w)
  | .cons b (.b 0) w => .cons (.a 0) b (incWord w)
  | .cons b (.b (n+1)) w => .cons (.a 0) b (.cons (.b 0) (.b n) w)

theorem rep_add_local (P : List Bool) (m n : Nat) :
    rep P (m+n) = rep P m ++ rep P n := by
  induction m with
  | zero => simp [rep]
  | succ m ih =>
    simp only [Nat.succ_add,rep,ih,List.append_assoc]

theorem gap_a_succ (n : Nat) :
    gap (.a (n+1)) = [false,false,false,false,false] ++ gap (.a n) := by
  simp only [gap, extra]
  rw [show 5*(n+1)=5+5*n by omega, rep_add_local]
  simp [rep, List.append_assoc]

theorem gap_b_succ (n : Nat) :
    gap (.b (n+1)) = [false,false,false,false,false] ++ gap (.b n) := by
  simp only [gap, extra]
  rw [show 3+5*(n+1)=5+(3+5*n) by omega, rep_add_local]
  simp [rep, List.append_assoc]

theorem ones_inc (b : Width) :
    ones (incWidth b) = [true,true,true,true,true] ++ ones b := by
  cases b with
  | a n =>
    simp only [ones, incWidth, extra]
    rw [show 5*(n+1)=5+5*n by omega, rep_add_local]
    simp [rep, List.append_assoc]
  | b n =>
    simp only [ones, incWidth, extra]
    rw [show 3+5*(n+1)=5+(3+5*n) by omega, rep_add_local]
    simp [rep, List.append_assoc]

theorem encode_inc (w : Word) :
    encode (incWord w) = [true,true,true,true,true] ++ encode w := by
  cases w <;> simp only [incWord,encode,ones_inc,List.append_assoc]

def frameA : List Bool := [false,true,false]
def frameD : List Bool := [true,false]
def base : List Bool := [true,true,true]
def config (w : Word) : Z0 := ⟨5,[],[false,false,false,false] ++ encode w⟩
def dEntry (w : Word) (L : List Bool) : Z0 :=
  ⟨3,frameD ++ block (head w) ++ L,rest w⟩
def entryCost (v : Bool) : Nat := if v then 5 else 7

theorem init (v : Bool) (R : List Bool) :
    run0 (table v) 26 ⟨5,[],[false,false,false,false] ++ R⟩ =
      some ⟨0,frameA ++ base,R⟩ := by cases v <;> rfl

theorem firstThree (v : Bool) (L R : List Bool) :
    run0 (table v) (entryCost v) ⟨0,frameA ++ L,[true,true,true] ++ R⟩ =
      some ⟨3,frameD ++ [true,true,true,false] ++ L,R⟩ := by cases v <;> rfl

theorem extendOne (v : Bool) (L R : List Bool) :
    run0 (table v) 5 ⟨3,frameD ++ L,[true] ++ R⟩ =
      some ⟨3,frameD ++ [true] ++ L,R⟩ := by cases v <;> rfl

theorem enter (v : Bool) (b : Width) (L R : List Bool) :
    run0 (table v) (entryCost v+5*extra b) ⟨0,frameA ++ L,ones b ++ R⟩ =
      some ⟨3,frameD ++ block b ++ L,R⟩ := by
  have h0 := firstThree v L (rep [true] (extra b) ++ R)
  have h1 : run0 (table v) (5*extra b)
      ⟨3,frameD ++ [true,true,true,false] ++ L,rep [true] (extra b) ++ R⟩ =
      some ⟨3,frameD ++ block b ++ L,R⟩ := by
    simpa only [block,List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      sweepR (table v) 3 frameD [] [true] [true] 5 (extendOne v)
        (extra b) ([true,true,true,false] ++ L) R
  exact join0 h0 h1

theorem enterWord (v : Bool) (w : Word) (L : List Bool) :
    run0 (table v) (entryCost v+5*extra (head w)) ⟨0,frameA ++ L,encode w⟩ =
      some (dEntry w L) := by
  cases w with
  | last b => simpa only [head,rest,dEntry,encode,List.append_nil] using enter v b L []
  | cons b g w => simpa [head, encode, rest, dEntry, List.append_assoc] using enter v b L (gap g ++ encode w)

theorem oneGap (v : Bool) (L R : List Bool) :
    run0 (table v) 1 ⟨3,frameD ++ L,[false] ++ R⟩ =
      some ⟨0,frameA ++ L,R⟩ := by cases v <;> rfl

theorem stopLong (v : Bool) (L R : List Bool) :
    run0 (table v) 30 ⟨3,frameD ++ L,[false,false,false,false,false] ++ R⟩ =
      some ⟨5,L,[false,true,true,true,true,true,true] ++ R⟩ := by cases v <;> rfl

theorem stopLongA (v : Bool) (n : Nat) (w : Word) (L : List Bool) :
    run0 (table v) 30 ⟨3,frameD ++ L,gap (.a (n+1)) ++ encode w⟩ =
      some ⟨5,L,[false] ++ encode (.cons (.b 0) (.a n) w)⟩ := by
  rw [gap_a_succ] <;> cases v <;> rfl

theorem stopLongB (v : Bool) (n : Nat) (w : Word) (L : List Bool) :
    run0 (table v) 30 ⟨3,frameD ++ L,gap (.b (n+1)) ++ encode w⟩ =
      some ⟨5,L,[false] ++ encode (.cons (.b 0) (.b n) w)⟩ := by
  rw [gap_b_succ] <;> cases v <;> rfl

theorem stopMerge (v : Bool) (w : Word) (L : List Bool) :
    run0 (table v) 28 ⟨3,frameD ++ L,gap (.b 0) ++ encode w⟩ =
      some ⟨5,L,[false] ++ encode (incWord w)⟩ := by
  rw [encode_inc] <;> cases w <;> cases v <;> rfl

theorem stopEnd (v : Bool) (L : List Bool) :
    run0 (table v) 30 ⟨3,frameD ++ L,[]⟩ =
      some ⟨5,L,[false] ++ encode (.last (.b 0))⟩ := by cases v <;> rfl

theorem clearOne (v : Bool) (L R : List Bool) :
    run0 (table v) 1 ⟨5,[true] ++ L,R⟩ =
      some ⟨5,L,[false] ++ R⟩ := by cases v <;> rfl

theorem retThree (v : Bool) (L R : List Bool) :
    run0 (table v) 16 ⟨5,[true,true,true,false] ++ L,[false] ++ R⟩ =
      some ⟨5,L,[false,true,true,true,false] ++ R⟩ := by cases v <;> rfl

/-- Return an arbitrary width. The extra ones clear in a single leftward
    sweep, then the same 16-transition end rule handles the three base ones. -/
theorem ret (v : Bool) (b : Width) (L R : List Bool) :
    run0 (table v) (extra b+16) ⟨5,block b ++ L,[false] ++ R⟩ =
      some ⟨5,L,[false] ++ ones (.a 0) ++ gap b ++ R⟩ := by
  have hEq : rep [false] (extra b) ++ ([false] ++ R) =
      [false] ++ (rep [false] (extra b) ++ R) := by
    simpa only [List.append_assoc] using
      congrArg (fun s : List Bool => s ++ R) (rep_snoc [false] (extra b))
  have hSweep :
      run0 (table v) (extra b)
        ⟨5,block b ++ L,[false] ++ R⟩ =
      some ⟨5,[true,true,true,false] ++ L,
        rep [false] (extra b) ++ ([false] ++ R)⟩ := by
    simpa only [block,List.append_assoc,List.nil_append,List.append_nil,Nat.one_mul] using
      sweepL (table v) 5 [] [] [true] [false] 1 (clearOne v)
        (extra b) ([true,true,true,false] ++ L) ([false] ++ R)
  have h0 :
      run0 (table v) (extra b)
        ⟨5,block b ++ L,[false] ++ R⟩ =
      some ⟨5,[true,true,true,false] ++ L,
        [false] ++ (rep [false] (extra b) ++ R)⟩ := by
    simpa only [hEq] using hSweep
  exact join0 h0 (retThree v L (rep [false] (extra b) ++ R))

theorem finish (v : Bool) (R : List Bool) :
    run0 (table v) 3 ⟨5,base,[false] ++ R⟩ =
      some ⟨5,[],[false,false,false,false] ++ R⟩ := by cases v <;> rfl

/-- Induction on the finite word, not on a bound on its run lengths. -/
theorem dRun (v : Bool) (w : Word) (L : List Bool) :
    ∃ k, run0 (table v) k (dEntry w L) =
      some ⟨5,L,[false] ++ encode (next w)⟩ := by
  induction w generalizing L with
  | last b =>
    exact ⟨30+(extra b+16), join0 (stopEnd v (block b ++ L))
      (ret v b L (encode (.last (.b 0))))⟩
  | cons b g w ih =>
    cases g with
    | a n =>
      cases n with
      | zero =>
        obtain ⟨k,hk⟩ := ih (block b ++ L)
        have h0 := oneGap v (block b ++ L) (encode w)
        have h1 := enterWord v w (block b ++ L)
        exact ⟨1+(entryCost v+5*extra (head w))+k+(extra b+16),
          join0 (join0 (join0 h0 h1) hk) (ret v b L (encode (next w)))⟩
      | succ n =>
        exact ⟨30+(extra b+16), join0 (stopLongA v n w (block b ++ L))
          (ret v b L (encode (.cons (.b 0) (.a n) w)))⟩
    | b n =>
      cases n with
      | zero =>
        exact ⟨28+(extra b+16), join0 (stopMerge v w (block b ++ L))
          (ret v b L (encode (incWord w)))⟩
      | succ n =>
        exact ⟨30+(extra b+16), join0 (stopLongB v n w (block b ++ L))
          (ret v b L (encode (.cons (.b 0) (.b n) w)))⟩

theorem macroRun (v : Bool) (w : Word) :
    ∃ k, 0 < k ∧ run0 (table v) k (config w) = some (config (next w)) := by
  obtain ⟨k,hk⟩ := dRun v w base
  exact ⟨26+(entryCost v+5*extra (head w))+k+3,by omega,
    join0 (join0 (join0 (init v (encode w)) (enterWord v w base)) hk)
      (finish v (encode (next w)))⟩

def seed : Word := .cons (.a 0) (.a 1) (.last (.b 0))
theorem first (v : Bool) : run0 (table v) 191 ⟨0,[],[]⟩ = some (config seed) := by
  cases v <;> rfl

theorem unbounded_prefixes (v : Bool) (n : Nat) :
    ∃ t w, n ≤ t ∧ run0 (table v) t ⟨0,[],[]⟩ = some (config w) := by
  induction n with
  | zero => exact ⟨191,seed,by omega,first v⟩
  | succ n ih =>
    obtain ⟨t,w,ht,he⟩ := ih
    obtain ⟨k,hk,hr⟩ := macroRun v w
    exact ⟨t+k,next w,by omega,join0 he hr⟩

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,w,ht,hr⟩ := unbounded_prefixes v n
  have hz : (zrun (table v) t start).map project = some (config w) :=
    (run_project (table v) t start).trans hr
  cases h : zrun (table v) t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound (table v) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms macroRun
#print axioms never
end BB6.Agent20Raw132LDLEPair
