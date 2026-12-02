import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30ZeroREOneRFCarry
open BB6Coverage BB6Coverage.Agent31Pump

-- Exact partial machine: 1RB---1RC1RB0RD0RE1LB0LF1RF0RA1LD0LF
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,5⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨false,true,0⟩)
  | 5,false => some (some ⟨true,false,3⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

def w (s : String) : List Bool := s.toList.map (· == '1')
def P : List Bool := w "000000000101"
def C : List Bool := w "000101"
def D : List Bool := w "00000000000101"
def E : List Bool := w "00010001000000101"
def G : List Bool := w "00100000000101"
def T0 : List Bool := w "00100"
def T1 : List Bool := w "0000000000010001"
def T2 : List Bool := w "0001000100000010001"
def T3 : List Bool := w "0010000000010001"

def frame (b : Bool) : List Bool := if b then w "00111111111111" else w "001111"
def raiseFrame (b : Bool) : List Bool := if b then w "011111111111111" else w "0111111"
def leftTail : List Bool → List Bool
  | [] => w "0011111"
  | b::fs => frame b ++ leftTail fs
def raised : List Bool → List Bool
  | [] => w "01111111"
  | b::fs => raiseFrame b ++ leftTail fs
def emitBlock : Bool → List Bool
  | false => C
  | true => D
def emit : List Bool → List Bool
  | [] => []
  | b::fs => emit fs ++ emitBlock b

def base (R : List Bool) : Z0 := ⟨1,[],w "11" ++ (P ++ R)⟩
def scan (fs : List Bool) (R : List Bool) : Z0 :=
  ⟨1,w "0111" ++ leftTail fs,w "1101" ++ R⟩
def ret (fs : List Bool) (R : List Bool) : Z0 :=
  ⟨1,raised fs,w "0000" ++ R⟩

def Live (a b : Z0) : Prop := ∃ k, 0 < k ∧ run0 table k a = some b
theorem live {k a b} (h : run0 table (k+1) a = some b) : Live a b :=
  ⟨k+1,by omega,h⟩
theorem comp {a b c} (h : Live a b) (g : Live b c) : Live a c := by
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨k,_,g⟩ := g
  exact ⟨n+k,by omega,join0 h g⟩

-- Each lemma below is an exact primitive-step identity, valid for
-- arbitrary untouched list tails, not merely for sampled block counts.
theorem enter (R : List Bool) : run0 table 32 (base R) = some (scan [] R) := rfl
theorem scanC (fs : List Bool) (R : List Bool) :
    run0 table 8 (scan fs (C ++ R)) = some (scan (false::fs) R) := rfl
theorem scanG (fs : List Bool) (R : List Bool) :
    run0 table 52 (scan fs (G ++ R)) = some (scan (true::fs) R) := rfl

theorem scanD (fs : List Bool) (R : List Bool) :
    run0 table 45 (scan fs (D ++ R)) = some (ret fs (E ++ R)) := by
  cases fs with
  | nil => rfl
  | cons b fs => cases b <;> rfl

theorem scanE (fs : List Bool) (R : List Bool) :
    run0 table 61 (scan fs (E ++ R)) = some (ret fs (C ++ (G ++ R))) := by
  cases fs with
  | nil => rfl
  | cons b fs => cases b <;> rfl

theorem scanT0 (fs : List Bool) :
    run0 table 97 (scan fs T0) = some (ret fs T1) := by
  cases fs with
  | nil => rfl
  | cons b fs => cases b <;> rfl

theorem scanT1 (fs : List Bool) :
    run0 table 45 (scan fs T1) = some (ret fs T2) := by
  cases fs with
  | nil => rfl
  | cons b fs => cases b <;> rfl

theorem scanT2 (fs : List Bool) :
    run0 table 61 (scan fs T2) = some (ret fs (C ++ T3)) := by
  cases fs with
  | nil => rfl
  | cons b fs => cases b <;> rfl

theorem scanT3 (fs : List Bool) :
    run0 table 113 (scan fs T3) = some (ret fs (D ++ T0)) := by
  cases fs with
  | nil => rfl
  | cons b fs => cases b <;> rfl

theorem retBase (R : List Bool) : run0 table 20 (ret [] R) = some (base R) := rfl
theorem retStep (b : Bool) (fs : List Bool) (R : List Bool) :
    run0 table (if b then 30 else 22) (ret (b::fs) R) =
      some (ret fs (emitBlock b ++ R)) := by
  cases b <;> cases fs with
  | nil => rfl
  | cons c fs => cases c <;> rfl

theorem finish (fs : List Bool) (R : List Bool) :
    Live (ret fs R) (base (emit fs ++ R)) := by
  induction fs generalizing R with
  | nil => exact live (retBase R)
  | cons b fs ih =>
    have h : Live (ret (b::fs) R) (ret fs (emitBlock b ++ R)) :=
      ⟨if b then 30 else 22,by cases b <;> decide,retStep b fs R⟩
    simpa only [emit,List.append_assoc] using comp h (ih (emitBlock b ++ R))

inductive Word : List Bool → Prop
  | t0 : Word T0
  | t1 : Word T1
  | t2 : Word T2
  | t3 : Word T3
  | c (R : List Bool) : Word R → Word (C ++ R)
  | d (R : List Bool) : Word R → Word (D ++ R)
  | e (R : List Bool) : Word R → Word (E ++ R)
  | g (R : List Bool) : Word R → Word (G ++ R)

-- The carry pass consumes C/G, recording C/D respectively on the left.
-- The first D or E changes locally to E or CG; terminal rules cycle.
theorem scanNext {R : List Bool} (h : Word R) (fs : List Bool) :
    ∃ S, Live (scan fs R) (base (emit fs ++ S)) ∧ Word S := by
  induction h generalizing fs with
  | t0 => exact ⟨T1,comp (live (scanT0 fs)) (finish fs T1),Word.t1⟩
  | t1 => exact ⟨T2,comp (live (scanT1 fs)) (finish fs T2),Word.t2⟩
  | t2 => exact ⟨C++T3,comp (live (scanT2 fs)) (finish fs (C++T3)),Word.c _ Word.t3⟩
  | t3 => exact ⟨D++T0,comp (live (scanT3 fs)) (finish fs (D++T0)),Word.d _ Word.t0⟩
  | c R h ih =>
    obtain ⟨S,hs,hS⟩ := ih (false::fs)
    refine ⟨C++S,?_,Word.c S hS⟩
    simpa only [emit,emitBlock,List.append_assoc] using comp (live (scanC fs R)) hs
  | g R h ih =>
    obtain ⟨S,hs,hS⟩ := ih (true::fs)
    refine ⟨D++S,?_,Word.d S hS⟩
    simpa only [emit,emitBlock,List.append_assoc] using comp (live (scanG fs R)) hs
  | d R h ih =>
    exact ⟨E++R,comp (live (scanD fs R)) (finish fs (E++R)),Word.e R h⟩
  | e R h ih =>
    exact ⟨C++(G++R),comp (live (scanE fs R)) (finish fs (C++(G++R))),Word.c _ (Word.g R h)⟩

theorem baseNext {R : List Bool} (h : Word R) :
    ∃ S, Live (base R) (base S) ∧ Word S := by
  obtain ⟨S,hs,hS⟩ := scanNext h []
  exact ⟨S,comp (live (enter R)) hs,hS⟩

theorem seed0 : run0 table 293 ⟨0,w "",w ""⟩ = some ⟨1,w "",w "11000000000000010100000010001"⟩ := rfl
theorem seed1 : run0 table 742 ⟨1,w "",w "11000000000000010100000010001"⟩ = some ⟨1,w "",w "11000000000101000101000000000000000000010100100"⟩ := rfl
theorem seed2 : run0 table 479 ⟨1,w "",w "11000000000101000101000000000000000000010100100"⟩ = some ⟨1,w "",w "11000000000101000101000101000000000001000100000010100100"⟩ := rfl
theorem seed3 : run0 table 585 ⟨1,w "",w "11000000000101000101000101000000000001000100000010100100"⟩ = some ⟨1,w "",w "11000000000101000101000101000101000000000001010010000000010100100"⟩ := rfl
theorem seed4 : run0 table 823 ⟨1,w "",w "11000000000101000101000101000101000000000001010010000000010100100"⟩ = some ⟨1,w "",w "1100000000010100010100010100010100010100000000000101000000000001010000000000010001"⟩ := rfl

def seedWord : List Bool := C ++ (C ++ (C ++ (C ++ (D ++ (D ++ T1)))))
theorem seedWordOK : Word seedWord := Word.c _ (Word.c _ (Word.c _ (Word.c _ (Word.d _ (Word.d _ Word.t1)))))
theorem seed : run0 table 2922 ⟨0,[],[]⟩ = some (base seedWord) :=
  join0 (join0 (join0 (join0 seed0 seed1) seed2) seed3) seed4

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t R, k ≤ t ∧
      run0 table t ⟨0,[],[]⟩ = some (base R) ∧ Word R := by
    intro k
    induction k with
    | zero => exact ⟨2922,_,by decide,seed,seedWordOK⟩
    | succ k ih =>
      obtain ⟨t,R,ht,hr,hw⟩ := ih
      obtain ⟨S,⟨s,hs,hstep⟩,hS⟩ := baseNext hw
      exact ⟨t+s,S,by omega,join0 hr hstep,hS⟩
  intro n
  obtain ⟨t,R,ht,hr,_⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun table t start).map project = some (base R) :=
    (run_project table t start).trans hr
  cases h : Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some z' =>
    have H := Agent50Zipper.zrun_sound table m hm t start z' h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms never
end BB6.Agent32Raw30ZeroREOneRFCarry
