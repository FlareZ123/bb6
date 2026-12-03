import Frontier

/-! Counted tape semantics for the exact #746 literal, in the receiving
    BB6Coverage raw-step convention. All clocks count successful moves. -/
namespace BB6.Agent10.PrimitiveClock
open BB6Coverage

def machine : Machine := fun s => match s.1.val, s.2 with
  | 0,false => some ⟨true,true,1⟩
  | 0,true  => some ⟨false,false,5⟩
  | 1,false => some ⟨true,false,2⟩
  | 1,true  => some ⟨true,true,0⟩
  | 2,false => some ⟨false,true,4⟩
  | 2,true  => some ⟨false,true,3⟩
  | 3,false => none
  | 3,true  => some ⟨true,false,4⟩
  | 4,false => some ⟨true,false,5⟩
  | 4,true  => some ⟨true,true,2⟩
  | 5,false => some ⟨true,false,2⟩
  | 5,true  => some ⟨true,false,0⟩
  | _,_ => none

abbrev Ray := Nat → Bool
def z : Ray := fun _ => false
def cons (b : Bool) (r : Ray) : Ray
  | 0 => b
  | n+1 => r n
def tail (r : Ray) : Ray := fun n => r (n+1)
@[simp] theorem tail_cons (b : Bool) (r : Ray) : tail (cons b r) = r := rfl
@[simp] theorem head_cons (b : Bool) (r : Ray) : cons b r 0 = b := rfl
@[simp] theorem tail_z : tail z = z := rfl
@[simp] theorem cons_z : cons false z = z := by funext n; cases n <;> rfl
@[simp] theorem head_z : z 0 = false := rfl

def pre : List Bool → Ray → Ray
  | [], r => r
  | b::w, r => cons b (pre w r)

def rep (w : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => w ++ rep w n

@[simp] theorem pre_append (u v : List Bool) (r : Ray) : pre (u++v) r = pre u (pre v r) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [pre,ih]

theorem rep_end (w : List Bool) (n : Nat) : rep w n ++ w = rep w (n+1) := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp only [rep,List.append_assoc]; rw [ih]; rfl

theorem pre_rep_end (w : List Bool) (n : Nat) (r : Ray) : pre (rep w n) (pre w r) = pre (rep w (n+1)) r := by
  rw [← pre_append, rep_end]

structure Cfg where
  q : Fin 6
  l : Ray -- nearest left cell first
  r : Ray -- scanned cell first

def hr (q : Fin 6) (l r : Ray) : Cfg := ⟨q,l,r⟩
def hl (q : Fin 6) (l r : Ray) : Cfg := ⟨q,tail l,cons (l 0) r⟩

def move (mv : Move) (c : Cfg) : Cfg :=
  if mv.right then ⟨mv.next,cons mv.write c.l,tail c.r⟩
  else ⟨mv.next,tail c.l,cons (c.l 0) (cons mv.write (tail c.r))⟩

def step (c : Cfg) : Option Cfg := (machine (c.q,c.r 0)).map (fun mv => move mv c)

def ticks : Nat → Cfg → Option Cfg
  | 0,c => some c
  | n+1,c => (step c).bind (ticks n)

theorem ticks_add (n k : Nat) (c : Cfg) :
    ticks (n+k) c = (ticks n c).bind (ticks k) := by
  induction n generalizing c with
  | zero => simp [ticks]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [ticks]
    cases hs : step c <;> simp [hs,ih]

theorem join {n k : Nat} {a b c : Cfg}
    (h : ticks n a = some b) (g : ticks k b = some c) : ticks (n+k) a = some c := by
  rw [ticks_add,h]; exact g

theorem ticks_last (n : Nat) (c : Cfg) : ticks (n+1) c = (ticks n c).bind step := by
  rw [ticks_add]; cases h : ticks n c <;> simp [ticks,h]

-- Exact relationship to the unmodified coverage model; no head location lost
-- for purposes of transition existence and the primitive clock.
def view (c : BB6Coverage.Config) : Cfg :=
  ⟨c.state,fun i => c.tape (c.head-((i: Int)+1)),fun i => c.tape (c.head+(i:Int))⟩

theorem view_slot (c : BB6Coverage.Config) : readSlot c = (view c |>.q, view c |>.r 0) := by
  simp [view,readSlot]

theorem view_move (c : BB6Coverage.Config) (mv : Move) :
    view (applyMove c mv) = move mv (view c) := by
  rcases mv with ⟨w,d,q⟩
  cases d
  · simp only [applyMove,view,move,Bool.false_eq_true,ite_false]
    congr 1
    · funext i
      simp only [tail,Int.natCast_succ]
      have hn : c.head + -1 - ((i:Int)+1) ≠ c.head := by omega
      rw [if_neg hn]; congr 1; omega
    · funext i
      cases i with
      | zero =>
        simp only [cons,Int.natCast_zero,Int.add_zero]
        rw [if_neg (by omega : c.head + -1 ≠ c.head)]
        congr 1
      | succ i =>
        cases i with
        | zero => simp only [cons,Int.natCast_succ,Int.natCast_zero,Int.zero_add]; rw [if_pos (by omega : c.head + -1 + 1 = c.head)]
        | succ i =>
          simp only [cons,tail,Int.natCast_succ]
          have hn : c.head + -1 + ((i:Int)+1+1) ≠ c.head := by omega
          rw [if_neg hn]; congr 1; omega
  · simp only [applyMove,view,move,ite_true]
    congr 1
    · funext i
      cases i with
      | zero => simp [cons]
      | succ i =>
        simp only [cons,Int.natCast_succ]
        have hn : c.head + 1 - ((i:Int)+1+1) ≠ c.head := by omega
        rw [if_neg hn]; congr 1; omega
    · funext i
      simp only [tail,Int.natCast_succ]
      have hn : c.head + 1 + (i:Int) ≠ c.head := by omega
      rw [if_neg hn]; congr 1; omega

theorem view_step (c : BB6Coverage.Config) :
    (rawStep machine c).map view = step (view c) := by
  unfold rawStep step
  rw [view_slot c]
  cases h : machine ((view c).q,(view c).r 0) with
  | none => rfl
  | some mv => simp [view_move]

theorem view_run (n : Nat) (c : BB6Coverage.Config) :
    (BB6Coverage.run machine n c).map view = ticks n (view c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [BB6Coverage.run,ticks_last,← ih]
    cases h : BB6Coverage.run machine n c with
    | none => rfl
    | some d => exact view_step d

@[simp] theorem view_blank : view BB6Coverage.blank = hr 0 z z := rfl

theorem halts_iff (n : Nat) : HaltsAfter machine n ↔
    (ticks n (hr 0 z z)).isSome = true ∧ ticks (n+1) (hr 0 z z) = none := by
  have h := view_run n BB6Coverage.blank
  have g := view_run (n+1) BB6Coverage.blank
  rw [view_blank] at h g
  unfold HaltsAfter
  rw [← h,← g]
  cases hn : BB6Coverage.run machine n BB6Coverage.blank <;>
    cases hg : BB6Coverage.run machine (n+1) BB6Coverage.blank <;> simp [hn,hg]

-- Repeated source shifts, with exact ordinary counts.
abbrev w10 : List Bool := [true,false]
abbrev w01 : List Bool := [false,true]
abbrev w11 : List Bool := [true,true]

theorem shiftE (k : Nat) (l r : Ray) :
    ticks (2*k) (hr 4 l (pre (rep w10 k) r)) = some (hr 4 (pre (rep w01 k) l) r) := by
  induction k generalizing l r with
  | zero => rfl
  | succ k ih =>
    have h : ticks 2 (hr 4 l (pre w10 (pre (rep w10 k) r))) =
        some (hr 4 (pre w01 l) (pre (rep w10 k) r)) := rfl
    have g := ih (pre w01 l) r
    rw [pre_rep_end] at g
    rw [show 2*(k+1)=2+2*k by omega,rep,pre_append]
    exact join h g

theorem shiftB (k : Nat) (l r : Ray) :
    ticks (2*k) (hr 1 l (pre (rep w10 k) r)) = some (hr 1 (pre (rep w11 k) l) r) := by
  induction k generalizing l r with
  | zero => rfl
  | succ k ih =>
    have h : ticks 2 (hr 1 l (pre w10 (pre (rep w10 k) r))) =
        some (hr 1 (pre w11 l) (pre (rep w10 k) r)) := rfl
    have g := ih (pre w11 l) r
    rw [pre_rep_end] at g
    rw [show 2*(k+1)=2+2*k by omega,rep,pre_append]
    exact join h g

theorem shiftA (k : Nat) (l r : Ray) :
    ticks (2*k) (hl 0 (pre (rep w11 k) l) r) = some (hl 0 l (pre (rep w10 k) r)) := by
  induction k generalizing l r with
  | zero => rfl
  | succ k ih =>
    have h : ticks 2 (hl 0 (pre w11 (pre (rep w11 k) l)) r) =
        some (hl 0 (pre (rep w11 k) l) (pre w10 r)) := rfl
    have g := ih l (pre w10 r)
    rw [pre_rep_end] at g
    rw [show 2*(k+1)=2+2*k by omega,rep,pre_append]
    exact join h g

theorem shiftF (k : Nat) (l r : Ray) :
    ticks (4*k) (hr 5 (cons true (pre (rep w01 k) l)) (cons false r)) =
      some (hr 5 (cons true l) (cons false (pre (rep w11 k) r))) := by
  induction k generalizing l r with
  | zero => rfl
  | succ k ih =>
    have h : ticks 4 (hr 5 (cons true (pre w01 (pre (rep w01 k) l))) (cons false r)) =
        some (hr 5 (cons true (pre (rep w01 k) l)) (cons false (pre w11 r))) := rfl
    have g := ih l (pre w11 r)
    rw [pre_rep_end] at g
    rw [show 4*(k+1)=4+4*k by omega,rep,pre_append]
    exact join h g

-- C and P use actual positive trailing-one counts (not shifted counters).
def ones (b : Nat) : Ray := pre (rep [true] b) z
@[simp] theorem ones_zero : ones 0 = z := rfl
@[simp] theorem ones_succ (b : Nat) : ones (b+1) = cons true (ones b) := rfl

theorem pairOnes (a b : Nat) : pre (rep w11 a) (ones b) = ones (2*a+b) := by
  induction a with
  | zero => simp [rep,pre]
  | succ a ih =>
    rw [rep,pre_append,ih,show 2*(a+1)+b=(2*a+b)+1+1 by omega,ones_succ,ones_succ]
    rfl

def C (a b : Nat) : Cfg := hr 4 z (pre (rep w10 a) (ones b))
def P (k n p : Nat) : Cfg := hl 0 (pre (rep w01 k) z) (pre (rep w10 n) (ones p))

-- Root and both C exceptions.
theorem root : ticks 7 (hr 0 z z) = some (C 0 3) := by
  change some (hr 4 (cons false z) (ones 3)) = some (C 0 3)
  simp [C,rep,pre]

theorem C_one (a : Nat) : ticks (6*a+21) (C a 1) = some (C 2 (2*a+2)) := by
  have h1 := shiftE a z (ones 1)
  have h2 : ticks 3 (hr 4 (pre (rep w01 a) z) (ones 1)) =
      some (hr 5 (cons true (pre (rep w01 a) z)) (cons false (ones 1))) := rfl
  have h3 := shiftF a z (ones 1)
  rw [pairOnes] at h3
  have h4 : ticks 18 (hr 5 (cons true z) (cons false (ones (2*a+1)))) =
      some (hr 4 z (pre (rep w10 2) (ones (2*a+2)))) := by
    rw [show 2*a+2=(2*a+1)+1 by omega,ones_succ]
    change some (hr 4 (cons false z) (pre (rep w10 2) (cons true (ones (2*a+1))))) = _
    rw [cons_z]; rfl
  have h := join (join (join h1 h2) h3) h4
  simpa only [C,show 2*a+3+4*a+18=6*a+21 by omega] using h

def terminal (a : Nat) : Cfg := hr 3 (pre w01 (pre (rep w01 a) z)) z

theorem C_two (a : Nat) : ticks (2*a+2) (C a 2) = some (terminal a) := by
  have h1 := shiftE a z (ones 2)
  have h2 : ticks 2 (hr 4 (pre (rep w01 a) z) (ones 2)) = some (terminal a) := rfl
  exact join h1 h2

@[simp] theorem terminal_query (a : Nat) : step (terminal a) = none := rfl

theorem C_to_P (a b : Nat) : ticks (2*a+5) (C a (b+3)) = some (P a 0 (b+3)) := by
  have h1 := shiftE a z (ones (b+3))
  have h2 : ticks 5 (hr 4 (pre (rep w01 a) z) (ones (b+3))) = some (P a 0 (b+3)) := rfl
  exact join h1 h2

-- The exact P-loop paths. The p=0 endpoint is allowed here and merged
-- into the equivalent trailing-one presentation by trailing-zero padding.
theorem P_more (k n p : Nat) :
    ticks (4*n+6) (P (k+1) n (p+2)) = some (P k (n+2) p) := by
  let l := pre (rep w01 k) z
  let r := ones p
  have h1 : ticks 1 (hl 0 (pre w01 l) (pre (rep w10 n) (pre w11 r))) =
      some (hr 1 (pre w11 l) (pre (rep w10 n) (pre w11 r))) := rfl
  have h2 := shiftB n (pre w11 l) (pre w11 r)
  rw [pre_rep_end] at h2
  have h3 : ticks 3 (hr 1 (pre (rep w11 (n+1)) l) (pre w11 r)) =
      some (hl 0 (pre (rep w11 (n+1)) l) (pre w10 r)) := rfl
  have h4 := shiftA (n+1) l (pre w10 r)
  rw [pre_rep_end] at h4
  have h := join (join (join h1 h2) h3) h4
  simpa only [P,l,r,rep,pre_append,pre,ones_succ,show 1+2*n+3+2*(n+1)=4*n+6 by omega] using h

theorem P_one (k n : Nat) :
    ticks (4*n+10) (P (k+1) n 1) = some (P k (n+1) 3) := by
  let l := pre (rep w01 k) z
  have h1 : ticks 1 (hl 0 (pre w01 l) (pre (rep w10 n) (ones 1))) =
      some (hr 1 (pre w11 l) (pre (rep w10 n) (ones 1))) := rfl
  have h2 := shiftB n (pre w11 l) (ones 1)
  rw [pre_rep_end] at h2
  have h3 : ticks 7 (hr 1 (pre (rep w11 (n+1)) l) (ones 1)) =
      some (hl 0 (pre (rep w11 (n+1)) l) (ones 3)) := rfl
  have h4 := shiftA (n+1) l (ones 3)
  have h := join (join (join h1 h2) h3) h4
  simpa only [P,l,rep,pre_append,show 1+2*n+7+2*(n+1)=4*n+10 by omega] using h

theorem C_pad (n : Nat) : C (n+1) 0 = C n 1 := by
  unfold C
  rw [← pre_rep_end]
  simp [pre]

theorem P_pad (k n : Nat) : P k (n+1) 0 = P k n 1 := by
  unfold P
  rw [← pre_rep_end]
  simp [pre]

theorem P_two (k n : Nat) : ticks (4*n+6) (P (k+1) n 2) = some (P k (n+1) 1) := by
  rw [← P_pad k (n+1)]
  exact P_more k n 0

theorem P_zero_more (n p : Nat) : ticks (4*n+7) (P 0 n (p+2)) = some (C (n+2) p) := by
  let r := ones p
  have h1 : ticks 1 (hl 0 z (pre (rep w10 n) (pre w11 r))) =
      some (hr 1 (cons true z) (pre (rep w10 n) (pre w11 r))) := rfl
  have h2 := shiftB n (cons true z) (pre w11 r)
  have h3 : ticks 3 (hr 1 (pre (rep w11 n) (cons true z)) (pre w11 r)) =
      some (hl 0 (pre (rep w11 n) (cons true z)) (pre w10 r)) := rfl
  have h4 := shiftA n (cons true z) (pre w10 r)
  rw [pre_rep_end] at h4
  have h5 : ticks 3 (hl 0 (cons true z) (pre (rep w10 (n+1)) r)) =
      some (hr 4 z (pre (rep w10 (n+2)) r)) := by
    change some (hr 4 (cons false z) (pre w10 (pre (rep w10 (n+1)) r))) = _
    rw [cons_z,← pre_append,← rep] 
  have h := join (join (join (join h1 h2) h3) h4) h5
  simpa only [P,C,r,rep,pre_append,pre,ones_succ,show 1+2*n+3+2*n+3=4*n+7 by omega] using h

theorem P_zero_one (n : Nat) : ticks (4*n+11) (P 0 n 1) = some (C (n+1) 3) := by
  have h1 : ticks 1 (hl 0 z (pre (rep w10 n) (ones 1))) =
      some (hr 1 (cons true z) (pre (rep w10 n) (ones 1))) := rfl
  have h2 := shiftB n (cons true z) (ones 1)
  have h3 : ticks 7 (hr 1 (pre (rep w11 n) (cons true z)) (ones 1)) =
      some (hl 0 (pre (rep w11 n) (cons true z)) (ones 3)) := rfl
  have h4 := shiftA n (cons true z) (ones 3)
  have h5 : ticks 3 (hl 0 (cons true z) (pre (rep w10 n) (ones 3))) =
      some (hr 4 z (pre (rep w10 (n+1)) (ones 3))) := by
    change some (hr 4 (cons false z) (pre w10 (pre (rep w10 n) (ones 3)))) = _
    rw [cons_z,← pre_append,← rep]
  have h := join (join (join (join h1 h2) h3) h4) h5
  simpa only [P,C,rep,pre,show 1+2*n+7+2*n+3=4*n+11 by omega] using h

theorem P_zero_two (n : Nat) : ticks (4*n+7) (P 0 n 2) = some (C (n+1) 1) := by
  rw [← C_pad (n+1)]
  exact P_zero_more n 0

theorem rootReset : ticks 19 (hr 0 z z) = some (C 2 1) := by
  exact join root (join (C_to_P 0 0) (P_zero_more 0 1))

#print axioms view_run
#print axioms halts_iff
#print axioms C_one
#print axioms C_two
#print axioms C_to_P
#print axioms P_one
#print axioms P_two
#print axioms P_more
#print axioms P_zero_one
#print axioms P_zero_two
#print axioms P_zero_more
#print axioms rootReset
end BB6.Agent10.PrimitiveClock
