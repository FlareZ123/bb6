import SweepPumping
import Raw34Plan
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1ZeroLE.Growth3045

def p : PartialMachine := table [21,20,22,0,11,6,16,23,4,7,25,2]
abbrev ones (n : Nat) := rep [true] n
theorem ones_succ (n : Nat) : ones (n+1) = true::ones n := rfl
theorem ones_add (m n : Nat) : ones (m+n) = ones m ++ ones n := by
  induction m with
  | zero => simp [ones,rep]
  | succ m ih => rw [show m+1+n=m+n+1 by omega,ones_succ,ih,ones_succ]; rfl
abbrev P : List Bool := [false,true,true,true,true,true]
abbrev I : List Bool := [true,true,true,true,true,false]
abbrev Z5 : List Bool := [false,false,false,false,false]
abbrev Z4 : List Bool := [false,false,false,false]
def A (L R : List Bool) : Z0 := ⟨0,L,R⟩
def stack (k : Nat) : List Bool := rep P k ++ false::ones 7
def gate (k m : Nat) : Z0 := A [] (Z5++ones 7++false::(rep I k++ones (m+1)))
def phase (k m : Nat) : Z0 := A ([false,true,true,true]++stack k) (false::false::ones (m+2))
theorem preGate (R : List Bool) : run0 p 24 (A [] (Z5++ones 7++false::R)) = some (A (false::ones 5) (false::false::(ones 6++false::R))) := by rfl

theorem shiftFirst (R : List Bool) : run0 p 14 (A (false::ones 5) (false::false::(ones 6++false::R))) = some (A ([false,true,true,true]++false::ones 7) (false::false::true::R)) := by rfl

theorem shiftOne (L R : List Bool) : run0 p 14 (A ([false,true,true,true]++L) ([false,false,true]++I++R)) = some (A ([false,true,true,true]++P++L) ([false,false,true]++R)) := by rfl

theorem shiftAll (k m : Nat) : run0 p (38+14*k) (gate k m) = some (phase k m) := by
  have h1 := preGate (rep I k++ones (m+1))
  have h2 := shiftFirst (rep I k++ones (m+1))
  have h3 := sweepR p 0 [false,true,true,true] [false,false,true] I P 14 shiftOne k (false::ones 7) (ones (m+1))
  have H := join0 (join0 h1 h2) h3
  unfold gate phase stack
  exact H

theorem shortReset (L : List Bool) : run0 p 13 (A ([false,true,true,true]++L) [false,false,true,true]) = some (A (false::(ones 8++L)) []) := by rfl

theorem longReset (L : List Bool) : run0 p 25 (A ([false,true,true,true]++L) [false,false,true,true,true]) = some (A (false::(ones 10++L)) []) := by rfl

theorem sweepD (n : Nat) (L R : List Bool) : run0 p n ⟨3,true::L,ones n++R⟩ = some ⟨3,true::(ones n++L),R⟩ := by
  simpa only [List.nil_append,List.cons_append,Nat.one_mul] using sweepR p 3 [true] [] [true] [true] 1 (by intro L R; rfl) n L R

theorem consume (n : Nat) (L : List Bool) : run0 p (n+12) (A ([false,true,true,true]++L) (false::false::ones (n+4))) = some (A (false::(ones (n+1)++P++L)) [false,false,true]) := by
  have h1 (R : List Bool) : run0 p 3 (A ([false,true,true,true]++L) (false::false::true::R)) = some ⟨3,true::false::(ones 5++L),R⟩ := by rfl
  have h2 := sweepD (n+3) (false::(ones 5++L)) []
  rw [List.append_nil] at h2
  have h3 (T : List Bool) : run0 p 6 ⟨3,true::true::true::true::T,[]⟩ = some (A (false::true::T) [false,false,true]) := by rfl
  have h2' : run0 p (n+3) ⟨3,true::false::(ones 5++L),ones (n+3)⟩ = some ⟨3,true::true::true::true::(ones n++P++L),[]⟩ := by
    simpa only [ones_succ,List.cons_append,List.append_assoc,List.nil_append,P,rep] using h2
  have H := join0 (join0 (h1 (ones (n+3))) h2') (h3 (ones n++P++L))
  rw [show 3+(n+3)+6=n+12 by omega] at H
  exact H

theorem drainOne (L R : List Bool) : run0 p 13 (A (false::true::true::L) (Z4++R)) = some (A (false::true::L) (Z4++true::R)) := by rfl

theorem drainSweep (n : Nat) (L R : List Bool) : run0 p (13*n) (A ([false,true]++ones n++L) (Z4++R)) = some (A ([false,true]++L) (Z4++ones n++R)) :=
  sweepL p 0 [false,true] Z4 [true] [true] 13 drainOne n L R

theorem drainEnd (L R : List Bool) : run0 p 12 (A (false::true::false::L) (Z4++R)) = some (A (false::L) (Z5++true::R)) := by rfl

theorem shortDrain (n : Nat) (L : List Bool) : run0 p (13*n+10) (A (false::(ones (n+1)++false::L)) [false,false,true]) = some (A (false::L) (Z5++ones (n+1))) := by
  cases n with
  | zero => rfl
  | succ j =>
    have h1 (T : List Bool) : run0 p 11 (A (false::true::true::T) [false,false,true]) = some (A (false::true::T) (Z4++[true])) := by rfl
    have h2 := drainSweep j (false::L) [true]
    rw [List.append_assoc Z4,show [true]=ones 1 by rfl,← ones_add] at h2
    have H := join0 (join0 (h1 (ones j++false::L)) h2) (drainEnd L (ones (j+1)))
    rw [show 11+13*j+12=13*(j+1)+10 by omega] at H
    exact H

theorem emptyDrain8 (L : List Bool) : run0 p 103 (A (false::(ones 8++false::L)) []) = some (A (false::L) (Z5++ones 8)) := by rfl

theorem emptyDrain10 (L : List Bool) : run0 p 129 (A (false::(ones 10++false::L)) []) = some (A (false::L) (Z5++ones 10)) := by rfl

theorem drainBlock (L R : List Bool) : run0 p 64 (A (P++false::L) (Z5++R)) = some (A (false::L) (Z5++I++R)) := by rfl

theorem drainFinal (R : List Bool) : run0 p 90 (A (false::ones 7) (Z5++R)) = some (A [] (Z5++ones 7++false::R)) := by rfl

theorem drainStack (k : Nat) (R : List Bool) : run0 p (64*k+90) (A (stack k) (Z5++R)) = some (A [] (Z5++ones 7++false::(rep I k++R))) := by
  induction k generalizing R with
  | zero => exact drainFinal R
  | succ k ih =>
    have hs : ∃ L : List Bool, stack k = false::L := by
      cases k with
      | zero => exact ⟨ones 7,rfl⟩
      | succ j => exact ⟨ones 5++stack j,rfl⟩
    obtain ⟨L,hL⟩ := hs
    have h1 := drainBlock L R
    have h2 := ih (I++R)
    rw [hL] at h2
    have H := join0 h1 h2
    rw [show 64+ (64*k+90) = 64*(k+1)+90 by omega] at H
    have hstack : stack (k+1) = P++false::L := by change rep P (k+1)++false::ones 7 = _; rw [rep,List.append_assoc]; change P++stack k = _; rw [hL]
    rw [hstack]
    rw [← List.append_assoc,rep_snoc] at H
    exact H

-- Initial gate, then transfer all five-blocks right-to-left, handle the
-- final block, and sweep the entire stack back.  Every branch remains live.
def next (k m : Nat) : Nat × Nat := match m with | 0 => (k,7) | 1 => (k,9) | n+2 => (k+1,n)
def cost (k m : Nat) : Nat := 38+14*k + (match m with | 0 => 13+103+(64*k+90) | 1 => 25+129+(64*k+90) | n+2 => n+12+(13*n+10)+(64*(k+1)+90))
theorem step (k m : Nat) : run0 p (cost k m) (gate k m) = some (gate (next k m).1 (next k m).2) := by
  have h1 := shiftAll k m
  cases m with
  | zero =>
    have hs : ∃ L : List Bool, stack k = false::L := by cases k with | zero => exact ⟨ones 7,rfl⟩ | succ j => exact ⟨ones 5++stack j,rfl⟩
    obtain ⟨L,hL⟩ := hs
    have h2 := shortReset (false::L)
    have h3 := emptyDrain8 L
    have h4 := drainStack k (ones 8)
    rw [hL] at h4
    unfold phase at h1
    rw [hL] at h1
    have H := join0 (join0 (join0 h1 h2) h3) h4
    unfold cost next gate
    rw [show 38+14*k+13+103+(64*k+90)=38+14*k+(13+103+(64*k+90)) by omega] at H
    exact H
  | succ m =>
    cases m with
    | zero =>
      have hs : ∃ L : List Bool, stack k = false::L := by cases k with | zero => exact ⟨ones 7,rfl⟩ | succ j => exact ⟨ones 5++stack j,rfl⟩
      obtain ⟨L,hL⟩ := hs
      have h2 := longReset (false::L)
      have h3 := emptyDrain10 L
      have h4 := drainStack k (ones 10)
      rw [hL] at h4
      unfold phase at h1
      rw [hL] at h1
      have H := join0 (join0 (join0 h1 h2) h3) h4
      unfold cost next gate
      rw [show 38+14*k+25+129+(64*k+90)=38+14*k+(25+129+(64*k+90)) by omega] at H
      exact H
    | succ n =>
      have h2 := consume n (stack k)
      have h3 := shortDrain n (ones 5++stack k)
      have h4 := drainStack (k+1) (ones (n+1))
      have hs : stack (k+1) = false::(ones 5++stack k) := by
        change rep P (k+1)++false::ones 7 = _
        rw [rep,List.append_assoc]
        rfl
      have h3' : run0 p (13*n+10) (A (false::(ones (n+1)++P++stack k)) [false,false,true]) = some (A (stack (k+1)) (Z5++ones (n+1))) := by
        rw [hs,List.append_assoc]
        exact h3
      have H := join0 (join0 (join0 h1 h2) h3') h4
      unfold cost next gate
      rw [show 38+14*k+(n+12)+(13*n+10)+(64*(k+1)+90)=38+14*k+(n+12+(13*n+10)+(64*(k+1)+90)) by omega] at H
      exact H

def iter : Nat → Nat × Nat | 0 => (0,0) | n+1 => next (iter n).1 (iter n).2
def family (n : Nat) := gate (iter n).1 (iter n).2
def period (n : Nat) := cost (iter n).1 (iter n).2
theorem growth (n : Nat) : run0 p (period n) (family n) = some (family (n+1)) := step (iter n).1 (iter n).2
theorem first : run0 p 218 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 218 period first (by intro n; unfold period cost; split <;> omega) growth m hm
#print axioms growth
#print axioms never
end BB6.Agent23C1ZeroLE.Growth3045
