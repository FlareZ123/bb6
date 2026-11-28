import Raw55RECounter
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55RF.M2376
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent9Raw55RE

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨true,true,5⟩)
  | _,_ => none

def boundary (xs : List Bool) : Z0 := ⟨0,z 3,z 4 ++ xs⟩

theorem setup (xs : List Bool) : run0 table 25 (boundary xs) = some ⟨5,[true,false,false,false],o 3 ++ xs⟩ := by rfl

theorem scanF (n j : Nat) (R : List Bool) : run0 table (n+1) ⟨5,true::o j ++ z 3,o n ++ false::R⟩ = some ⟨5,false::o (j+n+1) ++ z 3,R⟩ := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h := ih (j+1)
    rw [show j+1+n+1=j+(n+1)+1 by omega] at h
    exact h

theorem scanFEmpty (n j : Nat) : run0 table (n+1) ⟨5,true::o j ++ z 3,o n⟩ = some ⟨5,false::o (j+n+1) ++ z 3,[]⟩ := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h := ih (j+1)
    rw [show j+1+n+1=j+(n+1)+1 by omega] at h
    exact h

theorem scanA (n j : Nat) (R : List Bool) : run0 table n ⟨0,o n ++ z 3,z j ++ true::R⟩ = some ⟨0,z 3,z (j+n) ++ true::R⟩ := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h := ih (j+1)
    rw [show j+1+n=j+(n+1) by omega] at h
    exact h

theorem turn (n : Nat) (R : List Bool) : run0 table 1 ⟨5,false::o (n+4) ++ z 3,R⟩ = some ⟨0,o (n+4) ++ z 3,true::R⟩ := by rfl

theorem advance (xs : List Bool) : run0 table (34+2*lead xs) (boundary xs) = some (boundary (inc xs)) := by
  obtain ⟨R,hx,hi⟩ := word_shape xs
  let n := lead xs
  change run0 table (34+2*n) (boundary xs) = some (boundary (inc xs))
  have h0 := setup xs
  have h3 := scanA (n+4) 0 R
  rw [Nat.zero_add] at h3
  have hout : z (n+4) ++ true::R = z 4 ++ z n ++ true::R := by rfl
  rw [hi]
  rcases hx with hx | ⟨hx,hr⟩
  · have hs := scanF (n+3) 0 R
    rw [show 0+(n+3)+1=n+4 by omega] at hs
    have he : o 3 ++ xs = o (n+3) ++ false::R := by
      rw [hx]; rfl
    rw [he] at h0
    have h := join0 (join0 (join0 h0 hs) (turn n R)) h3
    rw [show 25+(n+3+1)+1+(n+4)=34+2*n by omega,hout] at h
    exact h
  · subst R
    have hs := scanFEmpty (n+3) 0
    rw [show 0+(n+3)+1=n+4 by omega] at hs
    have he : o 3 ++ xs = o (n+3) := by rw [hx];rfl
    rw [he] at h0
    have h := join0 (join0 (join0 h0 hs) (turn n [])) h3
    rw [show 25+(n+3+1)+1+(n+4)=34+2*n by omega,hout] at h
    exact h

def words : Nat → List Bool
  | 0 => [true]
  | n+1 => inc (words n)

theorem first : run0 table 34 ⟨0,[],[]⟩ = some (boundary (words 0)) := by rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_growth table (fun n => boundary (words n)) 34
    (fun n => 34+2*lead (words n)) first (by intro n; omega) (fun n => advance (words n)) m hm
#print axioms never
end BB6.Agent9Raw55RF.M2376

namespace BB6.Agent9Raw55RF.M699
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent9Raw55RE

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨false,false,0⟩)
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none

def P : List Bool := [true,false,true,true]
def Q : List Bool := [false,true,true,true]
def V : List Bool := [true,true,false,true]
def marker : List Bool := [false,true,false,true,true]
def rep (w : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => w ++ rep w n

theorem rep_right (w : List Bool) (n : Nat) : rep w n ++ w = rep w (n+1) := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp only [rep,List.append_assoc,ih]

theorem rotate1 (n : Nat) : [true] ++ rep Q n = rep P n ++ [true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change [true] ++ (Q ++ rep Q n) = (P ++ rep P n) ++ [true]
    rw [List.append_assoc,← List.append_assoc [true] Q]
    change P ++ ([true] ++ rep Q n) = (P ++ rep P n) ++ [true]
    rw [ih,List.append_assoc]

theorem rotate2 (n : Nat) : [false,true] ++ rep V n = rep Q n ++ [false,true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change [false,true] ++ (V ++ rep V n) = (Q ++ rep Q n) ++ [false,true]
    rw [← List.append_assoc]
    change Q ++ ([false,true] ++ rep V n) = (Q ++ rep Q n) ++ [false,true]
    rw [ih,List.append_assoc]

def main (i : Nat) (r : List Bool) : Z0 := ⟨4,[true,false,true,true,true] ++ rep Q i,r⟩

theorem shiftQ (i : Nat) (r : List Bool) : run0 table 6 (main i (Q++r)) = some (main (i+1) r) := by rfl

theorem turnStart (i : Nat) (r : List Bool) : run0 table 4 (main i (true::r)) = some ⟨0,[true,false,true,true,true] ++ rep Q i,true::r⟩ := by rfl

theorem scanP (n : Nat) (r : List Bool) : run0 table (4*n) ⟨0,rep P n ++ [true],r⟩ = some ⟨0,[true],rep V n ++ r⟩ := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have h0 : run0 table 4 ⟨0,rep P (n+1) ++ [true],r⟩ = some ⟨0,rep P n ++ [true],V++r⟩ := by rfl
    have h := join0 h0 (ih (V++r))
    rw [show 4+4*n=4*(n+1) by omega,← List.append_assoc,rep_right] at h
    exact h

theorem scanLast (r : List Bool) : run0 table 2 ⟨0,[true],r⟩ = some ⟨0,[],[false,true]++r⟩ := by rfl

theorem scanMain (i : Nat) (r : List Bool) : run0 table (4*i+6) ⟨0,[true,false,true,true,true] ++ rep Q i,r⟩ = some ⟨0,[],rep Q (i+1) ++ [false,true] ++ r⟩ := by
  have h0 : [true,false,true,true,true] ++ rep Q i = rep P (i+1) ++ [true] := by
    change P ++ ([true]++rep Q i) = (P++rep P i)++[true]
    rw [rotate1,List.append_assoc]
  have h := join0 (scanP (i+1) r) (scanLast (rep V (i+1)++r))
  rw [show 4*(i+1)+2=4*i+6 by omega,←h0,←List.append_assoc,rotate2] at h
  exact h

theorem finishMain (r : List Bool) : run0 table 4 ⟨0,[],Q++r⟩ = some (main 0 r) := by rfl

theorem fromA (i : Nat) (r : List Bool) : run0 table (4*i+10) ⟨0,[true,false,true,true,true] ++ rep Q i,r⟩ = some (main 0 (rep Q i ++ [false,true] ++ r)) := by
  have h0 := scanMain i r
  change run0 table (4*i+6) ⟨0,[true,false,true,true,true] ++ rep Q i,r⟩ = some ⟨0,[],Q++(rep Q i++[false,true]++r)⟩ at h0
  have h := join0 h0 (finishMain (rep Q i++[false,true]++r))
  rw [show (4*i+6)+4=4*i+10 by omega] at h
  exact h

theorem pairStep (i : Nat) (r : List Bool) : run0 table (4*i+14) (main i (true::true::r)) = some (main 0 (rep Q (i+1) ++ r)) := by
  have h := join0 (turnStart i (true::r)) (fromA i (true::true::r))
  rw [show 4+(4*i+10)=4*i+14 by omega] at h
  have h0 : rep Q i ++ [false,true] ++ true::true::r = rep Q (i+1) ++ r := by
    rw [List.append_assoc]
    change rep Q i ++ (Q++r) = rep Q (i+1) ++ r
    rw [←List.append_assoc,rep_right]
  rw [h0] at h
  exact h

def alt (i : Nat) : Z0 := ⟨4,[true,false,true,false,true,true,true] ++ rep Q i,[true]⟩
theorem emptyStart (i : Nat) : run0 table 8 (main i []) = some (alt i) := by rfl

theorem emptyTurn (i : Nat) : run0 table 6 (alt i) = some ⟨0,[true,false,true,true,true] ++ rep Q i,[false,true,true]⟩ := by rfl

theorem emptyStep (i : Nat) : run0 table (4*i+24) (main i []) = some (main 0 (rep Q i ++ marker)) := by
  have h := join0 (join0 (emptyStart i) (emptyTurn i)) (fromA i [false,true,true])
  rw [show 8+6+(4*i+10)=4*i+24 by omega] at h
  simpa [marker,List.append_assoc] using h

def alt2 (i : Nat) : Z0 := ⟨4,P++rep Q i,[true,true]⟩
theorem markStart (i : Nat) : run0 table 7 (main i marker) = some (alt2 (i+1)) := by rfl

theorem markTurn (i : Nat) : run0 table 8 (alt2 i) = some ⟨0,rep Q i,[true,true,false,true,true,true]⟩ := by rfl

theorem scanQ (n : Nat) (r : List Bool) : run0 table (6*n) ⟨0,rep Q n,true::true::r⟩ = some ⟨0,[],o (4*n) ++ true::true::r⟩ := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have h0 : run0 table 6 ⟨0,rep Q (n+1),true::true::r⟩ = some ⟨0,rep Q n,true::true::true::true::true::true::r⟩ := by rfl
    have h := join0 h0 (ih (true::true::true::true::r))
    rw [show 6+6*n=6*(n+1) by omega] at h
    have h1 : o (4*n) ++ true::true::true::true::true::true::r = o (4*(n+1)) ++ true::true::r := by
      rw [show 4*(n+1)=4*n+4 by omega]
      induction (4*n) with
      | zero => rfl
      | succ k ih => simp only [o,List.cons_append,ih]
    rw [h1] at h
    exact h

theorem finishMark (r : List Bool) : run0 table 8 ⟨0,[],true::true::r⟩ = some (main 0 r) := by rfl

theorem markStep (i : Nat) : run0 table (6*(i+1)+23) (main i marker) = some (main 0 (o (4*(i+1)) ++ Q)) := by
  have h0 := join0 (markStart i) (markTurn (i+1))
  have h1 := join0 h0 (scanQ (i+1) Q)
  have he : o (4*(i+1)) ++ true::true::Q = true::true::(o (4*(i+1))++Q) := by
    induction (4*(i+1)) with
    | zero => rfl
    | succ k ih => simp only [o,List.cons_append,ih]
  rw [he] at h1
  have h := join0 h1 (finishMark (o (4*(i+1))++Q))
  rw [show 7+8+6*(i+1)+8=6*(i+1)+23 by omega] at h
  exact h

inductive Word where
  | nil | stop | block (w : Word) | pair (w : Word)

def Word.bits : Word → List Bool
  | .nil => []
  | .stop => marker
  | .block w => Q ++ w.bits
  | .pair w => true::true::w.bits

def blocks : Nat → Word → Word
  | 0,w => w
  | n+1,w => .block (blocks n w)

def pairs : Nat → Word → Word
  | 0,w => w
  | n+1,w => .pair (pairs n w)

theorem bits_blocks (n : Nat) (w : Word) : (blocks n w).bits = rep Q n ++ w.bits := by
  induction n with
  | zero => rfl
  | succ n ih => simp [blocks,Word.bits,rep,ih,List.append_assoc]

theorem bits_pairs (n : Nat) (w : Word) : (pairs n w).bits = o (2*n) ++ w.bits := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 2*(n+1)=2*n+2 by omega]; simp [pairs,Word.bits,o,ih]

def State := Nat × Word

def cfg (s : State) : Z0 := main s.1 s.2.bits

def next : State → State
  | (i,.nil) => (0,blocks i .stop)
  | (i,.stop) => (0,pairs (2*(i+1)) (.block .nil))
  | (i,.block w) => (i+1,w)
  | (i,.pair w) => (0,blocks (i+1) w)

def cost : State → Nat
  | (i,.nil) => 4*i+24
  | (i,.stop) => 6*(i+1)+23
  | (_, .block _) => 6
  | (i,.pair _) => 4*i+14

theorem advance (s : State) : run0 table (cost s) (cfg s) = some (cfg (next s)) := by
  rcases s with ⟨i,w⟩
  cases w with
  | nil => simpa [cost,cfg,next,Word.bits,bits_blocks] using emptyStep i
  | stop =>
    have h := markStep i
    simpa [cost,cfg,next,Word.bits,bits_pairs,show 2*(2*(i+1))=4*(i+1) by omega] using h
  | block w => exact shiftQ i w.bits
  | pair w => simpa [cost,cfg,next,Word.bits,bits_blocks] using pairStep i w.bits

def states : Nat → State
  | 0 => (0,.block .nil)
  | n+1 => next (states n)

theorem first : run0 table 35 ⟨0,[],[]⟩ = some (cfg (states 0)) := by rfl

theorem positive (s : State) : 0 < cost s := by rcases s with ⟨i,w⟩; cases w <;> simp [cost]

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_growth table (fun n => cfg (states n)) 35
    (fun n => cost (states n)) first (fun n => positive (states n)) (fun n => advance (states n)) m hm
#print axioms never
end BB6.Agent9Raw55RF.M699
