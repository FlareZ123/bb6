import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent11Raw56.LB24351
open BB6Coverage BB6Coverage.Agent31Pump

def p : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,false,1⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

open Lean
macro "w" s:str : term => do
  let bs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else if c == '0' then `(false) else Macro.throwError "expected binary word"
  let bs := bs.toArray
  `([$bs,*])

inductive Digit where
  | z | d | i
  deriving DecidableEq

def bits : Digit → List Bool
  | .z => w "0000"
  | .d => w "0011"
  | .i => w "0111"

def code : List Digit → List Bool
  | [] => []
  | d::ds => bits d ++ code ds

def next : List Digit → List Digit
  | [] => [.i]
  | .z::ds => .i::ds
  | .i::ds => .d::ds
  | .d::ds => .z::next ds

def extra : List Digit → Nat
  | [] => 14
  | .z::_ => 14
  | .i::_ => 10
  | .d::ds => 8 + extra ds

abbrev U := w "011"
abbrev W (c : Nat) := rep (w "1111") c
abbrev V (c : Nat) := rep (w "0000") c
abbrev A (c : Nat) (X : List Bool) := w "0" ++ (W c ++ (w "11011" ++ X))

theorem rep_commute (P Q : List Bool) (h : P ++ Q = Q ++ P) (n : Nat) :
    rep P n ++ Q = Q ++ rep P n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    simp only [rep, List.append_assoc, ih]
    rw [← List.append_assoc P Q (rep P n), h, List.append_assoc]

theorem v2 (c : Nat) : V c ++ w "00" = w "00" ++ V c :=
  rep_commute _ _ (by rfl) c

theorem finish (c : Nat) (X R : List Bool) :
    run0 p (4*c+5) ⟨1,W c ++ (w "011" ++ X),w "00" ++ R⟩ =
      some ⟨4,w "11" ++ X,w "111" ++ (V c ++ R)⟩ := by
  have h0 : run0 p (4*c) ⟨1,W c ++ (w "011" ++ X),w "00" ++ R⟩ =
      some ⟨1,w "011" ++ X,V c ++ (w "00" ++ R)⟩ := by
    simpa only [List.nil_append,List.append_assoc] using sweepL p 1 [] [] (w "1111") (w "0000") 4
      (by intro L R; rfl) c (w "011" ++ X) (w "00" ++ R)
  have h1 : run0 p 5 ⟨1,w "011" ++ X,V c ++ (w "00" ++ R)⟩ =
      some ⟨4,w "11" ++ X,w "111" ++ (V c ++ R)⟩ := by
    rw [← List.append_assoc,v2,List.append_assoc]
    rfl
  exact join0 h0 h1

theorem terminalZ (c : Nat) (X R : List Bool) :
    run0 p (4*c+14) ⟨0,A c X,w "000" ++ R⟩ =
      some ⟨4,w "11" ++ X,w "111" ++ (V c ++ (w "0111" ++ R))⟩ := by
  have h0 : run0 p 7 ⟨0,A c X,w "000" ++ R⟩ =
      some ⟨1,W c ++ (w "11011" ++ X),w "0111" ++ R⟩ := by rfl
  have h1 : run0 p 2 ⟨1,W c ++ (w "11011" ++ X),w "0111" ++ R⟩ =
      some ⟨1,W c ++ (w "011" ++ X),w "00" ++ (w "0111" ++ R)⟩ := by
    -- Move the two fixed leading ones to the front of the homogeneous run.
    have h : W c ++ w "11" = w "11" ++ W c := rep_commute _ _ (by rfl) c
    change run0 p 2 ⟨1,W c ++ (w "11" ++ (w "011" ++ X)),w "0111" ++ R⟩ = _
    rw [← List.append_assoc,h,List.append_assoc]
    rfl
  have h2 := finish c X (w "0111" ++ R)
  have h := join0 (join0 h0 h1) h2
  rw [show 7+2+(4*c+5)=4*c+14 by omega] at h
  exact h

theorem terminalI (c : Nat) (X R : List Bool) :
    run0 p (4*c+10) ⟨0,A c X,w "111" ++ R⟩ =
      some ⟨4,w "11" ++ X,w "111" ++ (V c ++ (w "0011" ++ R))⟩ := by
  have h0 : run0 p 1 ⟨0,A c X,w "111" ++ R⟩ =
      some ⟨1,w "11" ++ (W c ++ (w "11011" ++ X)),w "11" ++ R⟩ := by rfl
  have h1 : run0 p 4 ⟨1,w "11" ++ (W c ++ (w "11011" ++ X)),w "11" ++ R⟩ =
      some ⟨1,W c ++ (w "011" ++ X),w "00" ++ (w "0011" ++ R)⟩ := by
    have h : W c ++ w "11" = w "11" ++ W c := rep_commute _ _ (by rfl) c
    change run0 p 4 ⟨1,w "11" ++ (W c ++ (w "11" ++ (w "011" ++ X))),w "11" ++ R⟩ = _
    rw [← List.append_assoc (W c),h,List.append_assoc]
    rfl
  have h2 := finish c X (w "0011" ++ R)
  have h := join0 (join0 h0 h1) h2
  rw [show 1+4+(4*c+5)=4*c+10 by omega] at h
  exact h

theorem terminalBlank (c : Nat) (X : List Bool) :
    run0 p (4*c+14) ⟨0,A c X,[]⟩ =
      some ⟨4,w "11" ++ X,w "111" ++ (V c ++ w "0111")⟩ := by
  have h0 : run0 p 7 ⟨0,A c X,[]⟩ =
      some ⟨1,W c ++ (w "11011" ++ X),w "0111"⟩ := by rfl
  have h1 : run0 p 7 ⟨0,A c X,w "000"⟩ =
      some ⟨1,W c ++ (w "11011" ++ X),w "0111"⟩ := by rfl
  have h := terminalZ c X []
  simp only [List.append_nil] at h
  rw [show 4*c+14=7+(4*c+7) by omega,run0_add,h1] at h
  rw [show 4*c+14=7+(4*c+7) by omega,run0_add,h0]
  exact h

theorem scanD (c : Nat) (X : List Bool) (ds : List Digit) :
    run0 p 4 ⟨0,A c X,(code (.d::ds)).tail⟩ =
      some ⟨0,A (c+1) X,(code ds).tail⟩ := by
  cases ds with
  | nil => rfl
  | cons d ds => cases d <;> rfl

theorem turn (ds : List Digit) (c : Nat) (X : List Bool) :
    run0 p (4*c+extra ds) ⟨0,A c X,(code ds).tail⟩ =
      some ⟨4,w "11" ++ X,w "111" ++ (V c ++ code (next ds))⟩ := by
  induction ds generalizing c with
  | nil => exact terminalBlank c X
  | cons d ds ih =>
    cases d with
    | z => exact terminalZ c X (code ds)
    | i => exact terminalI c X (code ds)
    | d =>
      have h := join0 (scanD c X ds) (ih (c+1))
      rw [show 4+ (4*(c+1)+extra ds) = 4*c+extra (.d::ds) by simp [extra]; omega] at h
      have he : V (c+1) ++ code (next ds) = V c ++ code (next (.d::ds)) := by
        change (w "0000" ++ V c) ++ code (next ds) = V c ++ (w "0000" ++ code (next ds))
        rw [← rep_snoc (w "0000") c,List.append_assoc]
      rw [he] at h
      exact h

abbrev J (n : Nat) := rep (w "111") n

theorem middle (n : Nat) (X : List Bool) (ds : List Digit) :
    run0 p (10*n+3+extra ds)
      ⟨0,w "111" ++ X,w "11" ++ (J n ++ code ds)⟩ =
      some ⟨4,w "11" ++ X,J (n+1) ++ code (next ds)⟩ := by
  have h0 : run0 p (3*n) ⟨0,w "111" ++ X,w "11" ++ (J n ++ code ds)⟩ =
      some ⟨0,w "111" ++ (rep U n ++ X),w "11" ++ code ds⟩ := by
    simpa only [List.append_assoc] using sweepR p 0 (w "111") (w "11") (w "111") U 3
      (by intro L R; rfl) n X (code ds)
  have h1 : run0 p 3 ⟨0,w "111" ++ (rep U n ++ X),w "11" ++ code ds⟩ =
      some ⟨0,A 0 (rep U n ++ X),(code ds).tail⟩ := by
    cases ds with
    | nil => rfl
    | cons d ds => cases d <;> rfl
  have h2 := turn ds 0 (rep U n ++ X)
  simp only [Nat.zero_add,Nat.mul_zero,rep,List.nil_append] at h2
  have h3 : run0 p (7*n) ⟨4,w "11" ++ (rep U n ++ X),w "111" ++ code (next ds)⟩ =
      some ⟨4,w "11" ++ X,J (n+1) ++ code (next ds)⟩ := by
    simpa only [rep,List.append_assoc] using sweepL p 4 (w "11") (w "111") U (w "111") 7
      (by intro L R; rfl) n X (code (next ds))
  have h := join0 (join0 (join0 h0 h1) h2) h3
  rw [show 3*n+3+extra ds+7*n=10*n+3+extra ds by omega] at h
  exact h

def cfg (n : Nat) (ds : List Digit) : Z0 := ⟨4,w "1",J (n+1) ++ code ds⟩
def cost (n : Nat) (ds : List Digit) := 20*n+29+extra ds+extra (next ds)

theorem growth (n : Nat) (ds : List Digit) :
    run0 p (cost n ds) (cfg n ds) = some (cfg (n+1) (next (next ds))) := by
  have h0 : run0 p 5 (cfg n ds) =
      some ⟨0,w "111",w "11" ++ (J n ++ code ds)⟩ := by rfl
  have h1 := middle n [] ds
  simp only [List.append_nil] at h1
  have h2 : run0 p 7 ⟨4,w "11",J (n+1) ++ code (next ds)⟩ =
      some ⟨4,[],J (n+2) ++ code (next ds)⟩ := by rfl
  have h3 : run0 p 4 ⟨4,[],J (n+2) ++ code (next ds)⟩ =
      some ⟨0,w "111" ++ w "01",w "11" ++ (J n ++ code (next ds))⟩ := by rfl
  have h4 := middle n (w "01") (next ds)
  have h5 : run0 p 7 ⟨4,w "11" ++ w "01",J (n+1) ++ code (next (next ds))⟩ =
      some (cfg (n+1) (next (next ds))) := by rfl
  have h := join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5
  rw [show 5+(10*n+3+extra ds)+7+4+(10*n+3+extra (next ds))+7=cost n ds by unfold cost; omega] at h
  exact h

def digits : Nat → List Digit
  | 0 => []
  | n+1 => next (next (digits n))

theorem entry : run0 p 6 ⟨0,[],[]⟩ = some (cfg 0 []) := by decide

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p (fun n => cfg n (digits n)) 6 (fun n => cost n (digits n)) entry
    (by intro; unfold cost; omega) (by intro n; exact growth n (digits n)) m hm

#print axioms turn
#print axioms middle
#print axioms growth
#print axioms never
end BB6.Agent11Raw56.LB24351
