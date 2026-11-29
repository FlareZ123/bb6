import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! Exact arbitrary-length recurrences for the two cap-1000 residuals of
Raw55 E1=0LF, F0=0LD not classified by the FAR/ngram seed bank. -/
namespace BB6.Agent9Raw55OLF0LD.M50
open BB6Coverage BB6Coverage.Agent31Pump

-- 1RB---_1RC0RC_0RD0RB_1LD0RE_1RA0LF_0LD---
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,false,3⟩)
  | _,_ => none

abbrev zz : List Bool := [false,false]
abbrev oo : List Bool := [true,true]
def frame (n : Nat) (L S : List Bool) : Z0 :=
  ⟨0,false::true::L,true :: (rep oo n ++ S)⟩

theorem clearPair (L R : List Bool) :
    run0 table 2 ⟨1,[true]++L,oo++R⟩ =
      some ⟨1,[true]++zz++L,R⟩ := by rfl

theorem collect (n : Nat) (L S : List Bool) :
    run0 table (1+2*n) (frame n L S) =
      some ⟨1,true :: (rep zz n ++ [true,true] ++ L),S⟩ := by
  have h : run0 table 1 (frame n L S) =
      some ⟨1,[true,true,true]++L,rep oo n ++ S⟩ := by rfl
  have g := sweepR table 1 [true] [] oo zz 2 clearPair n ([true,true]++L) S
  simpa only [List.nil_append,List.cons_append,List.append_assoc] using join0 h g

theorem oddTurn (L : List Bool) : run0 table 5 ⟨1,true::L,[]⟩ =
    some ⟨3,L,[true,true,true]⟩ := by rfl

theorem evenTurn (L : List Bool) : run0 table 11 ⟨1,true::L,[true]⟩ =
    some ⟨3,L,[true,true,false,false,true]⟩ := by rfl

theorem mixedTurn (L : List Bool) : run0 table 5 ⟨1,true::L,[false,false,true]⟩ =
    some ⟨3,L,[true,true,true,true]⟩ := by rfl

theorem refillPair (L R : List Bool) :
    run0 table 2 ⟨3,[]++zz++L,[]++R⟩ = some ⟨3,[]++L,[]++oo++R⟩ := by rfl

theorem finish (L R : List Bool) :
    run0 table 5 ⟨3,[true,true]++L,[true,true]++R⟩ =
      some ⟨0,false::true::false::L,true::R⟩ := by rfl

theorem refillFinish (n : Nat) (L S : List Bool) :
    run0 table (2*n+5) ⟨3,rep zz n ++ [true,true] ++ L,oo++S⟩ =
      some (frame n (false::L) S) := by
  have h := sweepL table 3 [] [] zz oo 2 refillPair n ([true,true]++L) (oo++S)
  simp only [List.nil_append] at h
  have hh : rep oo n ++ (oo++S) = oo ++ (rep oo n ++ S) := by
    rw [← List.append_assoc,rep_snoc,List.append_assoc]
  rw [hh] at h
  simpa only [frame,List.nil_append,List.cons_append,List.append_assoc] using join0 h (finish L (rep oo n ++ S))

theorem odd (n : Nat) (L : List Bool) :
    run0 table (4*n+11) (frame n L []) = some (frame n (false::L) [true]) := by
  have h := join0 (collect n L []) (oddTurn (rep zz n ++ [true,true] ++ L))
  have g := refillFinish n L [true]
  have H := join0 h g
  rw [show (1+2*n)+5+(2*n+5)=4*n+11 by omega] at H
  exact H

theorem even (n : Nat) (L : List Bool) :
    run0 table (4*n+17) (frame n L [true]) = some (frame n (false::L) [false,false,true]) := by
  have h := join0 (collect n L [true]) (evenTurn (rep zz n ++ [true,true] ++ L))
  have H := join0 h (refillFinish n L [false,false,true])
  rw [show (1+2*n)+11+(2*n+5)=4*n+17 by omega] at H
  exact H

theorem mixed (n : Nat) (L : List Bool) :
    run0 table (4*n+11) (frame n L [false,false,true]) = some (frame (n+1) (false::L) []) := by
  have h := join0 (collect n L [false,false,true]) (mixedTurn (rep zz n ++ [true,true] ++ L))
  have H := join0 h (refillFinish n L oo)
  rw [show (1+2*n)+5+(2*n+5)=4*n+11 by omega] at H
  simpa only [frame,List.append_nil,rep_snoc,rep] using H

def tail : Nat → List Bool
  | 0 => [false]
  | n+1 => false::false::false::tail n

def family (n : Nat) : Z0 := frame n (tail n) []
def cost (n : Nat) : Nat := 12*n+39

theorem first : run0 table 10 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have H := join0 (join0 (odd n (tail n)) (even n (false::tail n)))
    (mixed n (false::false::tail n))
  rw [show (4*n+11)+(4*n+17)+(4*n+11)=cost n by unfold cost; omega] at H
  exact H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 10 cost first (by intro n; unfold cost; omega) growth m hm

#print axioms first
#print axioms growth
#print axioms never
end BB6.Agent9Raw55OLF0LD.M50

namespace BB6.Agent9Raw55OLF0LD.M62
open BB6Coverage BB6Coverage.Agent31Pump

-- 1RB0LA_1RC---_0RD0RB_1LD0RE_1RE0LF_0LD1LA
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,true,4⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,false,3⟩)
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none

abbrev zz : List Bool := [false,false]
abbrev oo : List Bool := [true,true]
abbrev iz : List Bool := [true,false]
abbrev zi : List Bool := [false,true]

def code : List Bool → List Bool
  | [] => []
  | b::xs => b::false::code xs

def inc : List Bool → List Bool
  | [] => [true]
  | false::xs => true::xs
  | true::xs => false::inc xs

def boundary (xs : List Bool) : Z0 := ⟨0,[false],false::code xs⟩

theorem carry_shape (xs : List Bool) : ∃ n R,
    (code xs = rep iz n ++ zz ++ R ∨ code xs = rep iz n ∧ R = []) ∧
      code (inc xs) = rep zz n ++ iz ++ R := by
  induction xs with
  | nil => exact ⟨0,[],Or.inr ⟨rfl,rfl⟩,rfl⟩
  | cons b xs ih =>
    cases b with
    | false => exact ⟨0,code xs,Or.inl rfl,rfl⟩
    | true =>
      obtain ⟨n,R,h,g⟩ := ih
      refine ⟨n+1,R,?_,?_⟩
      · rcases h with h | ⟨h,hR⟩
        · exact Or.inl (by simp only [code,rep,zz,List.cons_append,List.nil_append,List.append_assoc]; rw [h]; simp [zz,List.append_assoc])
        · exact Or.inr ⟨by simp only [code,rep,List.cons_append,List.nil_append]; rw [h],hR⟩
      · simp only [code,inc,rep,iz,List.cons_append,List.nil_append,List.append_assoc]; rw [g]; simp [iz,List.append_assoc]

theorem carryOne (L R : List Bool) :
    run0 table 2 ⟨1,[false]++L,[]++iz++R⟩ =
      some ⟨1,[false]++zi++L,[]++R⟩ := by rfl

theorem collect (n : Nat) (S : List Bool) :
    run0 table (1+2*n) ⟨0,[false],false::(rep iz n ++ S)⟩ =
      some ⟨1,false::(rep zi n ++ [true]),S⟩ := by
  have h : run0 table 1 ⟨0,[false],false::(rep iz n ++ S)⟩ =
      some ⟨1,[false,true],rep iz n ++ S⟩ := by rfl
  have g := sweepR table 1 [false] [] iz zi 2 carryOne n [true] S
  simpa only [List.nil_append,List.cons_append,List.append_assoc] using join0 h g

theorem turn (L R : List Bool) :
    run0 table 4 ⟨1,false::L,zz++R⟩ = some ⟨3,true::L,oo++R⟩ := by rfl

theorem turnEmpty (L : List Bool) :
    run0 table 4 ⟨1,false::L,[]⟩ = some ⟨3,true::L,oo⟩ := by rfl

theorem dischargeOne (L R : List Bool) :
    run0 table 4 ⟨3,[true]++zi++L,[true]++R⟩ =
      some ⟨3,[true]++L,[true]++zz++R⟩ := by rfl

theorem leftTurn (R : List Bool) :
    run0 table 4 ⟨3,[true,true],true::R⟩ = some ⟨4,[false,false],false::R⟩ := by rfl

theorem paintOne (L R : List Bool) :
    run0 table 2 ⟨4,[false]++L,[]++zz++R⟩ =
      some ⟨4,[false]++oo++L,[]++R⟩ := by rfl

theorem paintLast (L R : List Bool) :
    run0 table 4 ⟨4,false::L,[false,true]++R⟩ =
      some ⟨0,true::L,true::false::R⟩ := by rfl

theorem eraseOne (L R : List Bool) :
    run0 table 2 ⟨0,[]++oo++L,[]++R⟩ =
      some ⟨0,[]++L,[]++zz++R⟩ := by rfl

theorem pair_commute (b : Bool) (n : Nat) (R : List Bool) :
    b :: (rep [b,b] n ++ R) = rep [b,b] n ++ b :: R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change b::b::b::(rep [b,b] n ++ R) = b::b::(rep [b,b] n ++ b::R)
    rw [ih]

theorem finish (n : Nat) (R : List Bool) :
    run0 table (8*n+9) ⟨3,true::(rep zi n ++ [true]),oo++R⟩ =
      some ⟨0,[false],false::(rep zz n ++ iz ++ R)⟩ := by
  have h := sweepL table 3 [true] [true] zi zz 4 dischargeOne n [true] (true::R)
  have h' : run0 table (4*n) ⟨3,true::(rep zi n ++ [true]),oo++R⟩ =
      some ⟨3,[true,true],true::(rep zz n ++ true::R)⟩ := by
    simpa only [oo,List.nil_append,List.cons_append,List.append_assoc] using h
  have h2 := join0 h' (leftTurn (rep zz n ++ true::R))
  have hz : false::(rep zz n ++ true::R) = rep zz n ++ [false,true] ++ R := by
    simpa only [zz,List.cons_append,List.nil_append,List.append_assoc] using pair_commute false n (true::R)
  rw [hz] at h2
  have h3 := sweepR table 4 [false] [] zz oo 2 paintOne n [false] ([false,true]++R)
  have h3' : run0 table (2*n) ⟨4,[false,false],rep zz n ++ [false,true] ++ R⟩ =
      some ⟨4,false::(rep oo n ++ [false]),[false,true]++R⟩ := by
    simpa only [List.nil_append,List.cons_append,List.append_assoc] using h3
  have h4 := join0 (join0 h2 h3') (paintLast (rep oo n ++ [false]) R)
  have hl : true::(rep oo n ++ [false]) = rep oo n ++ [true,false] := by
    exact pair_commute true n [false]
  rw [hl] at h4
  have h5 := sweepL table 0 [] [] oo zz 2 eraseOne n [true,false] (true::false::R)
  simp only [List.nil_append] at h5
  have h6 : run0 table 1 ⟨0,[true,false],rep zz n ++ (true::false::R)⟩ =
      some ⟨0,[false],false::(rep zz n ++ iz ++ R)⟩ := by
    simp only [iz,List.append_assoc,List.cons_append]; rfl
  have H := join0 (join0 h4 h5) h6
  rw [show 4*n+4+2*n+4+2*n+1=8*n+9 by omega] at H
  exact H

theorem advance (xs : List Bool) : ∃ t, 0 < t ∧
    run0 table t (boundary xs) = some (boundary (inc xs)) := by
  obtain ⟨n,R,h,g⟩ := carry_shape xs
  refine ⟨10*n+14,by omega,?_⟩
  unfold boundary
  rw [g]
  rcases h with h | ⟨h,r⟩
  · rw [h,List.append_assoc]
    have H := join0 (join0 (collect n (zz++R)) (turn (rep zi n ++ [true]) R)) (finish n R)
    rw [show 1+2*n+4+(8*n+9)=10*n+14 by omega] at H
    exact H
  · subst R
    rw [h,← List.append_nil (rep iz n)]
    have H := join0 (join0 (collect n []) (turnEmpty (rep zi n ++ [true]))) (finish n [])
    rw [show 1+2*n+4+(8*n+9)=10*n+14 by omega] at H
    exact H

def words : Nat → List Bool
  | 0 => [true]
  | n+1 => inc (words n)

theorem first : run0 table 14 ⟨0,[],[]⟩ = some (boundary (words 0)) := by rfl

noncomputable def cost (n : Nat) : Nat := Classical.choose (advance (words n))

theorem positive (n : Nat) : 0 < cost n := (Classical.choose_spec (advance (words n))).1

theorem growth (n : Nat) : run0 table (cost n) (boundary (words n)) = some (boundary (words (n+1))) :=
  (Classical.choose_spec (advance (words n))).2

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun n => boundary (words n)) 14 cost first positive growth m hm

#print axioms first
#print axioms growth
#print axioms never
end BB6.Agent9Raw55OLF0LD.M62
