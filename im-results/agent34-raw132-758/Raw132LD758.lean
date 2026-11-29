import SweepPumping
import FARCheck
import Agent46CanonicalCut

/-! Exact nonhalting proof for Raw132 LD residual 1RE/758.
Table: 1RB1RF1RC0LD0RD1RF0RE0LA1LD1RE1LB---.
The missing F1 transition is never queried by the blank orbit.
The right tape carries little-endian bits interleaved with ones, and a
terminal extra-one mode. A second overflow increases the width by two. -/
namespace BB6Coverage.Agent34Raw132LD758
open BB6Coverage Agent31Pump Agent50Zipper
open BB6.Agent46CanonicalCut BB6.Agent13BlankDelay

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def table : PartialMachine := FAR.fromCodes [7,23,11,12,13,23,17,0,14,19,6,24]
def hubR (r : List Bool) : Z0 := ⟨4,[false,false],r⟩
def enc : List Bool → List Bool
  | [] => []
  | b::bs => b::true::enc bs

def hub (bs : List Bool) (extra : Bool) : Z0 :=
  hubR (true :: (enc bs ++ if extra then [true] else []))

private theorem enc_append (xs ys : List Bool) : enc (xs ++ ys) = enc xs ++ enc ys := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [enc,ih]

private theorem enc_rep (b : Bool) (n : Nat) :
    enc (List.replicate n b) = rep [b,true] n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,enc,rep,ih]

private theorem enter (R : List Bool) :
    run0 table 2 (hubR (true::R)) = some ⟨4,[true,false],true::R⟩ := by rfl

private theorem ePair (L R : List Bool) :
    run0 table 2 ⟨4,[true]++L,[true]++[true,true]++R⟩ =
      some ⟨4,[true]++[true,true]++L,[true]++R⟩ := by rfl

private theorem scanE (k : Nat) (R : List Bool) :
    run0 table (2*k) ⟨4,[true,false],true::(rep [true,true] k ++ R)⟩ =
      some ⟨4,true::(rep [true,true] k ++ [false]),true::R⟩ := by
  simpa only [List.nil_append,List.cons_append,List.append_assoc] using
    sweepR table 4 [true] [true] [true,true] [true,true] 2 ePair k [false] R

private theorem carryPair (L R : List Bool) :
    run0 table 4 ⟨3,[true,true]++L,R⟩ = some ⟨3,L,[false,true]++R⟩ := by rfl

private theorem carry (n : Nat) (L R : List Bool) :
    run0 table (4*n) ⟨3,rep [true,true] n ++ L,R⟩ =
      some ⟨3,L,rep [false,true] n ++ R⟩ := by
  simpa only [List.nil_append] using
    sweepL table 3 [] [] [true,true] [false,true] 4 carryPair n L R

private theorem mixedTurn (L T : List Bool) :
    run0 table 3 ⟨4,true::L,true::false::T⟩ = some ⟨3,true::true::L,true::T⟩ := by rfl

private theorem oddTurn (L : List Bool) :
    run0 table 3 ⟨4,true::L,[true]⟩ = some ⟨3,true::true::L,[true]⟩ := by rfl

private theorem evenTurn (L : List Bool) :
    run0 table 4 ⟨4,true::L,[true,true]⟩ = some ⟨3,true::true::true::L,[true]⟩ := by rfl

private theorem finish (R : List Bool) :
    run0 table 1 ⟨3,[false],false::R⟩ = some (hubR R) := by rfl

private theorem aPair (L R : List Bool) :
    run0 table 4 ⟨0,[false]++L,[false]++[false,true]++R⟩ =
      some ⟨0,[false]++[true,true]++L,[false]++R⟩ := by rfl

private theorem sweepA (n : Nat) :
    run0 table (4*n) ⟨0,[false],false::(rep [false,true] n ++ [true])⟩ =
      some ⟨0,false::rep [true,true] n,[false,true]⟩ := by
  simpa only [List.nil_append,List.cons_append,List.append_nil,List.append_assoc] using
    sweepR table 0 [false] [false] [false,true] [true,true] 4 aPair n [] [true]

private theorem evenMiddle (R : List Bool) :
    run0 table 1 ⟨3,[true,false],R⟩ = some ⟨0,[false],false::R⟩ := by rfl

private theorem evenRight (L : List Bool) :
    run0 table 5 ⟨0,false::L,[false,true]⟩ = some ⟨3,true::true::L,[false,true]⟩ := by rfl

private theorem evenFinish (R : List Bool) :
    run0 table 1 ⟨3,[],false::R⟩ = some (hubR R) := by rfl

/-- Return when the first zero bit follows k one bits. -/
theorem mixed (k : Nat) (T : List Bool) :
    run0 table (6*k+10) (hubR (true::(rep [true,true] k ++ false::T))) =
      some (hubR (true::(rep [false,true] k ++ true::T))) := by
  have h := join0 (enter (rep [true,true] k ++ false::T)) (scanE k (false::T))
  have h := join0 h (mixedTurn (rep [true,true] k ++ [false]) T)
  have hc : run0 table (4*(k+1))
      ⟨3,true::true::(rep [true,true] k ++ [false]),true::T⟩ =
      some ⟨3,[false],rep [false,true] (k+1) ++ true::T⟩ := by
    simpa only [rep,List.cons_append,List.append_assoc,List.nil_append] using carry (k+1) [false] (true::T)
  have h := join0 h hc
  have hf : run0 table 1 ⟨3,[false],rep [false,true] (k+1) ++ true::T⟩ =
      some (hubR (true::(rep [false,true] k ++ true::T))) := by
    simpa only [rep,List.cons_append,List.append_assoc,List.nil_append] using
      finish (true::(rep [false,true] k ++ true::T))
  have h := join0 h hf
  simpa only [show 2+2*k+3+4*(k+1)+1 = 6*k+10 by omega] using h

/-- Overflow in odd-terminal mode: clear all bits and append one terminal one. -/
theorem oddOverflow (k : Nat) :
    run0 table (6*k+10) (hubR (true::rep [true,true] k)) =
      some (hubR (true::(rep [false,true] k ++ [true]))) := by
  have hs : run0 table (2*k) ⟨4,[true,false],true::rep [true,true] k⟩ =
      some ⟨4,true::(rep [true,true] k ++ [false]),[true]⟩ := by
    simpa only [List.append_nil] using scanE k []
  have h := join0 (enter (rep [true,true] k)) hs
  have h := join0 h (oddTurn (rep [true,true] k ++ [false]))
  have hc : run0 table (4*(k+1))
      ⟨3,true::true::(rep [true,true] k ++ [false]),[true]⟩ =
      some ⟨3,[false],rep [false,true] (k+1) ++ [true]⟩ := by
    simpa only [rep,List.cons_append,List.append_assoc,List.nil_append] using carry (k+1) [false] [true]
  have h := join0 h hc
  have hf : run0 table 1 ⟨3,[false],rep [false,true] (k+1) ++ [true]⟩ =
      some (hubR (true::(rep [false,true] k ++ [true]))) := by
    simpa only [rep,List.cons_append,List.append_assoc,List.nil_append] using
      finish (true::(rep [false,true] k ++ [true]))
  have h := join0 h hf
  simpa only [show 2+2*k+3+4*(k+1)+1 = 6*k+10 by omega] using h

/-- Overflow in even-terminal mode: clear the bits, increase width by two. -/
theorem evenOverflow (k : Nat) :
    run0 table (14*k+29) (hubR (true::(rep [true,true] k ++ [true]))) =
      some (hubR (true::rep [false,true] (k+2))) := by
  have h := join0 (enter (rep [true,true] k ++ [true])) (scanE k [true])
  have h := join0 h (evenTurn (rep [true,true] k ++ [false]))
  have he : true::true::true::(rep [true,true] k ++ [false]) =
      rep [true,true] (k+1) ++ [true,false] := by
    have hmove := rep_snoc [true,true] k
    change [true,true] ++ (true::(rep [true,true] k ++ [false])) = _
    simp only [rep,List.append_assoc]
    -- commute one one past the repeated pair word
    have hrot := rotate true [true] k
    simp only [List.cons_append,List.nil_append] at hrot
    simpa only [List.cons_append,List.append_assoc,List.nil_append] using congrArg (fun xs => [true,true] ++ (xs ++ [false])) hrot
  rw [he] at h
  have h := join0 h (carry (k+1) [true,false] [true])
  have h := join0 h (evenMiddle (rep [false,true] (k+1) ++ [true]))
  have h := join0 h (sweepA (k+1))
  have h := join0 h (evenRight (rep [true,true] (k+1)))
  have hc : run0 table (4*(k+2))
      ⟨3,true::true::rep [true,true] (k+1),[false,true]⟩ =
      some ⟨3,[],rep [false,true] (k+2) ++ [false,true]⟩ := by
    simpa only [rep,List.append_nil,List.cons_append,List.nil_append] using carry (k+2) [] [false,true]
  have h := join0 h hc
  have hf : run0 table 1 ⟨3,[],rep [false,true] (k+2) ++ [false,true]⟩ =
      some (hubR (true::rep [false,true] (k+2))) := by
    rw [rep_snoc]
    exact evenFinish _
  have h := join0 h hf
  simpa only [show 2+2*k+4+4*(k+1)+1+4*(k+1)+5+4*(k+2)+1 = 14*k+29 by omega] using h

private theorem first : run0 table 102 ⟨0,[],[]⟩ =
    some (hub (List.replicate 4 false) false) := by decide

private theorem decompose (bs : List Bool) :
    (∃ k, bs = List.replicate k true) ∨
    (∃ k rest, bs = List.replicate k true ++ false::rest) := by
  induction bs with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons b bs ih =>
    cases b with
    | false => exact Or.inr ⟨0,bs,rfl⟩
    | true =>
      rcases ih with ⟨k,hk⟩ | ⟨k,rest,hk⟩
      · exact Or.inl ⟨k+1,by simp [List.replicate_succ,hk]⟩
      · exact Or.inr ⟨k+1,rest,by simp [List.replicate_succ,hk]⟩

/-- Every counter hub returns in positive time to another counter hub. -/
theorem progress (bs : List Bool) (extra : Bool) :
    ∃ t bs' extra', 0 < t ∧ run0 table t (hub bs extra) = some (hub bs' extra') := by
  rcases decompose bs with ⟨k,rfl⟩ | ⟨k,rest,rfl⟩
  · cases extra with
    | false => exact ⟨6*k+10,List.replicate k false,true,by omega,by
        simpa only [hub,enc_rep,Bool.false_eq_true,ite_false,ite_true,List.append_nil] using oddOverflow k⟩
    | true => exact ⟨14*k+29,List.replicate (k+2) false,false,by omega,by
        simpa only [hub,enc_rep,Bool.false_eq_true,ite_false,ite_true,List.append_nil] using evenOverflow k⟩
  · refine ⟨6*k+10,List.replicate k false ++ true::rest,extra,by omega,?_⟩
    simpa only [hub,enc_append,enc_rep,enc,List.cons_append,List.append_assoc] using
      mixed k (true::(enc rest ++ if extra then [true] else []))

/-- Arbitrarily long concrete defined prefixes of every compatible completion. -/
theorem arbitrarilyLong (n : Nat) :
    ∃ t bs extra, n ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some (hub bs extra) := by
  induction n with
  | zero => exact ⟨102,List.replicate 4 false,false,by omega,first⟩
  | succ n ih =>
    obtain ⟨t,bs,extra,ht,h⟩ := ih
    obtain ⟨u,bs',extra',hu,h'⟩ := progress bs extra
    exact ⟨t+u,bs',extra',by omega,join0 h h'⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,bs,extra,ht,hr⟩ := arbitrarilyLong n
  have hz : (zrun table t start).map project = some (hub bs extra) :=
    (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t start z h
    rw [start_embed] at H
    change run m t blank = _ at H
    rw [show t=n+(t-n) by omega,run_append] at H
    change (run m n (emptyAt 0)).isSome = true
    cases he : run m n (emptyAt 0) with
    | none => simp [he] at H
    | some c => rfl

theorem cover (B : Nat) : Cover (WeightedBound B) table :=
  .leaf table fun m hm => weighted_of_never B m (never m hm)

#print axioms mixed
#print axioms oddOverflow
#print axioms evenOverflow
#print axioms never
#print axioms cover
end BB6Coverage.Agent34Raw132LD758
