import SweepPumping
import Box11Core

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent48Box11E3B2
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent49BoxBridge
open BB6.Agent49Box6 (fromCodes decode partialEq_sound)
open BB6.Agent49Box (Fits)
open BB6.Agent13BlankDelay (WeightedBound)
open BB6.Agent48Box12 (ordinary_weighted)

def table : PartialMachine := fromCodes #[8,25,11,2,17,13,11,25,3,25,25,25]
def P : List Bool := [true,false]
def Q : List Bool := [false,true]
def A (n : Nat) : Z0 := ⟨0,[],rep P n ++ [true]⟩

-- Each of the following finite identities is literal reduction in the
-- original partial-machine zipper, with arbitrary untouched tails.
theorem seed : run0 table 6 ⟨0,[],[]⟩ = some (A 2) := by rfl

theorem beginR (R : List Bool) :
    run0 table 2 ⟨0,[],P++R⟩ = some ⟨0,[false]++Q,R⟩ := by rfl

theorem oneR (L R : List Bool) :
    run0 table 2 ⟨0,[false]++L,P++R⟩ = some ⟨0,[false]++Q++L,R⟩ := by rfl

theorem endR (L : List Bool) :
    run0 table 2 ⟨0,[false]++L,[true]⟩ = some ⟨0,[false]++Q++L,[]⟩ := by rfl

theorem turnR (L : List Bool) :
    run0 table 2 ⟨0,[false]++L,[]⟩ = some ⟨2,[true]++L,[true]⟩ := by rfl

theorem oneL (L R : List Bool) :
    run0 table 2 ⟨2,P++L,R⟩ = some ⟨2,L,P++R⟩ := by rfl

theorem endL (R : List Bool) :
    run0 table 4 ⟨2,[true],R⟩ = some ⟨0,[],P++P++R⟩ := by rfl

theorem grow (n : Nat) : run0 table (4*n+14) (A (n+1)) = some (A (n+4)) := by
  have h1 : run0 table 2 (A (n+1)) = some ⟨0,[false]++Q,rep P n++[true]⟩ := by
    simpa only [A,rep,List.append_assoc] using beginR (rep P n++[true])
  have h2 := sweepR table 0 [false] [] P Q 2
    (by simpa only [List.nil_append] using oneR) n Q [true]
  have h2' : run0 table (2*n) ⟨0,[false]++Q,rep P n++[true]⟩ =
      some ⟨0,[false]++rep Q (n+1),[true]⟩ := by
    simpa only [List.nil_append,List.append_assoc,rep,rep_snoc] using h2
  have h3 := endR (rep Q (n+1))
  have h3' : run0 table 2 ⟨0,[false]++rep Q (n+1),[true]⟩ =
      some ⟨0,[false]++rep Q (n+2),[]⟩ := by
    simpa only [rep,List.append_assoc] using h3
  have h4 := turnR (rep Q (n+2))
  have rot : [true] ++ rep Q (n+2) = rep P (n+2) ++ [true] := by
    exact rotate true [false] (n+2)
  rw [rot] at h4
  have h5 := sweepL table 2 [] [] P P 2
    (by simpa only [List.nil_append] using oneL) (n+2) [true] [true]
  have h5' : run0 table (2*(n+2)) ⟨2,rep P (n+2)++[true],[true]⟩ =
      some ⟨2,[true],rep P (n+2)++[true]⟩ := by simpa only [List.nil_append] using h5
  have h6 := endL (rep P (n+2)++[true])
  have H := join0 (join0 (join0 (join0 (join0 h1 h2') h3') h4) h5') h6
  rw [show 2+2*n+2+2+2*(n+2)+4 = 4*n+14 by omega] at H
  simpa only [A,rep,List.append_assoc] using H

def family (k : Nat) := A (3*k+2)
def cost (k : Nat) := 12*k+18

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_growth table family 6 cost seed (fun k => by simp [cost]) _ m hm
  intro k
  have H := grow (3*k+1)
  simpa only [family,cost,show 3*k+1+1 = 3*k+2 by omega,
    show 3*k+1+4 = 3*(k+1)+2 by omega,
    show 4*(3*k+1)+14 = 12*k+18 by omega] using H

theorem weighted (B : Nat) (m : Machine) (hm : compatible table m) : BB6.Agent13BlankDelay.WeightedBound B m := by
  intro k d hk hd
  have h := never m hm (k+1)
  rw [hk.2] at h
  contradiction

def subentry (b : Nat) : PartialMachine := fromCodes #[8,25,11,b,17,13,11,25,3,25,25,25]

theorem source_compatible (b : Nat) (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (hb : b < 25) (he : m (4,false) = decode 3) (hq : m (1,true) = decode b) :
    compatible (subentry b) m := by
  have hdom := BB6.Agent48Box11.sourceMatch_sound _ BB6.Agent48Box11.sourceIndex11 m hm
  have hi := BB6.Agent48Box11.initial_compatible m hdom
  have h1 := compatible_refine BB6.Agent48Box11.initial m (4,false) hi
  have h2 := compatible_refine _ m (1,true) h1
  rw [he,hq] at h2
  have hcheck : (List.range 25).all (fun b => BB6.Agent49Box6.partialEq
    (refine (refine BB6.Agent48Box11.initial (4,false) (decode 3)) (1,true) (decode b)) (subentry b)) = true := by decide +kernel
  rw [partialEq_sound (List.all_eq_true.mp hcheck b (List.mem_range.mpr hb))] at h2
  exact h2

theorem source_never (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 3) (hq : m (1,true) = decode 2) : NeverHalts m :=
  never m (source_compatible 2 m hm (by decide) he hq)

theorem source_weighted (B : Nat) (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 3) (hq : m (1,true) = decode 2) : WeightedBound B m :=
  weighted B m (source_compatible 2 m hm (by decide) he hq)

theorem source_b1halt (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 3) (hq : m (1,true) = decode 0) : WeightedBound 13 m := by
  have hi := source_compatible 0 m hm (by decide) he hq
  exact ordinary_weighted 13 8 (by decide) m
    (BB6.Agent48Box12.haltCheck_sound 8 (subentry 0) 7 (by decide +kernel) m hi)

#print axioms grow
#print axioms never
#print axioms weighted
#print axioms source_never
#print axioms source_weighted
#print axioms source_b1halt
end BB6.Agent48Box11E3B2
