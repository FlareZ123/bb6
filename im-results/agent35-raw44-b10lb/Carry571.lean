import SweepPumping
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

namespace BB6Coverage.Agent35.Raw44Carry571
open BB6Coverage Agent31Pump

/-- Raw44 B1=0LB hard leaf 571. A1 is the only unassigned transition. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,true,3⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,true,3⟩)
  | _,_ => none
abbrev Bits := List Bool
abbrev o := true
abbrev z := false
def U : Bits := [o,o,o]
def P : Bits := [o,z,o]
def C1 (L R : Bits) : Z0 := ⟨2,o::L,R⟩
def C0 (L R : Bits) : Z0 := ⟨2,z::L,R⟩
def B1 (L R : Bits) : Z0 := ⟨1,o::L,R⟩
/-- Every run has an initial triple. The terminal/carry residue is 2;
    the stop residue is 0 and has three separator zeros. -/
inductive W where
  | last (k : Nat)
  | stop (k : Nat) (w : W)
  | carry (k : Nat) (w : W)
def tailEnc : W → Bits
  | .last k => rep U k ++ [o,o]
  | .stop k w => rep U k ++ [z,z,z] ++ U ++ tailEnc w
  | .carry k w => rep U k ++ [o,o,z] ++ U ++ tailEnc w
def enc (w : W) : Bits := U ++ tailEnc w
def inc : W → W
  | .last k => .stop k (.last 0)
  | .stop k w => .carry (k+1) w
  | .carry k w => .stop k (inc w)

theorem fwd1 (L R : Bits) : run0 table 5 (C1 L (U++R)) = some (C1 (P++L) R) := rfl
theorem fwd (n : Nat) (L R : Bits) : run0 table (5*n) (C1 L (rep U n++R)) = some (C1 (rep P n++L) R) :=
  sweepR table 2 [o] [] U P 5 fwd1 n L R
theorem back1 (L R : Bits) : run0 table 7 (C0 ([o,o]++P++L) (z::R)) = some (C0 ([o,o]++L) (z::(U++R))) := rfl
theorem back (n : Nat) (L R : Bits) : run0 table (7*n) (C0 ([o,o]++rep P n++L) (z::R)) = some (C0 ([o,o]++L) (z::(rep U n++R))) :=
  sweepL table 2 [z,o,o] [z] P U 7 back1 n L R
theorem stopTurn (L R : Bits) : run0 table 7 (C1 (P++L) (z::z::z::R)) = some (C0 ([o,o]++L) ([z,o,o,z]++R)) := rfl
theorem stopNil (L : Bits) : run0 table 7 (C1 (P++L) []) = some (C0 ([o,o]++L) [z,o,o]) := rfl
theorem carryTurn (L R : Bits) : run0 table 12 (C1 (P++L) (o::o::z::R)) = some (C1 ([o,o,o]++L) (U++R)) := rfl
theorem carryNil (L : Bits) : run0 table 12 (C1 (P++L) [o,o]) = some (C1 ([o,o,o]++L) U) := rfl
theorem unwind (L R : Bits) : run0 table 10 (C0 ([o,o,o,o,o]++P++L) (z::R)) = some (C0 ([o,o]++L) ([z,z,z,z]++U++R)) := rfl

def scanCost : W → Nat
  | .last k => 5*(k+2)+12+5+7+10+7*k
  | .stop k _ => 5*(k+2)+7+7*(k+1)
  | .carry k w => 5*(k+2)+12+scanCost w+10+7*k

theorem scan (w : W) (L : Bits) :
    run0 table (scanCost w) (C1 L (U++enc w)) =
      some (C0 ([o,o]++L) (z::tailEnc (inc w))) := by
  induction w generalizing L with
  | last k =>
    have h₁ := fwd (k+2) L [o,o]
    have h₂ := carryNil (P++rep P k++L)
    have h₃ := fwd1 ([o,o,o]++P++rep P k++L) []
    have h₄ := stopNil ([o,o,o]++P++rep P k++L)
    have h₅ := unwind (rep P k++L) [o,o]
    have h₆ := back k L ([z,z,z]++U++[o,o])
    have h₁' : run0 table (5*(k+2)) (C1 L (U++enc (.last k))) = some (C1 (P++P++rep P k++L) [o,o]) := by
      simpa only [enc,tailEnc,rep,List.append_assoc] using h₁
    have h₂' : run0 table 12 (C1 (P++P++rep P k++L) [o,o]) = some (C1 ([o,o,o]++P++rep P k++L) U) := by
      simpa only [List.append_assoc] using h₂
    have h₄' : run0 table 7 (C1 (P++([o,o,o]++P++rep P k++L)) []) = some (C0 ([o,o,o,o,o]++P++rep P k++L) [z,o,o]) := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h₄
    have h₅' : run0 table 10 (C0 ([o,o,o,o,o]++P++rep P k++L) [z,o,o]) = some (C0 ([o,o]++rep P k++L) (z::([z,z,z]++U++[o,o]))) := by
      exact h₅
    have h := join0 (join0 (join0 (join0 (join0 h₁' h₂') h₃) h₄') h₅') h₆
    simpa only [scanCost,inc,tailEnc,rep,List.append_assoc,List.cons_append,List.nil_append] using h
  | stop k w ih =>
    have h₁ := fwd (k+2) L ([z,z,z]++enc w)
    have h₂ := stopTurn (rep P (k+1)++L) (enc w)
    have h₃ := back (k+1) L ([o,o,z]++enc w)
    have h₁' : run0 table (5*(k+2)) (C1 L (U++enc (.stop k w))) = some (C1 (P++(rep P (k+1)++L)) ([z,z,z]++enc w)) := by
      simpa only [enc,tailEnc,rep,List.append_assoc] using h₁
    have h₂' : run0 table 7 (C1 (P++(rep P (k+1)++L)) ([z,z,z]++enc w)) = some (C0 ([o,o]++rep P (k+1)++L) (z::([o,o,z]++enc w))) := by
      exact h₂
    have h := join0 (join0 h₁' h₂') h₃
    simpa only [scanCost,inc,tailEnc,enc,List.append_assoc] using h
  | carry k w ih =>
    have h₁ := fwd (k+2) L ([o,o,z]++enc w)
    have h₂ := carryTurn (P++rep P k++L) (enc w)
    have h₃ := ih ([o,o,o]++P++rep P k++L)
    have h₄ := unwind (rep P k++L) (tailEnc (inc w))
    have h₅ := back k L ([z,z,z]++enc (inc w))
    have h₁' : run0 table (5*(k+2)) (C1 L (U++enc (.carry k w))) = some (C1 (P++P++rep P k++L) ([o,o,z]++enc w)) := by
      simpa only [enc,tailEnc,rep,List.append_assoc] using h₁
    have h₂' : run0 table 12 (C1 (P++P++rep P k++L) ([o,o,z]++enc w)) = some (C1 ([o,o,o]++P++rep P k++L) (U++enc w)) := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h₂
    have h₃' : run0 table (scanCost w) (C1 ([o,o,o]++P++rep P k++L) (U++enc w)) = some (C0 ([o,o,o,o,o]++P++rep P k++L) (z::tailEnc (inc w))) := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h₃
    have h₄' : run0 table 10 (C0 ([o,o,o,o,o]++P++rep P k++L) (z::tailEnc (inc w))) = some (C0 ([o,o]++rep P k++L) (z::([z,z,z]++enc (inc w)))) := by
      simpa only [enc,List.append_assoc,List.cons_append,List.nil_append] using h₄
    have h := join0 (join0 (join0 (join0 h₁' h₂') h₃') h₄') h₅
    simpa only [scanCost,inc,tailEnc,enc,List.append_assoc] using h

def stageA (n : Nat) (w : W) : Z0 := C0 [o] ([o]++rep U (n+1)++[z,z,z]++enc w)
def stageB (n : Nat) (w : W) : Z0 := C0 [o] ([o]++rep U (n+2)++[o,o,z]++enc w)
theorem prep (R : Bits) : run0 table 3 (C0 [o] (o::R)) = some (C1 [o,o] R) := rfl
theorem finish (R : Bits) : run0 table 22 (C0 [o,o,o,o] (z::R)) = some (C0 [o] ([o,o,o,o,o,o,o]++R)) := rfl
def aCost (n : Nat) : Nat := 3+5*(n+1)+7+7*n+22
def bCost (n : Nat) (w : W) : Nat := 3+5*(n+2)+12+scanCost w+10+7*n+22
theorem aToB (n : Nat) (w : W) : run0 table (aCost n) (stageA n w) = some (stageB n w) := by
  have h₁ := prep (rep U (n+1)++[z,z,z]++enc w)
  have h₂ := fwd (n+1) [o,o] ([z,z,z]++enc w)
  have h₃ := stopTurn (rep P n++[o,o]) (enc w)
  have h₄ := back n [o,o] ([o,o,z]++enc w)
  have h₅ := finish (rep U n++([o,o,z]++enc w))
  have h₁' : run0 table 3 (stageA n w) = some (C1 [o,o] (rep U (n+1)++([z,z,z]++enc w))) := by
    simpa only [stageA,List.append_assoc,List.cons_append,List.nil_append] using h₁
  have h₃' : run0 table 7 (C1 (rep P (n+1)++[o,o]) ([z,z,z]++enc w)) = some (C0 ([o,o]++rep P n++[o,o]) (z::([o,o,z]++enc w))) := by
    simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using h₃
  have h := join0 (join0 (join0 (join0 h₁' h₂) h₃') h₄) h₅
  simpa only [stageB,aCost,rep,U,List.append_assoc,List.cons_append,List.nil_append] using h

theorem bToA (n : Nat) (w : W) : run0 table (bCost n w) (stageB n w) = some (stageA (n+1) (inc w)) := by
  have h₁ := prep (rep U (n+2)++[o,o,z]++enc w)
  have h₂ := fwd (n+2) [o,o] ([o,o,z]++enc w)
  have h₃ := carryTurn (P++rep P n++[o,o]) (enc w)
  have h₄ := scan w ([o,o,o]++P++rep P n++[o,o])
  have h₅ := unwind (rep P n++[o,o]) (tailEnc (inc w))
  have h₆ := back n [o,o] ([z,z,z]++enc (inc w))
  have h₇ := finish (rep U n++([z,z,z]++enc (inc w)))
  have h₁' : run0 table 3 (stageB n w) = some (C1 [o,o] (rep U (n+2)++([o,o,z]++enc w))) := by
    simpa only [stageB,List.append_assoc,List.cons_append,List.nil_append] using h₁
  have h₃' : run0 table 12 (C1 (rep P (n+2)++[o,o]) ([o,o,z]++enc w)) = some (C1 ([o,o,o]++P++rep P n++[o,o]) (U++enc w)) := by
    simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using h₃
  have h₄' : run0 table (scanCost w) (C1 ([o,o,o]++P++rep P n++[o,o]) (U++enc w)) = some (C0 ([o,o,o,o,o]++P++rep P n++[o,o]) (z::tailEnc (inc w))) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h₄
  have h₅' : run0 table 10 (C0 ([o,o,o,o,o]++P++rep P n++[o,o]) (z::tailEnc (inc w))) = some (C0 ([o,o]++rep P n++[o,o]) (z::([z,z,z]++enc (inc w)))) := by
    simpa only [enc,List.append_assoc,List.cons_append,List.nil_append] using h₅
  have h := join0 (join0 (join0 (join0 (join0 (join0 h₁' h₂) h₃') h₄') h₅') h₆) h₇
  simpa only [bCost,stageA,rep,U,List.append_assoc,List.cons_append,List.nil_append] using h

def word : Nat → W
  | 0 => .last 0
  | n+1 => inc (word n)
def family (n : Nat) : Z0 := stageA (n+11) (word n)
def cost (n : Nat) : Nat := aCost (n+11) + bCost (n+11) (word n)
theorem first : run0 table 854 ⟨0,[],[]⟩ = some (family 0) := by decide +kernel
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have h := join0 (aToB (n+11) (word n)) (bToA (n+11) (word n))
  simpa only [cost,family,word,show n+11+1=n+1+11 by omega] using h
theorem positive (n : Nat) : 0 < cost n := by unfold cost aCost; omega
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 854 cost first positive growth m hm
#print axioms never
#print axioms growth
end BB6Coverage.Agent35.Raw44Carry571
