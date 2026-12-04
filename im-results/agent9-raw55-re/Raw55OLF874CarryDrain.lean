import Raw55OLF874PositiveCarry

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9Raw55OLF874CarryDrain
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent9Raw55OLF874Macro
open BB6.Agent9Raw55OLF874Packets BB6.Agent9Raw55OLF874Alternating
open BB6.Agent9Raw55OLF874Heterogeneous BB6.Agent9Raw55OLF874FlagTurn
open BB6.Agent9Raw55OLF874ZeroCarry BB6.Agent9Raw55OLF874PositiveCarry

def zpad (n : Nat) : List Bool := List.replicate n false
def frame10 : List Bool := [true,false]
def threeOnes : List Bool := [true,true,true]

/-- Rotate the six-bit output S decoder through the persistent D10 frame. -/
theorem drainS_one (L R : List Bool) :
    run0 table 8 (D (frame10++L) (S++R)) =
      some (D (frame10++Zrot++L) R) := by rfl

theorem drainS (n : Nat) (L R : List Bool) :
    run0 table (8*n) (D (frame10++L) (rep S n++R)) =
      some (D (frame10++rep Zrot n++L) R) := by
  simpa only [D,List.nil_append] using
    sweepR table 3 frame10 [] S Zrot 8 drainS_one n L R

/-- The nonneutral 001 delimiter is safe at D10, not arbitrary D1. -/
theorem drainK (L R : List Bool) :
    run0 table 17 (D (frame10++L) (K0++R)) =
      some (D (frame10++threeOnes++L) R) := by rfl

def drainTail (t m : Nat) (L : List Bool) :=
  rep Zrot m ++ threeOnes ++ rep Zrot t ++ L

def restoreTail (k t m : Nat) (L : List Bool) :=
  [true,true,false] ++ rep revAlt k ++ [false] ++ drainTail t m L

def returnCost (k t m : Nat) := 8*t+17+8*m+2*k+7

/-- Decode the whole nonneutral two-cluster carry suffix without inspecting
    the older right packet stack or the untouched left suffix. -/
theorem drain (k t m : Nat) (L R : List Bool) :
    run0 table (returnCost k t m)
      (D (frame10++L) (rep S t++K0++rep S m++rep alt k++Z3++R)) =
      some (B (false::restoreTail k t m L) R) := by
  have h1 := drainS t L (K0++rep S m++rep alt k++Z3++R)
  have h2 := drainK (rep Zrot t++L) (rep S m++rep alt k++Z3++R)
  have h3 := drainS m (threeOnes++rep Zrot t++L) (rep alt k++Z3++R)
  have h4 := right_pairs k (false::drainTail t m L) (Z3++R)
  have h5 := right_finish (rep revAlt k++false::drainTail t m L) R
  have h12 := join0 h1 (by simpa only [List.append_assoc] using h2)
  have h123 := join0 h12 (by simpa only [List.append_assoc] using h3)
  have h1234 := join0 h123 (by
    simpa only [frame10,drainTail,List.cons_append,List.nil_append,List.append_assoc] using h4)
  have h := join0 h1234 (by simpa only [Z3,drainTail,List.append_assoc] using h5)
  simpa only [returnCost,restoreTail,drainTail,List.cons_append,List.nil_append,List.append_assoc] using h

theorem rotateDrain (k t m : Nat) (L : List Bool) :
    four++restoreTail k t m L = cluster6 k++drainTail t m L := by
  calc
    _ = six++([false]++rep revAlt k)++[false]++drainTail t m L := by
      simp only [restoreTail,four,six,List.append_assoc,List.cons_append,List.nil_append]
    _ = _ := by
      rw [rotate_alt]
      simp only [cluster6,List.append_assoc,List.cons_append,List.nil_append]

def zeroCapZeros : Bool → Phase → Nat
  | false,.p0 => 3
  | true,.p0 => 5
  | false,.p1 => 4
  | true,.p1 => 6
  | false,.p2 => 2
  | true,.p2 => 1

def zeroCapCost : Bool → Phase → Nat
  | false,.p0 => 69
  | true,.p0 => 196
  | false,.p1 => 119
  | true,.p1 => 300
  | false,.p2 => 59
  | true,.p2 => 46

def zeroCapTail : Bool → Phase → List Bool
  | false,.p0 => [true,true,true,true,true,true,true,true,true,true,true,true]
  | true,.p0 => [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]
  | false,.p1 => [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]
  | true,.p1 => [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]
  | false,.p2 => [true,true,true,true,false,false,true,true,true,true,true,true,true,true,true]
  | true,.p2 => [true,true,true,true,false,false,true,true,true,true,true,true,false,false,true]

theorem zeroCap (even : Bool) (d : Phase) (L R : List Bool) :
    run0 table (zeroCapCost even d)
      ⟨outState even d,zpad (zeroCapZeros even d)++L,outPrefix even d++R⟩ =
      some (D (frame10++zeroCapTail even d++L) R) := by
  cases even <;> cases d <;> rfl

def oddCapZeros : Phase → Small → Nat
  | .p0,.s0 => 1
  | .p0,.s1 => 3
  | .p0,.s2 => 3
  | .p0,.s3 => 3
  | .p0,.s4 => 1
  | .p1,.s0 => 5
  | .p1,.s1 => 9
  | .p1,.s2 => 7
  | .p1,.s3 => 8
  | .p1,.s4 => 6
  | .p2,.s0 => 3
  | .p2,.s1 => 2
  | .p2,.s2 => 4
  | .p2,.s3 => 3
  | .p2,.s4 => 1

def oddCapCost : Phase → Small → Nat
  | .p0,.s0 => 45
  | .p0,.s1 => 109
  | .p0,.s2 => 131
  | .p0,.s3 => 175
  | .p0,.s4 => 123
  | .p1,.s0 => 213
  | .p1,.s1 => 529
  | .p1,.s2 => 411
  | .p1,.s3 => 507
  | .p1,.s4 => 511
  | .p2,.s0 => 103
  | .p2,.s1 => 233
  | .p2,.s2 => 253
  | .p2,.s3 => 297
  | .p2,.s4 => 237

def oddCapTail : Phase → Small → List Bool
  | .p0,.s0 => [true,true,true,true,true,true,true,true,true,false,false,true]
  | .p0,.s1 => [true,true,true,true,true,true,true,true,true,false,true,false,false,true,true,true]
  | .p0,.s2 => [true,true,true,true,true,true,true,true,true,false,true,false,true,false,true,false,false,true]
  | .p0,.s3 => [true,true,true,true,true,true,true,true,true,false,true,false,true,false,true,false,false,true,false,true]
  | .p0,.s4 => [true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true]
  | .p1,.s0 => [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]
  | .p1,.s1 => [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]
  | .p1,.s2 => [true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true]
  | .p1,.s3 => [true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true]
  | .p1,.s4 => [true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true]
  | .p2,.s0 => [true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,false,false,true]
  | .p2,.s1 => [true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,false,true]
  | .p2,.s2 => [true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,true,false,false,true,true,true]
  | .p2,.s3 => [true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,true,false,false,true,true,true,true]
  | .p2,.s4 => [true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,false,true,false,true,true,true,true,true,true]

theorem oddCap (d : Phase) (n : Small) (L R : List Bool) :
    run0 table (oddCapCost d n)
      ⟨smallFState d n,zpad (oddCapZeros d n)++L,smallFPrefix d n++R⟩ =
      some (D (frame10++oddCapTail d n++L) R) := by
  cases d <;> cases n <;> rfl

/-- The exact universal right-drain interface. Any leftward transfer with
    the indicated suffix and an arbitrary-tail finite cap can be consumed
    in the existing heterogeneous section, including the original clock. -/
theorem sectionFromCarry
    (xs : List (Nat × Nat)) (input : List Bool) (q : Fin 6)
    (p o : List Bool) (j c cc k t m : Nat)
    (transfer : ∀ L R, run0 table c (B ([true,false]++input++L) R) =
      some ⟨q,L,p++rep S t++K0++rep S m++rep alt k++Z3++R⟩)
    (cap : ∀ L R, run0 table cc ⟨q,zpad j++L,p++R⟩ =
      some (D (frame10++o++L) R))
    (L R : List Bool) :
    run0 table (55+totalCost xs+(c+cc+returnCost k t m))
      (B (H++leftWord xs++input++zpad j++L) (fiveZeros++R)) =
      some (B (H++outWord xs++cluster6 k++drainTail t m (o++L)) R) := by
  let old := codeWord xs++Q++R
  have h1 := transfer (zpad j++L) old
  have h2 := cap L (rep S t++K0++rep S m++rep alt k++Z3++old)
  have h3 := drain k t m (o++L) old
  have h12 := join0 h1 (by simpa only [List.append_assoc] using h2)
  have h := join0 h12 (by simpa only [List.append_assoc] using h3)
  have ret := section_word xs (c+cc+returnCost k t m) (input++zpad j++L)
      (restoreTail k t m (o++L)) R
      (by simpa only [old,List.append_assoc] using h)
  simpa only [List.append_assoc,rotateDrain] using ret

def zeroInput (k m t : Nat) (even : Bool) (d : Phase) :=
  c0 k m ++ (inRun even (3*t+d.idx)).tail

def zeroTransferCost (k m t : Nat) (even : Bool) (d : Phase) :=
  2*k+75+60*m+feedCost even d.idx+baseCost even d+72*t

/-- Complete return for all six residue-zero/zero-alternation follower
    phases, provided the indicated bounded zero prefix follows the cluster. -/
theorem zeroSection (xs : List (Nat × Nat)) (k m t : Nat)
    (even : Bool) (d : Phase) (L R : List Bool) :
    run0 table (55+totalCost xs+
        (zeroTransferCost k m t even d+zeroCapCost even d+returnCost k t m))
      (B (H++leftWord xs++zeroInput k m t even d++
        zpad (zeroCapZeros even d)++L) (fiveZeros++R)) =
      some (B (H++outWord xs++cluster6 k++
        drainTail t m (zeroCapTail even d++L)) R) := by
  apply sectionFromCarry xs (zeroInput k m t even d) (outState even d)
    (outPrefix even d) (zeroCapTail even d) (zeroCapZeros even d)
    (zeroTransferCost k m t even d) (zeroCapCost even d) k t m
  · intro l r
    simpa only [zeroInput,zeroTransferCost,List.append_assoc] using
      cascade k m t even d l r
  · exact zeroCap even d

def oddInput (k m t : Nat) (d : Phase) (n : Small) :=
  c0 k m ++ [true] ++ rep pair (3*t+d.idx) ++ alt ++ rep alt n.idx ++ zz

def oddTransferCost (k m t : Nat) (d : Phase) (n : Small) :=
  2*k+75+60*m+(4*d.idx+17+oddCost d+72*t+smallFCost d n)

theorem oddTransfer (k m t : Nat) (d : Phase) (n : Small) (L R : List Bool) :
    run0 table (oddTransferCost k m t d n)
      (B ([true,false]++oddInput k m t d n++L) R) =
      some ⟨smallFState d n,L,smallFPrefix d n++rep S t++K0++
        rep S m++rep alt k++Z3++R⟩ := by
  have h1 := left0 k m
    ([true]++rep pair (3*t+d.idx)++alt++rep alt n.idx++zz++L) R
  have h2 := oddSmall d t n L (rep S m++rep alt k++Z3++R)
  have h1' : run0 table (2*k+75+60*m)
      (B ([true,false]++oddInput k m t d n++L) R) =
      some (B (rep pair (3*t+d.idx+1)++alt++rep alt n.idx++zz++L)
        (Y++(rep S m++rep alt k++Z3++R))) := by
    simpa only [oddInput,r0,rep,pair,List.append_assoc,List.cons_append,List.nil_append] using h1
  have h := join0 h1' h2
  simpa only [oddTransferCost,List.append_assoc] using h

/-- Complete return for the 15 odd-run, one-to-five alternating follower
    phases with the indicated bounded zero prefix. -/
theorem oddSection (xs : List (Nat × Nat)) (k m t : Nat)
    (d : Phase) (n : Small) (L R : List Bool) :
    run0 table (55+totalCost xs+
        (oddTransferCost k m t d n+oddCapCost d n+returnCost k t m))
      (B (H++leftWord xs++oddInput k m t d n++
        zpad (oddCapZeros d n)++L) (fiveZeros++R)) =
      some (B (H++outWord xs++cluster6 k++
        drainTail t m (oddCapTail d n++L)) R) := by
  exact sectionFromCarry xs (oddInput k m t d n) (smallFState d n)
    (smallFPrefix d n) (oddCapTail d n) (oddCapZeros d n)
    (oddTransferCost k m t d n) (oddCapCost d n) k t m
    (oddTransfer k m t d n) (oddCap d n) L R

#print axioms drainS_one
#print axioms drainK
#print axioms drain
#print axioms zeroCap
#print axioms oddCap
#print axioms sectionFromCarry
#print axioms zeroSection
#print axioms oddTransfer
#print axioms oddSection

end BB6.Agent9Raw55OLF874CarryDrain
