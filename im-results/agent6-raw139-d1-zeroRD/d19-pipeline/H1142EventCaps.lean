import H1142Phase2

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142

/-! Event caps for the exact one-sided driver. The local rows were discovered
    in a finite trace, but every row is checked for arbitrary untouched tails.
    They need not exhaust all future states. -/

structure InteriorEvent where
  a : List Bool
  b : List Bool
  c : List Bool
  d : List Bool
  cost : Nat
  positive : 0 < cost
  sound : ∀ (i : Phase) (L R : List Bool),
    rightRun cost ⟨i,2,a ++ L,b ++ R⟩ = some ⟨i,2,c ++ L,d ++ R⟩

structure BoundaryEvent where
  i : Phase
  j : Phase
  q : Q
  z : Q
  a : List Bool
  b : List Bool
  c : List Bool
  d : List Bool
  cost : Nat
  positive : 0 < cost
  sound : ∀ (R : List Bool),
    rightRun cost ⟨i,q,a,b ++ R⟩ = some ⟨j,z,c,d ++ R⟩

def interiorEvent0 : InteriorEvent where
  a := bits "0"
  b := bits "0000"
  c := bits "1101"
  d := bits "0"
  cost := 5
  positive := by decide
  sound := by intro i L R; rfl

def interiorEvent1 : InteriorEvent where
  a := bits "1"
  b := bits "0010101"
  c := bits "0100"
  d := bits "0000"
  cost := 13
  positive := by decide
  sound := by intro i L R; rfl

def interiorEvent2 : InteriorEvent where
  a := bits "1"
  b := bits "001001"
  c := bits "100"
  d := bits "0000"
  cost := 10
  positive := by decide
  sound := by intro i L R; rfl

def interiorEvent3 : InteriorEvent where
  a := bits "10"
  b := bits "000"
  c := bits ""
  d := bits "00001"
  cost := 10
  positive := by decide
  sound := by intro i L R; rfl

def interiorEvent4 : InteriorEvent where
  a := bits "1"
  b := bits "0100"
  c := bits ""
  d := bits "00001"
  cost := 11
  positive := by decide
  sound := by intro i L R; rfl

def interiorEvent5 : InteriorEvent where
  a := bits "110"
  b := bits "000"
  c := bits ""
  d := bits "000001"
  cost := 11
  positive := by decide
  sound := by intro i L R; rfl

def interiorEvent6 : InteriorEvent where
  a := bits "1"
  b := bits "0101101"
  c := bits "01000"
  d := bits "000"
  cost := 10
  positive := by decide
  sound := by intro i L R; rfl

def interiorEvent7 : InteriorEvent where
  a := bits "1"
  b := bits "01010101"
  c := bits "01000"
  d := bits "0000"
  cost := 14
  positive := by decide
  sound := by intro i L R; rfl

def interiorEvent8 : InteriorEvent where
  a := bits "1"
  b := bits "00101101"
  c := bits "00100"
  d := bits "0000"
  cost := 16
  positive := by decide
  sound := by intro i L R; rfl

def interiorEvent9 : InteriorEvent where
  a := bits "1"
  b := bits "0101001"
  c := bits "1000"
  d := bits "0000"
  cost := 11
  positive := by decide
  sound := by intro i L R; rfl

def interiorEvent10 : InteriorEvent where
  a := bits "0"
  b := bits "0001"
  c := bits "1"
  d := bits "0000"
  cost := 8
  positive := by decide
  sound := by intro i L R; rfl

def interiorEvent11 : InteriorEvent where
  a := bits "1"
  b := bits "0010100"
  c := bits "1100100"
  d := bits "0"
  cost := 10
  positive := by decide
  sound := by intro i L R; rfl

def interiorEvent12 : InteriorEvent where
  a := bits "1"
  b := bits "001101"
  c := bits "0100"
  d := bits "000"
  cost := 9
  positive := by decide
  sound := by intro i L R; rfl

def interiorEvent13 : InteriorEvent where
  a := bits "1"
  b := bits "001000"
  c := bits "110100"
  d := bits "0"
  cost := 7
  positive := by decide
  sound := by intro i L R; rfl

def interiorEvent14 : InteriorEvent where
  a := bits "1"
  b := bits "0101100"
  c := bits "1001000"
  d := bits "0"
  cost := 8
  positive := by decide
  sound := by intro i L R; rfl

def interiorEvent15 : InteriorEvent where
  a := bits "1"
  b := bits "01010100"
  c := bits "11001000"
  d := bits "0"
  cost := 11
  positive := by decide
  sound := by intro i L R; rfl

def interiorEvent16 : InteriorEvent where
  a := bits "1"
  b := bits "010101101"
  c := bits "001000"
  d := bits "0000"
  cost := 17
  positive := by decide
  sound := by intro i L R; rfl

def interiorEvent17 : InteriorEvent where
  a := bits "1"
  b := bits "011010101"
  c := bits "010000"
  d := bits "0000"
  cost := 15
  positive := by decide
  sound := by intro i L R; rfl

def interiorEvent18 : InteriorEvent where
  a := bits "1"
  b := bits "0101000"
  c := bits "1101000"
  d := bits "0"
  cost := 8
  positive := by decide
  sound := by intro i L R; rfl

def interiorEvent19 : InteriorEvent where
  a := bits "1"
  b := bits "00101100"
  c := bits "11000100"
  d := bits "0"
  cost := 13
  positive := by decide
  sound := by intro i L R; rfl

def boundaryEvent0 : BoundaryEvent where
  i := 0
  j := 1
  q := 2
  z := 3
  a := bits ""
  b := bits "1"
  c := bits ""
  d := bits "0"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent1 : BoundaryEvent where
  i := 1
  j := 2
  q := 3
  z := 3
  a := bits ""
  b := bits "00"
  c := bits ""
  d := bits "01"
  cost := 3
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent2 : BoundaryEvent where
  i := 2
  j := 2
  q := 3
  z := 2
  a := bits ""
  b := bits "010101"
  c := bits "01"
  d := bits "0000"
  cost := 10
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent3 : BoundaryEvent where
  i := 2
  j := 3
  q := 2
  z := 0
  a := bits "11"
  b := bits "000"
  c := bits ""
  d := bits "00001"
  cost := 11
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent4 : BoundaryEvent where
  i := 3
  j := 3
  q := 0
  z := 2
  a := bits ""
  b := bits "000"
  c := bits "11"
  d := bits "0"
  cost := 2
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent5 : BoundaryEvent where
  i := 3
  j := 4
  q := 2
  z := 3
  a := bits "11"
  b := bits "000"
  c := bits ""
  d := bits "00001"
  cost := 11
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent6 : BoundaryEvent where
  i := 4
  j := 5
  q := 3
  z := 1
  a := bits ""
  b := bits "00"
  c := bits ""
  d := bits "01"
  cost := 3
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent7 : BoundaryEvent where
  i := 5
  j := 6
  q := 1
  z := 4
  a := bits ""
  b := bits "01"
  c := bits ""
  d := bits "00"
  cost := 3
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent8 : BoundaryEvent where
  i := 6
  j := 7
  q := 4
  z := 3
  a := bits ""
  b := bits "0"
  c := bits ""
  d := bits "1"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent9 : BoundaryEvent where
  i := 7
  j := 8
  q := 3
  z := 2
  a := bits ""
  b := bits "100"
  c := bits ""
  d := bits "101"
  cost := 5
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent10 : BoundaryEvent where
  i := 8
  j := 9
  q := 2
  z := 4
  a := bits ""
  b := bits "1"
  c := bits ""
  d := bits "0"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent11 : BoundaryEvent where
  i := 9
  j := 10
  q := 4
  z := 1
  a := bits ""
  b := bits "0"
  c := bits ""
  d := bits "1"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent12 : BoundaryEvent where
  i := 10
  j := 11
  q := 1
  z := 0
  a := bits ""
  b := bits "1"
  c := bits ""
  d := bits "0"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent13 : BoundaryEvent where
  i := 11
  j := 12
  q := 0
  z := 0
  a := bits ""
  b := bits "001"
  c := bits ""
  d := bits "000"
  cost := 5
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent14 : BoundaryEvent where
  i := 12
  j := 12
  q := 0
  z := 2
  a := bits ""
  b := bits "000"
  c := bits "11"
  d := bits "0"
  cost := 2
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent15 : BoundaryEvent where
  i := 12
  j := 13
  q := 2
  z := 3
  a := bits "11"
  b := bits "000"
  c := bits ""
  d := bits "00001"
  cost := 11
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent16 : BoundaryEvent where
  i := 13
  j := 14
  q := 3
  z := 3
  a := bits ""
  b := bits "00"
  c := bits ""
  d := bits "01"
  cost := 3
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent17 : BoundaryEvent where
  i := 14
  j := 14
  q := 3
  z := 2
  a := bits ""
  b := bits "01001"
  c := bits "1"
  d := bits "0000"
  cost := 7
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent18 : BoundaryEvent where
  i := 14
  j := 15
  q := 2
  z := 0
  a := bits "1"
  b := bits "000"
  c := bits ""
  d := bits "0001"
  cost := 10
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent19 : BoundaryEvent where
  i := 15
  j := 15
  q := 0
  z := 2
  a := bits ""
  b := bits "000"
  c := bits "11"
  d := bits "0"
  cost := 2
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent20 : BoundaryEvent where
  i := 15
  j := 16
  q := 2
  z := 3
  a := bits "1"
  b := bits "000"
  c := bits ""
  d := bits "0001"
  cost := 10
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent21 : BoundaryEvent where
  i := 16
  j := 17
  q := 3
  z := 0
  a := bits ""
  b := bits "00"
  c := bits ""
  d := bits "01"
  cost := 3
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent22 : BoundaryEvent where
  i := 17
  j := 17
  q := 0
  z := 2
  a := bits ""
  b := bits "0101"
  c := bits ""
  d := bits "0000"
  cost := 8
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent23 : BoundaryEvent where
  i := 17
  j := 18
  q := 2
  z := 4
  a := bits ""
  b := bits "0"
  c := bits ""
  d := bits "1"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent24 : BoundaryEvent where
  i := 18
  j := 18
  q := 4
  z := 2
  a := bits ""
  b := bits "1000"
  c := bits "110"
  d := bits "0"
  cost := 3
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent25 : BoundaryEvent where
  i := 18
  j := 19
  q := 2
  z := 3
  a := bits ""
  b := bits "0"
  c := bits ""
  d := bits "1"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent26 : BoundaryEvent where
  i := 19
  j := 20
  q := 3
  z := 2
  a := bits ""
  b := bits "100"
  c := bits ""
  d := bits "101"
  cost := 5
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent27 : BoundaryEvent where
  i := 20
  j := 21
  q := 2
  z := 2
  a := bits ""
  b := bits "1"
  c := bits ""
  d := bits "0"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent28 : BoundaryEvent where
  i := 21
  j := 22
  q := 2
  z := 3
  a := bits ""
  b := bits "0"
  c := bits ""
  d := bits "1"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent29 : BoundaryEvent where
  i := 22
  j := 22
  q := 3
  z := 2
  a := bits ""
  b := bits "101001"
  c := bits "10"
  d := bits "0000"
  cost := 8
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent30 : BoundaryEvent where
  i := 22
  j := 23
  q := 2
  z := 4
  a := bits ""
  b := bits "0"
  c := bits ""
  d := bits "1"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent31 : BoundaryEvent where
  i := 23
  j := 23
  q := 4
  z := 2
  a := bits ""
  b := bits "1000"
  c := bits "110"
  d := bits "0"
  cost := 3
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent32 : BoundaryEvent where
  i := 23
  j := 24
  q := 2
  z := 3
  a := bits ""
  b := bits "0"
  c := bits ""
  d := bits "1"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent33 : BoundaryEvent where
  i := 24
  j := 25
  q := 3
  z := 2
  a := bits ""
  b := bits "100"
  c := bits ""
  d := bits "101"
  cost := 5
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent34 : BoundaryEvent where
  i := 25
  j := 26
  q := 2
  z := 4
  a := bits ""
  b := bits "1"
  c := bits ""
  d := bits "0"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent35 : BoundaryEvent where
  i := 26
  j := 27
  q := 4
  z := 2
  a := bits ""
  b := bits "0"
  c := bits ""
  d := bits "1"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent36 : BoundaryEvent where
  i := 27
  j := 28
  q := 2
  z := 2
  a := bits ""
  b := bits "1"
  c := bits ""
  d := bits "0"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent37 : BoundaryEvent where
  i := 28
  j := 29
  q := 2
  z := 3
  a := bits ""
  b := bits "0"
  c := bits ""
  d := bits "1"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent38 : BoundaryEvent where
  i := 29
  j := 29
  q := 3
  z := 2
  a := bits ""
  b := bits "1010101"
  c := bits "010"
  d := bits "0000"
  cost := 11
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent39 : BoundaryEvent where
  i := 29
  j := 30
  q := 2
  z := 4
  a := bits ""
  b := bits "0"
  c := bits ""
  d := bits "1"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent40 : BoundaryEvent where
  i := 30
  j := 30
  q := 4
  z := 2
  a := bits ""
  b := bits "1000"
  c := bits "110"
  d := bits "0"
  cost := 3
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent41 : BoundaryEvent where
  i := 30
  j := 31
  q := 2
  z := 3
  a := bits ""
  b := bits "0"
  c := bits ""
  d := bits "1"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent42 : BoundaryEvent where
  i := 31
  j := 32
  q := 3
  z := 2
  a := bits ""
  b := bits "100"
  c := bits ""
  d := bits "101"
  cost := 5
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent43 : BoundaryEvent where
  i := 32
  j := 33
  q := 2
  z := 0
  a := bits ""
  b := bits "1"
  c := bits ""
  d := bits "0"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent44 : BoundaryEvent where
  i := 33
  j := 34
  q := 0
  z := 3
  a := bits ""
  b := bits "001"
  c := bits ""
  d := bits "000"
  cost := 5
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent45 : BoundaryEvent where
  i := 34
  j := 35
  q := 3
  z := 2
  a := bits ""
  b := bits "00"
  c := bits ""
  d := bits "01"
  cost := 3
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent46 : BoundaryEvent where
  i := 35
  j := 36
  q := 2
  z := 3
  a := bits ""
  b := bits "0"
  c := bits ""
  d := bits "1"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent47 : BoundaryEvent where
  i := 36
  j := 37
  q := 3
  z := 3
  a := bits ""
  b := bits "1100"
  c := bits ""
  d := bits "0001"
  cost := 9
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent48 : BoundaryEvent where
  i := 37
  j := 38
  q := 3
  z := 1
  a := bits ""
  b := bits "00"
  c := bits ""
  d := bits "01"
  cost := 3
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent49 : BoundaryEvent where
  i := 38
  j := 39
  q := 1
  z := 1
  a := bits ""
  b := bits "01"
  c := bits ""
  d := bits "00"
  cost := 3
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent50 : BoundaryEvent where
  i := 39
  j := 39
  q := 1
  z := 2
  a := bits ""
  b := bits "00"
  c := bits "1"
  d := bits "0"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent51 : BoundaryEvent where
  i := 39
  j := 40
  q := 2
  z := 4
  a := bits "1"
  b := bits "000"
  c := bits ""
  d := bits "0001"
  cost := 10
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent52 : BoundaryEvent where
  i := 40
  j := 41
  q := 4
  z := 4
  a := bits ""
  b := bits "0"
  c := bits ""
  d := bits "1"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent53 : BoundaryEvent where
  i := 41
  j := 41
  q := 4
  z := 2
  a := bits ""
  b := bits "1001"
  c := bits ""
  d := bits "0000"
  cost := 6
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent54 : BoundaryEvent where
  i := 41
  j := 42
  q := 2
  z := 3
  a := bits ""
  b := bits "0"
  c := bits ""
  d := bits "1"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent55 : BoundaryEvent where
  i := 42
  j := 43
  q := 3
  z := 2
  a := bits ""
  b := bits "100"
  c := bits ""
  d := bits "101"
  cost := 5
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent56 : BoundaryEvent where
  i := 43
  j := 44
  q := 2
  z := 1
  a := bits ""
  b := bits "1"
  c := bits ""
  d := bits "0"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent57 : BoundaryEvent where
  i := 44
  j := 44
  q := 1
  z := 2
  a := bits ""
  b := bits "00"
  c := bits "1"
  d := bits "0"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent58 : BoundaryEvent where
  i := 44
  j := 45
  q := 2
  z := 3
  a := bits ""
  b := bits "0"
  c := bits ""
  d := bits "1"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent59 : BoundaryEvent where
  i := 45
  j := 46
  q := 3
  z := 2
  a := bits ""
  b := bits "100"
  c := bits ""
  d := bits "101"
  cost := 5
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent60 : BoundaryEvent where
  i := 46
  j := 47
  q := 2
  z := 4
  a := bits ""
  b := bits "1"
  c := bits ""
  d := bits "0"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent61 : BoundaryEvent where
  i := 47
  j := 48
  q := 4
  z := 4
  a := bits ""
  b := bits "0"
  c := bits ""
  d := bits "1"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent62 : BoundaryEvent where
  i := 48
  j := 48
  q := 4
  z := 2
  a := bits ""
  b := bits "10101"
  c := bits "0"
  d := bits "0000"
  cost := 9
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent63 : BoundaryEvent where
  i := 48
  j := 49
  q := 2
  z := 1
  a := bits "1"
  b := bits "000"
  c := bits ""
  d := bits "0001"
  cost := 10
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent64 : BoundaryEvent where
  i := 49
  j := 49
  q := 1
  z := 2
  a := bits ""
  b := bits "00"
  c := bits "1"
  d := bits "0"
  cost := 1
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent65 : BoundaryEvent where
  i := 49
  j := 50
  q := 2
  z := 4
  a := bits "1"
  b := bits "000"
  c := bits ""
  d := bits "0001"
  cost := 10
  positive := by decide
  sound := by intro R; rfl

def boundaryEvent66 : BoundaryEvent where
  i := 50
  j := 0
  q := 4
  z := 2
  a := bits ""
  b := bits "0"
  c := bits ""
  d := bits "1"
  cost := 1
  positive := by decide
  sound := by
    intro R
    have hp : pairAt (50 : Phase) = (1,2) := by decide +kernel
    have hn : nextPhase (50 : Phase) = 0 := by decide +kernel
    change (if (1 : Q) = (pairAt (50 : Phase)).1 then
      some (⟨nextPhase (50 : Phase),(pairAt (50 : Phase)).2,[],true::R⟩ : RightState)
      else none) = some ⟨0,2,[],true::R⟩
    rw [hp,hn]
    rfl

def interiorEvent20 : InteriorEvent where
  a := bits "1"
  b := bits "01101001"
  c := bits "10000"
  d := bits "0000"
  cost := 12
  positive := by decide
  sound := by intro i L R; rfl

def interiorEvents : List InteriorEvent := [interiorEvent0, interiorEvent1, interiorEvent2, interiorEvent3, interiorEvent4, interiorEvent5, interiorEvent6, interiorEvent7, interiorEvent8, interiorEvent9, interiorEvent10, interiorEvent11, interiorEvent12, interiorEvent13, interiorEvent14, interiorEvent15, interiorEvent16, interiorEvent17, interiorEvent18, interiorEvent19, interiorEvent20]

def boundaryEvents : List BoundaryEvent := [boundaryEvent0, boundaryEvent1, boundaryEvent2, boundaryEvent3, boundaryEvent4, boundaryEvent5, boundaryEvent6, boundaryEvent7, boundaryEvent8, boundaryEvent9, boundaryEvent10, boundaryEvent11, boundaryEvent12, boundaryEvent13, boundaryEvent14, boundaryEvent15, boundaryEvent16, boundaryEvent17, boundaryEvent18, boundaryEvent19, boundaryEvent20, boundaryEvent21, boundaryEvent22, boundaryEvent23, boundaryEvent24, boundaryEvent25, boundaryEvent26, boundaryEvent27, boundaryEvent28, boundaryEvent29, boundaryEvent30, boundaryEvent31, boundaryEvent32, boundaryEvent33, boundaryEvent34, boundaryEvent35, boundaryEvent36, boundaryEvent37, boundaryEvent38, boundaryEvent39, boundaryEvent40, boundaryEvent41, boundaryEvent42, boundaryEvent43, boundaryEvent44, boundaryEvent45, boundaryEvent46, boundaryEvent47, boundaryEvent48, boundaryEvent49, boundaryEvent50, boundaryEvent51, boundaryEvent52, boundaryEvent53, boundaryEvent54, boundaryEvent55, boundaryEvent56, boundaryEvent57, boundaryEvent58, boundaryEvent59, boundaryEvent60, boundaryEvent61, boundaryEvent62, boundaryEvent63, boundaryEvent64, boundaryEvent65, boundaryEvent66]

theorem eventCounts : interiorEvents.length = 21 ∧ boundaryEvents.length = 67 := by decide

/-- A relation generated by checked local rewrites. Boundary events require
    an exact left stack, never a prefix match with a hidden left tail. -/
inductive EventStep : RightState → RightState → Prop where
  | interior (e : InteriorEvent) (he : e ∈ interiorEvents) (i : Phase) (L R : List Bool) :
      EventStep ⟨i,2,e.a ++ L,e.b ++ R⟩ ⟨i,2,e.c ++ L,e.d ++ R⟩
  | boundary (e : BoundaryEvent) (he : e ∈ boundaryEvents) (R : List Bool) :
      EventStep ⟨e.i,e.q,e.a,e.b ++ R⟩ ⟨e.j,e.z,e.c,e.d ++ R⟩

theorem eventStep_sound {s t : RightState} (h : EventStep s t) :
    ∃ k, 0 < k ∧ rightRun k s = some t := by
  cases h with
  | interior e _ i L R => exact ⟨e.cost,e.positive,e.sound i L R⟩
  | boundary e _ R => exact ⟨e.cost,e.positive,e.sound R⟩

/-- An invariant closed under positive checked event steps implies survival
    of every finite primitive-driver prefix, including partial macro steps. -/
theorem survival_of_event_closed (I : RightState → Prop)
    (closed : ∀ s, I s → ∃ t, EventStep s t ∧ I t)
    (n : Nat) (s : RightState) (hs : I s) :
    (rightRun n s).isSome = true := by
  obtain ⟨t,h,ht⟩ := closed s hs
  obtain ⟨k,hk,hrun⟩ := eventStep_sound h
  by_cases hle : n ≤ k
  · rw [show k = n+(k-n) by omega,rightRun_add] at hrun
    cases hn : rightRun n s <;> simp [hn] at hrun ⊢
  · have ih := survival_of_event_closed I closed (n-k) t ht
    rw [show n = k+(n-k) by omega,rightRun_add,hrun]
    exact ih
termination_by n
decreasing_by omega

#print axioms eventCounts
#print axioms eventStep_sound
#print axioms survival_of_event_closed
end BB6.Agent6H1142.Interaction
