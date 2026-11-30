import ScanInvariant
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace BB6Coverage.Agent16.Raw44Carry500
open BB6Coverage Agent31Pump BB6Coverage.Agent35.ScanInvariant

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨false,true,0⟩)
  | 5,false => some (some ⟨false,false,3⟩)
  | _,_ => none

abbrev B (l r : List Bool) : Z0 := ⟨1,l,r⟩
def triple : List Bool := [true,true,true]
def frame : List Bool := [true,true,false]

/-- The carry operates on an arbitrary finite list, not a bounded orbit. -/
inductive Token where
  | p (n : Nat)
  | q (n : Nat)
  | long (n : Nat)
  | split (n : Nat)
  deriving DecidableEq

def tape : List Token → List Bool
  | [] => []
  | .p n :: ts => [false,false,false,false,false,true] ++ rep triple n ++ tape ts
  | .q n :: ts => [false,false,false,false,false,false] ++ rep triple n ++ tape ts
  | .long n :: ts => [false,false,false,true,true,true,true] ++ rep triple n ++ tape ts
  | .split n :: ts => [false,false,false,true,true,true,false] ++ rep triple n ++ tape ts

def carry : List Token → List Token
  | [] => [.p 1]
  | .p n :: ts => .q n :: carry ts
  | .q n :: ts => .p (n+1) :: ts
  | .long n :: ts => .split n :: carry ts
  | .split n :: ts => .long (n+1) :: ts

-- Every local lemma holds for arbitrary untouched left and right tails.
theorem pushOne (L R : List Bool) :
    run0 table 5 (B ([false,false]++L) ([true]++triple++R)) =
      some (B ([false,false]++frame++L) ([true]++R)) := rfl

theorem popOne (L R : List Bool) :
    run0 table 7 (B (frame++L) R) = some (B L (triple++R)) := rfl

theorem stopBlank (L : List Bool) :
    run0 table 36 (B ([false,false]++L) [true]) =
      some (B L [false,false,false,false,false,true,true,true,true]) := rfl

theorem stopQ (L R : List Bool) :
    run0 table 36 (B ([false,false]++L) ([true,false,false,false,false,false,false]++R)) =
      some (B L ([false,false,false,false,false,true,true,true,true]++R)) := rfl

theorem pushP (L R : List Bool) :
    run0 table 28 (B ([false,false]++L) ([true,false,false,false,false,false,true]++R)) =
      some (B ([false,false,true,true,true,true,true,true]++L) ([true]++R)) := rfl

theorem popP (L R : List Bool) :
    run0 table 6 (B ([true,true,true,true,true,true]++L) R) =
      some (B L ([false,false,false,false,false,false]++R)) := rfl

theorem pushLong (L R : List Bool) :
    run0 table 19 (B ([false,false]++L) ([true,false,false,false,true,true,true,true]++R)) =
      some (B ([false,false,true,true,true,false,true,true,true]++L) ([true]++R)) := rfl

theorem popLong (L R : List Bool) :
    run0 table 11 (B ([true,true,true,false,true,true,true]++L) R) =
      some (B L ([false,false,false,true,true,true,false]++R)) := rfl

theorem stopSplit (L R : List Bool) :
    run0 table 32 (B ([false,false]++L) ([true,false,false,false,true,true,true,false]++R)) =
      some (B L ([false,false,false,true,true,true,true,true,true,true]++R)) := rfl

theorem forward (n : Nat) (L R : List Bool) :
    run0 table (5*n) (B ([false,false]++L) (true :: (rep triple n++R))) =
      some (B ([false,false]++rep frame n++L) (true::R)) := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    sweepR table 1 [false,false] [true] triple frame 5 pushOne n L R

theorem backward (n : Nat) (L R : List Bool) :
    run0 table (7*n) (B (rep frame n++L) R) =
      some (B L (rep triple n++R)) := by
  simpa only [List.nil_append,List.append_assoc,List.cons_append] using
    sweepL table 1 [] [] frame triple 7 popOne n L R

theorem scanFinish (n : Nat) (L w v : List Bool)
    (h : ∃ k, run0 table k (B ([false,false]++rep frame n++L) (true::w)) =
      some (B (rep frame n++L) v)) :
    ∃ k, run0 table k (B ([false,false]++L) (true::(rep triple n++w))) =
      some (B L (rep triple n++v)) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨5*n+k+7*n,join0 (join0 (forward n L w) hk) (backward n L v)⟩

/-- Consume a carry down an arbitrary token list, including the two
    genuinely different marker states and the blank extension. -/
theorem scan (ts : List Token) (n : Nat) (L : List Bool) :
    ∃ k, run0 table k (B ([false,false]++L) (true::(rep triple n++tape ts))) =
      some (B L (rep triple n++tape (carry ts))) := by
  induction ts generalizing n L with
  | nil =>
    apply scanFinish
    exact ⟨36,stopBlank (rep frame n++L)⟩
  | cons t ts ih =>
    apply scanFinish
    let X := rep frame n++L
    cases t with
    | p m =>
      have hp := pushP X (rep triple m++tape ts)
      obtain ⟨k,hk⟩ := ih m ([true,true,true,true,true,true]++X)
      have hu := popP X (rep triple m++tape (carry ts))
      refine ⟨28+k+6,?_⟩
      simpa only [tape,carry,List.append_assoc,List.cons_append,List.nil_append] using join0 (join0 hp hk) hu
    | q m =>
      refine ⟨36,?_⟩
      simpa only [tape,carry,rep,triple,List.append_assoc,List.cons_append,List.nil_append] using
        stopQ X (rep triple m++tape ts)
    | long m =>
      have hp := pushLong X (rep triple m++tape ts)
      obtain ⟨k,hk⟩ := ih m ([true,true,true,false,true,true,true]++X)
      have hu := popLong X (rep triple m++tape (carry ts))
      refine ⟨19+k+11,?_⟩
      simpa only [tape,carry,List.append_assoc,List.cons_append,List.nil_append] using join0 (join0 hp hk) hu
    | split m =>
      refine ⟨32,?_⟩
      simpa only [tape,carry,rep,triple,List.append_assoc,List.cons_append,List.nil_append] using
        stopSplit X (rep triple m++tape ts)

def phase (n : Nat) (ts : List Token) : Z0 :=
  B [] ([false,false,false,false,false,false,false,false,true]++rep triple n++tape ts)

theorem enterScan (R : List Bool) :
    run0 table 50 (B [] ([false,false,false,false,false,false,false,false,true]++R)) =
      some (B [false,false,true,true,true,true,true,true,true,true,true] (true::R)) := rfl

theorem exitScan (R : List Bool) :
    run0 table 9 (B [true,true,true,true,true,true,true,true,true] R) = some (B [] ([false,false,false,false,false,false,false,false,false]++R)) := rfl

theorem nextPhase (R : List Bool) :
    run0 table 61 (B [] ([false,false,false,false,false,false,false,false,false]++R)) =
      some (B [] ([false,false,false,false,false,false,false,false,true,true,true,true]++R)) := rfl

theorem growth (n : Nat) (ts : List Token) :
    ∃ k, 0 < k ∧ run0 table k (phase n ts) = some (phase (n+1) (carry ts)) := by
  have h1 := enterScan (rep triple n++tape ts)
  obtain ⟨k,hk⟩ := scan ts n [true,true,true,true,true,true,true,true,true]
  have h2 := exitScan (rep triple n++tape (carry ts))
  have h3 := nextPhase (rep triple n++tape (carry ts))
  refine ⟨50+k+9+61,by omega,?_⟩
  simpa only [phase,rep,triple,List.append_assoc,List.cons_append,List.nil_append] using join0 (join0 (join0 h1 hk) h2) h3

theorem entry : run0 table 740 ⟨0,[],[]⟩ = some (phase 3 [.q 1,.long 2]) := by decide +kernel

def good (c : Z0) : Prop := ∃ n ts, c = phase n ts

theorem closed (c : Z0) (hc : good c) :
    ∃ k t, 0 < k ∧ good t ∧ run0 table k c = some t := by
  obtain ⟨n,ts,rfl⟩ := hc
  obtain ⟨k,hpos,h⟩ := growth n ts
  exact ⟨k,_,hpos,⟨_,_,rfl⟩,h⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_invariant table good 740 (phase 3 [.q 1,.long 2]) entry
    ⟨3,[.q 1,.long 2],rfl⟩ closed m hm

#print axioms never
end BB6Coverage.Agent16.Raw44Carry500
