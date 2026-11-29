import F126RightPass

namespace BB6.Agent26F126LeftPass
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent26F126GapDrain BB6.Agent26F126SweepTransducer BB6.Agent26F126RightPass

def frame (mode : Bool) (L R : List Bool) : Z0 := if mode then frameF L R else frameA L R
def leftConf (mode : Bool) (L : List Bool) (ns : List Nat) : Z0 := frame mode L (buffer ns)

private theorem ones_add (a b : Nat) : ones (a+b) = ones a++ones b := by
  induction a with
  | zero => simp [ones,rep]
  | succ a ih => rw [Nat.succ_add]; simp only [ones,rep,List.append_assoc] at ih ⊢; rw [ih]
private theorem pair_ones (k : Nat) : rep pair k = ones (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep,ih,show 2*(k+1)=2*k+2 by omega]; rfl

inductive Gap where | a1 | a2 | a3 | f2 | f3

def Gap.mode : Gap → Bool
  | .a1 | .a2 | .a3 => false
  | .f2 | .f3 => true

def Gap.prefix : Gap → List Bool
  | .a1 => [false,true,true,true]
  | .a2 | .f2 => [false,false,true,true,true,true]
  | .a3 | .f3 => [false,false,false,true,true]

def Gap.base : Gap → Nat
  | .a1 | .f3 => 4
  | .a2 => 3
  | .a3 => 2
  | .f2 => 5

def Gap.extra : Gap → List Nat
  | .a2 | .a3 => [2]
  | _ => []

def Gap.cost : Gap → Nat
  | .a1 | .f2 => 8
  | .a2 => 10
  | .a3 => 7
  | .f3 => 5

def Gap.suffix (g : Gap) (R : List Bool) : List Bool :=
  match g with
  | .a2 | .a3 => false::true::true::false::R
  | _ => false::R

private theorem atom (g : Gap) (L R : List Bool) :
    run0 p g.cost (frame g.mode (g.prefix++L) R) =
      some (frameF L (ones g.base++g.suffix R)) := by
  cases g with
  | a1 => exact A1 L R
  | a2 => exact A2 L R
  | a3 => exact A3 L R
  | f2 => exact F2 L R
  | f3 => exact F3 L R

private theorem buffer_shift (g : Gap) (k n : Nat) (ns : List Nat) :
    buffer ((2*k+g.base)::(g.extra++n::ns)) = ones (2*k+g.base)++g.suffix (buffer (n::ns)) := by
  cases g <;> rfl

private theorem bump_buffer (n : Nat) (ns : List Nat) :
    buffer ((n+1)::ns) = true::buffer (n::ns) := by
  cases ns <;> rfl

/-- Exact crossing of a short gap followed by an arbitrary unary run, with a
    separate bit for the residual odd cell. -/
theorem cross (g : Gap) (k : Nat) (odd : Bool) (L : List Bool) (n : Nat) (ns : List Nat) :
    ∃ t, run0 p t (leftConf g.mode (g.prefix++rep pair k++(if odd then [true] else [])++L) (n::ns)) =
      some (leftConf (!odd) L ((2*k+g.base)::(g.extra++n::ns))) := by
  have hb := buffer_shift g k n ns
  cases odd with
  | false =>
    have h0 := atom g (rep pair k++L) (buffer (n::ns))
    have h1 := sweepF k L (ones g.base++g.suffix (buffer (n::ns)))
    rw [pair_ones,← List.append_assoc,← ones_add,← hb] at h1
    rw [pair_ones] at h0
    refine ⟨g.cost+8*k,?_⟩
    simpa [leftConf,frame,List.append_assoc,pair_ones] using join0 h0 h1
  | true =>
    have h0 := atom g (rep pair k++true::L) (buffer (n::ns))
    have h1 := sweepF k (true::L) (ones g.base++g.suffix (buffer (n::ns)))
    rw [pair_ones,← List.append_assoc,← ones_add,← hb] at h1
    rw [pair_ones] at h0
    have h2 := singleF L (buffer ((2*k+g.base)::(g.extra++n::ns)))
    refine ⟨g.cost+8*k+1,?_⟩
    simpa [leftConf,frame,List.append_assoc,pair_ones] using join0 (join0 h0 h1) h2

/-- The left pass crosses any finite sequence of short gaps, until the four-zero
    or one-zero turning rule applies. Buffers and untouched tails are exact. -/
inductive Pass : Bool → List Bool → List Nat → Bool → List Bool → List Nat → Prop where
  | aTurn (L : List Bool) (n : Nat) (ns : List Nat) : Pass false (zero4++L) (n::ns) false (one6++L) ((n+1)::ns)
  | fTurn (L : List Bool) (ns : List Nat) : Pass true (zero4++L) ns true (one5++L) ns
  | aBlank (n : Nat) (ns : List Nat) : Pass false [] (n::ns) false one6 ((n+1)::ns)
  | fBlank (ns : List Nat) : Pass true [] ns true one5 ns
  | fOne (L : List Bool) (ns : List Nat) : Pass true ([false,true]++L) ns false ([true,true,true,false]++L) ns
  | step (g : Gap) (k : Nat) (odd : Bool) (L : List Bool) (n : Nat) (ns : List Nat)
      (phase : Bool) (out : List Bool) (buf : List Nat)
      (h : Pass (!odd) L ((2*k+g.base)::(g.extra++n::ns)) phase out buf) :
      Pass g.mode (g.prefix++rep pair k++(if odd then [true] else [])++L) (n::ns) phase out buf

theorem sound {mode : Bool} {L : List Bool} {ns : List Nat} {phase : Bool} {out : List Bool} {buf : List Nat}
    (h : Pass mode L ns phase out buf) : ∃ t, run0 p t (leftConf mode L ns) = some (conf phase buf out) := by
  induction h with
  | aTurn L n ns => exact ⟨14,by simpa [leftConf,frame,conf,bump_buffer] using A4_turn L (buffer (n::ns))⟩
  | fTurn L ns => exact ⟨8,F4_turn L (buffer ns)⟩
  | aBlank n ns => exact ⟨14,by simpa [leftConf,frame,conf,bump_buffer] using Ablank_turn (buffer (n::ns))⟩
  | fBlank ns => exact ⟨8,Fblank_turn (buffer ns)⟩
  | fOne L ns => exact ⟨8,F1_turn L (buffer ns)⟩
  | step g k odd L n ns phase out buf h ih =>
    obtain ⟨t,ht⟩ := cross g k odd L n ns
    obtain ⟨u,hu⟩ := ih
    exact ⟨t+u,join0 ht hu⟩

#print axioms cross
#print axioms sound
end BB6.Agent26F126LeftPass
