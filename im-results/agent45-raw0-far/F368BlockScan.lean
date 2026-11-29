import F368RunScan
namespace F368

/-- Six-cell binary blocks U = 010101 (false), V = 010001 (true).
    A regular run G(k) is U^k V.  The prefix can end in either block. -/
def bitData (b : Bool) : List Bool :=
  if b then [true,false,true] else [true,true,true]
def bitWords (w : List Bool) : List Bool := w.flatMap bitData

theorem bitWords_append (u v : List Bool) : bitWords (u++v) = bitWords u ++ bitWords v := by
  simp [bitWords]

/-- Carry phase stores one pending V. The emitted stream is always aligned. -/
def blockLeft (p : Bool) (l : Tape) : Tape :=
  if p then pairs (bitData true) l else l

structure BlockResult where
  phase : Bool
  out : List Bool
  ticks : Nat
  deriving Repr

def blockOne (p b : Bool) : BlockResult :=
  match p,b with
  | false,false => ⟨false,[true],8⟩
  | false,true => ⟨true,[],0⟩
  | true,false => ⟨true,[false],36⟩
  | true,true => ⟨false,[false,true],44⟩

theorem blockOne_sound (p b : Bool) (l r : Tape) :
    run (blockOne p b).ticks (d (blockLeft p (pairs (bitData b) l)) r) =
      some (d (blockLeft (blockOne p b).phase l) (emit (bitWords (blockOne p b).out) r)) := by
  cases p <;> cases b
  · exact Dpair11 l r true
  · rfl
  · have h := Dcarry_ones 3 (pairs [true] l) r
    exact h
  · exact DRunCarry 1 l r

/-- Exact arbitrary-tail sweep of a finite six-cell block prefix. -/
def blockScan (p : Bool) : List Bool → BlockResult
  | [] => ⟨p,[],0⟩
  | b::bs =>
    let s := blockOne p b
    let t := blockScan s.phase bs
    ⟨t.phase,s.out++t.out,s.ticks+t.ticks⟩

theorem blockScan_sound (p : Bool) (w : List Bool) (l r : Tape) :
    run (blockScan p w).ticks (d (blockLeft p (pairs (bitWords w) l)) r) =
      some (d (blockLeft (blockScan p w).phase l) (emit (bitWords (blockScan p w).out) r)) := by
  induction w generalizing p l r with
  | nil => rfl
  | cons b bs ih =>
    have h := blockOne_sound p b (pairs (bitWords bs) l) r
    rw [← pairs_append] at h
    change run (blockOne p b).ticks (d (blockLeft p (pairs (bitWords (b::bs)) l)) r) = _ at h
    have h' := ih (blockOne p b).phase l (emit (bitWords (blockOne p b).out) r)
    simp only [blockScan,run_add,bitWords_append,emit_append]
    rw [h]
    exact h'

/-- Parity of the input block word, accumulated from an initial phase. -/
def blockParity (p : Bool) (w : List Bool) : Bool := w.foldl Bool.xor p

/-- Ideal affine linear transform: complement each inclusive prefix XOR. -/
def complementXor (p : Bool) : List Bool → List Bool
  | [] => []
  | b::bs => (!(p ^^ b)) :: complementXor (p ^^ b) bs

def pending (p : Bool) : List Bool := if p then [false] else []

theorem blockOne_phase (p b : Bool) : (blockOne p b).phase = (p ^^ b) := by
  cases p <;> cases b <;> rfl

theorem blockOne_linear (p b : Bool) :
    (blockOne p b).out ++ pending (blockOne p b).phase = pending p ++ [!(p ^^ b)] := by
  cases p <;> cases b <;> rfl

theorem blockScan_phase (p : Bool) (w : List Bool) :
    (blockScan p w).phase = blockParity p w := by
  induction w generalizing p with
  | nil => rfl
  | cons b bs ih => simp [blockScan,blockParity,List.foldl_cons,blockOne_phase,ih]

theorem blockScan_linear (p : Bool) (w : List Bool) :
    (blockScan p w).out ++ pending (blockScan p w).phase =
      pending p ++ complementXor p w := by
  induction w generalizing p with
  | nil => simp [blockScan,complementXor]
  | cons b bs ih =>
    simp only [blockScan,complementXor,List.append_assoc]
    rw [ih]
    rw [← List.append_assoc,blockOne_linear,blockOne_phase]
    simp [List.append_assoc]

-- Any exact suffix return can be composed after the binary prefix sweep.
-- This is the direct interface for an invariant on (block word, suffix).
theorem blockSuffixReturn (w : List Bool) (l l' r : Tape) (n : Nat)
    (h : ∀ r' : Tape,
      run n (d (blockLeft (blockScan false w).phase l) r') = some (a l' r')) :
    run ((blockScan false w).ticks+n+2*(bitWords (blockScan false w).out).length)
      (d (pairs (bitWords w) l) r) =
      some (a (pairs (bitWords (blockScan false w).out) l') r) := by
  exact run_comp (run_comp (blockScan_sound false w l r)
    (h (emit (bitWords (blockScan false w).out) r)))
    (Aemit (bitWords (blockScan false w).out) l' r)

#print axioms blockScan_sound
#print axioms blockScan_linear
#print axioms blockSuffixReturn
end F368
