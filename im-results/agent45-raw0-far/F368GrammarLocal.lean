import F368ValuationHazard
namespace F368
namespace Grammar
open NestedFatal (U V B C A X Y Z word)
open ValuationHazard (AA)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def bBits : List Bool := [false,false,false,true]
def oddCarry : List Bool := [true,false,true,false,true,false,true,false,true]
def rawU : List Bool := [false,true,false,true,false,true]
def rawUV : List Bool := Y ++ rawU
def rawUB : List Bool := Y ++ [false,true,false,true,false,true,false,true]
def rawUb : List Bool := Y ++ [false,true,false,true]
def rawA4 : List Bool := [false,true,false,true,false,true,false,true]

-- Literal finite local transitions. All unread tails are quantified.
theorem dU (l r : Tape) : run 8 (d (pre U l) r) = some (d l (pre Y r)) := rfl
theorem dB (l r : Tape) : run 10 (d (pre B l) r) = some (d (pre A l) (pre Y r)) := rfl
theorem dC (l r : Tape) : run 19 (d (pre C l) r) = some (a (pre U l) r) := rfl
theorem db (l r : Tape) : run 7 (d (pre bBits l) r) = some (a (pre C l) r) := rfl
theorem eU (l r : Tape) : run 8 (d (pre A (pre U l)) r) = some (d (pre A l) (pre Y r)) := rfl
theorem eV (l r : Tape) : run 10 (d (pre A (pre V l)) r) = some (d (pre A l) (pre Y r)) := rfl
theorem eB (l r : Tape) : run 21 (d (pre A (pre B l)) r) = some (a (pre V (pre C l)) r) := rfl
theorem eC (l r : Tape) : run 8 (d (pre A (pre C l)) r) = some (d (cons true l) (pre Y r)) := rfl
theorem pU (l r : Tape) : run 36 (d (pre V (pre U l)) r) = some (d (pre V l) (pre rawU r)) := rfl
theorem pV (l r : Tape) : run 44 (d (pre V (pre V l)) r) = some (d l (pre rawUV r)) := rfl
theorem pB (l r : Tape) : run 56 (d (pre V (pre B l)) r) = some (d l (pre rawUB r)) := rfl
theorem pb (l r : Tape) : run 32 (d (pre V (pre bBits l)) r) = some (d l (pre rawUb r)) := rfl
theorem pC (l r : Tape) : run 39 (d (pre V (pre C l)) r) = some (d (pre A l) (pre oddCarry r)) := rfl
theorem mB (l r : Tape) : run 5 (d (cons true (pre B l)) r) = some (d (pre V l) (pre [false,true,true] r)) := rfl
theorem mb (l r : Tape) : run 7 (d (cons true (pre bBits l)) r) = some (d (pre A l) (pre [false,true,true] r)) := rfl

theorem restoreV (l r : Tape) : run 6 (a l (pre Y r)) = some (a (pre V l) r) := rfl
theorem restoreU (l r : Tape) : run 6 (a l (pre rawU r)) = some (a (pre U l) r) := rfl
theorem restoreUV (l r : Tape) : run 12 (a l (pre rawUV r)) = some (a (pre U (pre V l)) r) := rfl
theorem restoreUB (l r : Tape) : run 14 (a l (pre rawUB r)) = some (a (pre U (pre B l)) r) := rfl
theorem restoreUb (l r : Tape) : run 10 (a l (pre rawUb r)) = some (a (pre U (pre bBits l)) r) := rfl
theorem restoreA4 (l r : Tape) : run 8 (a l (pre rawA4 r)) = some (a (pre rawA4 l) r) := rfl
theorem restoreVs (n : Nat) (l r : Tape) :
    run (6*n) (a l (pre (repeats Y n) r)) = some (a (pre (repeats V n) l) r) :=
  Ablocks n l r

theorem carryOddExit (l r : Tape) :
    run 2 (a l (pre oddCarry r)) = some (d l (pre rawA4 r)) := rfl

/-- The complete odd continuation, for arbitrary marked U-run length. -/
theorem markedOddExit (k : Nat) (l r : Tape) :
    run (4+16*k) (a l (pre [false,true,true] (pre (repeats X k) (pre Y r)))) =
      some (d (pre A l) (pre (repeats Y (k+1)) r)) := by
  have h1 : run 2 (a l (pre [false,true,true] (pre (repeats X k) (pre Y r)))) =
      some (a (pre A l) (cons true (pre (repeats X k) (pre Y r)))) := rfl
  have h2 := NestedFatal.AX_scan k (pre A l) (pre Y r)
  have h3 := NestedFatal.AY (pre (repeats Z k) (pre A l)) r
  have h4 := NestedFatal.DZ_scan k (pre A l) (pre Y r)
  have h := run_comp (run_comp (run_comp h1 h2) h3) h4
  rw [NestedFatal.pre_repeat_succ_right] at h
  rw [show 4+16*k = 2+6*k+2+10*k by omega]
  exact h

theorem dZ (r : Tape) : run 23 (d AA r) = some (a (pre V AA) r) := rfl
theorem eZ (r : Tape) : run 21 (d (pre A AA) r) = some (a (pre V AA) r) := rfl
theorem pZ (r : Tape) : run 79 (d (pre V AA) r) = some (a (pre U (pre B AA)) r) :=
  ValuationHazard.pendingAA r
theorem dAblank (r : Tape) : run 37 (d (pre A blank) r) = some (a (pre B AA) r) := rfl

theorem mZ (k : Nat) (r : Tape) :
    run (73+22*k) (d (cons true AA) (pre (repeats X k) (pre Y r))) =
      some (a (pre (repeats V (k+2)) (pre C AA)) r) := by
  let R := pre (repeats X k) (pre Y r)
  have h1 : run 5 (d (cons true AA) R) =
      some (d (pre A blank) (pre [false,true,true] R)) := rfl
  have h2 := dAblank (pre [false,true,true] R)
  have h3 := markedOddExit k (pre B AA) r
  have h4 := eB AA (pre (repeats Y (k+1)) r)
  have h5 := restoreVs (k+1) (pre V (pre C AA)) r
  have h := run_comp (run_comp (run_comp (run_comp h1 h2) h3) h4) h5
  rw [NestedFatal.pre_repeat_succ_right] at h
  rw [show 73+22*k = 5+37+(4+16*k)+21+6*(k+1) by omega]
  exact h

/-- A marked scan cannot pass a second C delimiter, regardless of the
    regular words between the two delimiters. -/
theorem extraCC_fatal (w v : List Bool) (l r : Tape) :
    ∃ n, run n (d (pre A (word w (pre C (word v (pre C l))))) r) = none := by
  obtain ⟨t,ht⟩ := NestedFatal.extraScan w (pre C (word v (pre C l))) r
  have h := run_comp ht (NestedFatal.extraC (word v (pre C l)) (pre (repeats Y w.length) r))
  obtain ⟨n,j,r',hn⟩ := NestedFatal.markedScan v 0 (pre C l) (pre (repeats Y w.length) r)
  have h' := run_comp h hn
  refine ⟨t+8+n+9,?_⟩
  rw [run_add,h']
  exact NestedFatal.markedC_fatal l (pre (repeats X j) (pre Y r'))

/-- Pending triple-C hazard, with arbitrary intervening regular words
    and arbitrary unread tails. This is complementary to clean BCC. -/
theorem pendingCCC_fatal (w v : List Bool) (l r : Tape) :
    ∃ n, run n (d (pre V (pre C (word w (pre C (word v (pre C l)))))) r) = none := by
  have h := pC (word w (pre C (word v (pre C l)))) r
  obtain ⟨n,hn⟩ := extraCC_fatal w v l (pre oddCarry r)
  exact ⟨39+n,by rw [run_add,h]; exact hn⟩

#print axioms markedOddExit
#print axioms mZ
#print axioms pendingCCC_fatal
end Grammar
end F368
