import F368PairSweep
namespace F368

/-- A run a^n b, where a=01 and b=0001.  A sequence of runs has
    arbitrary unread left and right tapes; no blank-padding assumption. -/
def runData (n : Nat) : List Bool := List.replicate n true ++ [false,true]
def runWords (ns : List Nat) : List Bool := ns.flatMap runData

theorem runWords_append (xs ys : List Nat) : runWords (xs++ys) = runWords xs ++ runWords ys := by
  simp [runWords]

theorem runWords_ones (k : Nat) : runWords (List.replicate k 1) = tripleOut k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [runWords, List.replicate_succ, List.flatMap_cons, tripleOut, repeats] at *
    simp [runData,ih]

-- Three local branches of the run scanner. Output is buffered on the right.
-- residue 0 creates a marker; residue 1 keeps the final ab as a pending
-- carry; residue 2 consumes b's zero bit and leaves its final a.
theorem DRunZero (k : Nat) (l r : Tape) :
    run (8*k+7) (d (pairs (runData (3*k)) l) r) =
      some (a (pairs [true,true] (cons true l)) (emit (tripleOut k) r)) := by
  unfold runData
  rw [replicate_three,pairs_append]
  exact run_comp (Dtriples k (pairs [false,true] l) r)
    (Dpair0 l (emit (tripleOut k) r) true)

theorem DRunOne (k : Nat) (l r : Tape) :
    run (8*k) (d (pairs (runData (3*k+1)) l) r) =
      some (d (pairs [true,false,true] l) (emit (tripleOut k) r)) := by
  unfold runData
  rw [replicate_append true (3*k) 1,replicate_three,List.append_assoc,pairs_append]
  exact Dtriples k (pairs [true,false,true] l) r

theorem DRunTwo (k : Nat) (l r : Tape) :
    run (8*k+10) (d (pairs (runData (3*k+2)) l) r) =
      some (d (pairs [true] l) (emit (tripleOut (k+1)) r)) := by
  unfold runData
  rw [replicate_append true (3*k) 2,replicate_three,List.append_assoc,pairs_append]
  have h := run_comp (Dtriples k (pairs [true,true,false,true] l) r)
    (Dpair11 (pairs [true] l) (emit (tripleOut k) r) false)
  rw [← emit_append] at h
  rw [show tripleOut (k+1) = tripleOut k ++ [true,false,true] by
    unfold tripleOut
    rw [repeats_comm]
    simp [repeats,List.replicate_succ]]
  exact h

theorem DRunCarry (n : Nat) (l r : Tape) :
    run (12*(n+1)+20) (d (pairs [true,false,true] (pairs (runData n) l)) r) =
      some (d l (emit (runData (n+3)) r)) := by
  have h := Dcarry (n+1) l r
  unfold runData
  rw [List.replicate_succ] at h
  rw [show List.replicate (n+3) true = List.replicate (n+1) true ++ [true,true] by
    exact replicate_append true (n+1) 2]
  rw [List.append_assoc]
  simp only [List.cons_append] at h
  exact h

inductive RunPhase where
  | clean | extra | carry
  deriving DecidableEq, Repr

def RunPhase.left : RunPhase → Tape → Tape
  | .clean,l => l
  | .extra,l => pairs [true] l
  | .carry,l => pairs [true,false,true] l

/-- Marker ends a scan, ready carries one of three exact D boundary phases. -/
inductive RunEnd where
  | ready (phase : RunPhase)
  | marker (rest : List Nat)
  deriving Repr

def RunEnd.config : RunEnd → Tape → Tape → Config
  | .ready p,l,r => d (p.left l) r
  | .marker rest,l,r => a (pairs [true,true] (cons true (pairs (runWords rest) l))) r

structure RunScanResult where
  out : List Nat
  ticks : Nat
  ending : RunEnd
  deriving Repr

/-- One normal run, after applying the pending extra-a phase if present. -/
def scanRegular (n : Nat) : RunScanResult :=
  let k := n/3
  match n%3 with
  | 0 => ⟨List.replicate k 1,8*k+7,.marker []⟩
  | 1 => ⟨List.replicate k 1,8*k,.ready .carry⟩
  | _ => ⟨List.replicate (k+1) 1,8*k+10,.ready .extra⟩

def scanOne (p : RunPhase) (n : Nat) : RunScanResult :=
  match p with
  | .clean => scanRegular n
  | .extra => scanRegular (n+1)
  | .carry => ⟨[n+3],12*(n+1)+20,.ready .clean⟩

def RunScanResult.config (s : RunScanResult) (l r : Tape) : Config :=
  s.ending.config l (emit (runWords s.out) r)

theorem scanRegular_sound (n : Nat) (l r : Tape) :
    run (scanRegular n).ticks (d (pairs (runData n) l) r) =
      some ((scanRegular n).config l r) := by
  have h : n%3<3 := Nat.mod_lt n (by decide)
  have hm : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases hm with hm | hm | hm
  · have hn : n = 3*(n/3) := by omega
    have hz := DRunZero (n/3) l r
    rw [← hn] at hz
    have hz0 : pairs (runWords []) l = l := rfl
    simpa only [scanRegular,hm,RunScanResult.config,RunEnd.config,runWords_ones,hz0] using hz
  · have hn : n = 3*(n/3)+1 := by omega
    have hz := DRunOne (n/3) l r
    rw [← hn] at hz
    simpa only [scanRegular,hm,RunScanResult.config,RunEnd.config,runWords_ones,RunPhase.left] using hz
  · have hn : n = 3*(n/3)+2 := by omega
    have hz := DRunTwo (n/3) l r
    rw [← hn] at hz
    simpa only [scanRegular,hm,RunScanResult.config,RunEnd.config,runWords_ones,RunPhase.left] using hz

theorem scanOne_sound (p : RunPhase) (n : Nat) (l r : Tape) :
    run (scanOne p n).ticks (d (p.left (pairs (runData n) l)) r) =
      some ((scanOne p n).config l r) := by
  cases p with
  | clean => exact scanRegular_sound n l r
  | extra =>
    have h := scanRegular_sound (n+1) l r
    rw [show pairs (runData (n+1)) l = pairs [true] (pairs (runData n) l) by
      simp [runData,List.replicate_succ,pairs]] at h
    exact h
  | carry => simpa [scanOne,RunScanResult.config,RunEnd.config,RunPhase.left,runWords] using DRunCarry n l r

/-- The entire prefix scanner terminates structurally on the list of runs.
    It either reaches the unread tail in a known phase or turns at the
    first effective residue-zero run, retaining every unread run exactly. -/
def scanRuns (p : RunPhase) : List Nat → RunScanResult
  | [] => ⟨[],0,.ready p⟩
  | n::ns =>
    let s := scanOne p n
    match s.ending with
    | .marker _ => ⟨s.out,s.ticks,.marker ns⟩
    | .ready q =>
      let t := scanRuns q ns
      ⟨s.out++t.out,s.ticks+t.ticks,t.ending⟩

theorem scanRuns_sound (p : RunPhase) (ns : List Nat) (l r : Tape) :
    run (scanRuns p ns).ticks (d (p.left (pairs (runWords ns) l)) r) =
      some ((scanRuns p ns).config l r) := by
  induction ns generalizing p l r with
  | nil => rfl
  | cons n ns ih =>
    have h := scanOne_sound p n (pairs (runWords ns) l) r
    change run (scanOne p n).ticks (d (p.left (pairs (runData n) (pairs (runWords ns) l))) r) = _ at h
    rw [← pairs_append] at h
    change run (scanOne p n).ticks (d (p.left (pairs (runWords (n::ns)) l)) r) = _ at h
    rcases hs : scanOne p n with ⟨out,ticks,ending⟩
    rw [hs] at h
    cases ending with
    | ready q =>
      have h' := ih q l (emit (runWords out) r)
      simp only [scanRuns,hs,RunScanResult.config,RunEnd.config] at h ⊢
      rw [run_add,h,Option.bind_some,runWords_append,emit_append]
      exact h'
    | marker rest =>
      have hrest : rest=[] := by
        cases p <;> simp [scanOne,scanRegular] at hs
        all_goals split at hs <;> simp_all
      subst rest
      simpa [scanRuns,hs,RunScanResult.config,RunEnd.config,runWords,pairs] using h

#print axioms scanRuns_sound
end F368
