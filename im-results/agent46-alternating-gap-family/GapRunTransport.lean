import GapRegular

namespace BB6Coverage.Agent46Gap

/-- After any successful gap-3 edge, the next gap-3 edge is a self-loop
    emitting exactly one gap-3 symbol. This includes both decoder guesses. -/
theorem trStep_three_stable (v : Variant) (q : TrPhase) (p : Pending) :
    match trStep v q p 3 with
    | none => True
    | some (s,_) => trStep v s.1 s.2 3 = some (s,[3]) := by
  cases v <;> cases q <;> cases p <;> first | exact True.intro | rfl

theorem trRun_three_loop (v : Variant) (s : TrState)
    (hs : trStep v s.1 s.2 3 = some (s,[3]))
    (n : Nat) (G : List Nat) :
    trRun v s.1 s.2 (List.replicate n 3 ++ G) =
      (trRun v s.1 s.2 G).map (fun H => List.replicate n 3 ++ H) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, trRun, hs]
    simp [ih,Option.map_map,Function.comp_def]

/-- Every nonempty 3-run is scanned once, followed by pure transport. -/
theorem trRun_three_block (v : Variant) (q : TrPhase) (p : Pending)
    (n : Nat) (G : List Nat) :
    trRun v q p (3 :: (List.replicate n 3 ++ G)) =
      (trStep v q p 3).bind (fun (s,W) =>
        (trRun v s.1 s.2 G).map (fun H => W ++ List.replicate n 3 ++ H)) := by
  rw [trRun]
  have hs := trStep_three_stable v q p
  cases he : trStep v q p 3 with
  | none => rfl
  | some z =>
    rcases z with ⟨s,W⟩
    rw [he] at hs
    simp only [Option.bind_some]
    rw [trRun_three_loop v s hs]
    simp [Option.map_map,Function.comp_def,List.append_assoc]

/-- Input stretch i means a run of 2 + value i threes. An output
    stretch i denotes 1 + value i threes. Arbitrary gap symbols remain literal. -/
inductive RunAtom where
  | literal (g : Nat)
  | stretch (i : Nat)
  deriving DecidableEq, Repr

def inputExpand (value : Nat → Nat) : List RunAtom → List Nat
  | [] => []
  | .literal g :: T => g :: inputExpand value T
  | .stretch i :: T => 3 :: (List.replicate (value i+1) 3 ++ inputExpand value T)

def outputExpand (value : Nat → Nat) : List RunAtom → List Nat
  | [] => []
  | .literal g :: T => g :: outputExpand value T
  | .stretch i :: T => List.replicate (value i+1) 3 ++ outputExpand value T

@[simp] theorem outputExpand_append (value : Nat → Nat) (A B : List RunAtom) :
    outputExpand value (A++B) = outputExpand value A ++ outputExpand value B := by
  induction A with
  | nil => rfl
  | cons a A ih => cases a <;> simp [outputExpand,ih,List.append_assoc]

@[simp] theorem outputExpand_literals (value : Nat → Nat) (G : List Nat) :
    outputExpand value (G.map RunAtom.literal) = G := by
  induction G with
  | nil => rfl
  | cons g G ih => simp [outputExpand,ih]

/-- An entire symbolic run requires just one source transducer edge per atom.
    No valuation is used when deciding parity or successful return. -/
def symbolicRun (v : Variant) (q : TrPhase) (p : Pending) :
    List RunAtom → Option (List RunAtom)
  | [] => (trEnd v q p).map (List.map RunAtom.literal)
  | .literal g :: T =>
    (trStep v q p g).bind fun (s,W) =>
      (symbolicRun v s.1 s.2 T).map (fun H => W.map RunAtom.literal ++ H)
  | .stretch i :: T =>
    (trStep v q p 3).bind fun (s,W) =>
      (symbolicRun v s.1 s.2 T).map
        (fun H => W.map RunAtom.literal ++ (.stretch i :: H))

/-- Exact parametric output for every valuation, including arbitrary large
    counters, with identical success/failure of each parity branch. -/
theorem symbolicRun_exact (v : Variant) (q : TrPhase) (p : Pending)
    (value : Nat → Nat) (T : List RunAtom) :
    trRun v q p (inputExpand value T) =
      (symbolicRun v q p T).map (outputExpand value) := by
  induction T generalizing q p with
  | nil =>
    simp [inputExpand,symbolicRun,trRun,Option.map_map,Function.comp_def]
  | cons a T ih =>
    cases a with
    | literal g =>
      simp only [inputExpand,trRun,symbolicRun]
      cases he : trStep v q p g with
      | none => rfl
      | some z =>
        rcases z with ⟨s,W⟩
        simp [ih,Option.map_map,Function.comp_def]
    | stretch i =>
      simp only [inputExpand,symbolicRun]
      rw [trRun_three_block]
      cases he : trStep v q p 3 with
      | none => rfl
      | some z =>
        rcases z with ⟨s,W⟩
        simp [ih,outputExpand,Option.map_map,Function.comp_def,List.append_assoc]

def runMarks : List RunAtom → List Nat
  | [] => []
  | .literal _ :: T => runMarks T
  | .stretch i :: T => i :: runMarks T

@[simp] theorem runMarks_append (A B : List RunAtom) :
    runMarks (A++B) = runMarks A ++ runMarks B := by
  induction A with
  | nil => rfl
  | cons a A ih => cases a <;> simp [runMarks,ih]

@[simp] theorem runMarks_literals (G : List Nat) :
    runMarks (G.map RunAtom.literal) = [] := by
  induction G with
  | nil => rfl
  | cons g G ih => simp [runMarks,ih]

/-- Success transports every parameter exactly once and in the original order.
    Combining adjacent output runs can merge counters but can never duplicate them. -/
theorem symbolicRun_marks (v : Variant) (q : TrPhase) (p : Pending)
    (T H : List RunAtom) (h : symbolicRun v q p T = some H) :
    runMarks H = runMarks T := by
  induction T generalizing q p H with
  | nil =>
    simp only [symbolicRun] at h
    cases he : trEnd v q p with
    | none => simp [he] at h
    | some W =>
      simp [he] at h
      rw [← h]
      simp [runMarks]
  | cons a T ih =>
    cases a with
    | literal g =>
      simp only [symbolicRun] at h
      cases he : trStep v q p g with
      | none => simp [he] at h
      | some z =>
        rcases z with ⟨s,W⟩
        cases hh : symbolicRun v s.1 s.2 T with
        | none => simp [he,hh] at h
        | some J =>
          simp [he,hh] at h
          rw [← h]
          simp [runMarks,ih _ _ _ hh]
    | stretch i =>
      simp only [symbolicRun] at h
      cases he : trStep v q p 3 with
      | none => simp [he] at h
      | some z =>
        rcases z with ⟨s,W⟩
        cases hh : symbolicRun v s.1 s.2 T with
        | none => simp [he,hh] at h
        | some J =>
          simp [he,hh] at h
          rw [← h]
          simp [runMarks,ih _ _ _ hh]

#print axioms trStep_three_stable
#print axioms trRun_three_block
#print axioms symbolicRun_exact
#print axioms symbolicRun_marks

end BB6Coverage.Agent46Gap
