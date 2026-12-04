import GapSource

namespace BB6Coverage.Agent46Gap

/-- Streaming the reversed scanner tail. `first` guesses an even tail
    (the outermost run is still to be read); `empty` guesses an odd tail.
    Neither guess changes the underlying counted machine. -/
inductive Pending where
  | first | empty | one | two
  deriving DecidableEq, Repr

def emitPair (a : First) (b : Bool) : List Nat :=
  if b then [2,a.val-1] else [a.val+1]

def emitEnd (a : First) : List Nat :=
  match a with
  | .one => []
  | .two => [2,0]
  | .three => [2,1]

def pendingOf (b : Bool) : Pending := if b then .two else .one

def pushBit (p : Pending) (b : Bool) : Pending × List Nat :=
  match p with
  | .first => (.empty,emitEnd (afterFirst b))
  | .empty => (pendingOf b,[])
  | .one => (.empty,emitPair (afterFirst b) false)
  | .two => (.empty,emitPair (afterFirst b) true)

def finishBits (p : Pending) (a : First) : Option (List Nat) :=
  match p with
  | .first => some (emitEnd a)
  | .empty => none
  | .one => some (emitPair a false)
  | .two => some (emitPair a true)

/-- Read a nearest-first tail in reverse order. -/
def reverseStream (p : Pending) : List Bool → Pending × List Nat
  | [] => (p,[])
  | b::T =>
    let x := reverseStream p T
    let y := pushBit x.1 b
    (y.1,x.2 ++ y.2)

def finishStream (p : Pending) (T : List Bool) (a : First) : Option (List Nat) :=
  let x := reverseStream p T
  (finishBits x.1 a).map (fun W => x.2 ++ W)

theorem finishStream_pair (p : Pending) (T : List Bool) (a : First) (b c : Bool) :
    finishStream p (b::c::T) a =
      (finishStream p T (afterFirst c)).map (fun W => W ++ emitPair a b) := by
  unfold finishStream
  simp only [reverseStream]
  generalize he : reverseStream p T = x
  rcases x with ⟨q,W⟩
  cases q <;> cases b <;> cases c <;> cases a <;>
    simp [pushBit,finishBits,pendingOf,emitPair,emitEnd,afterFirst,First.val,List.append_assoc]

theorem finishStream_sound (a : First) (G : List Nat) (T : List Bool) (p : Pending)
    (hp : p=.first ∨ p=.empty) (W : List Nat)
    (h : finishStream p T a = some W) :
    (decode a G T).2 = W ++ G := by
  fun_induction decode a G T generalizing p W
  all_goals try
    (rcases hp with rfl|rfl <;>
      simp [finishStream,reverseStream,pushBit,pendingOf,finishBits,emitPair,emitEnd,afterFirst,First.val] at h <;>
      subst W <;> rfl)
  all_goals try
    (rename_i a G; cases a <;> rcases hp with rfl|rfl <;>
      simp [finishStream,reverseStream,pushBit,pendingOf,finishBits,emitPair,emitEnd,afterFirst,First.val] at h <;>
      subst W <;> rfl)
  all_goals
    rw [finishStream_pair] at h
    cases he : finishStream p _ (afterFirst _) with
    | none => rw [he] at h; contradiction
    | some V =>
      rw [he] at h
      simp only [Option.map_some,Option.some.injEq] at h
      subst W
      rename_i a G b T d ih
      rw [ih p hp V he]
      simp [emitPair,List.append_assoc]

theorem finishStream_total (a : First) (T : List Bool) :
    ∃ p W, (p=.first ∨ p=.empty) ∧ finishStream p T a = some W := by
  match T with
  | [] => exact ⟨.first,emitEnd a,Or.inl rfl,rfl⟩
  | [b] => cases b <;> exact ⟨.empty,_,Or.inr rfl,rfl⟩
  | b::c::T =>
    obtain ⟨p,W,hp,h⟩ := finishStream_total (afterFirst c) T
    exact ⟨p,W++emitPair a b,hp,by rw [finishStream_pair,h]; rfl⟩
termination_by T.length

end BB6Coverage.Agent46Gap


namespace BB6Coverage.Agent46Gap

/-- Finite control of the forward canonical transduction. The bzero
    phase postpones the source scanner's lookahead by one input symbol.
    The inc phase implements the exceptional 1LB suffix increment. -/
inductive TrPhase where
  | a | b | bzero | f | copy | inc
  deriving DecidableEq, Repr

abbrev TrState := TrPhase × Pending
abbrev TrEdge := Option (TrState × List Nat)

def trPhase : Phase → TrPhase
  | .a => .a
  | .b => .b
  | .f => .f

def trMove (q : TrPhase) (p : Pending) (B : List Bool) : TrEdge :=
  let x := reverseStream p B
  some ((q,x.1),x.2)

def trExit (p : Pending) (a : First) (B : List Bool)
    (J : List Nat) (q : TrPhase := .copy) : TrEdge :=
  let x := reverseStream p B
  (finishBits x.1 a).map (fun W => ((q,.empty),x.2 ++ W ++ J))

def trStep (v : Variant) : TrPhase → Pending → Nat → TrEdge
  | .a,p,0 => trExit p .two [] []
  | .a,p,1 => trMove .f p []
  | .a,p,2 => trMove .b p [false]
  | .a,p,3 => trMove .a p [false,false]
  | .a,p,n+4 => trExit p .one [false,false] [n]
  | .b,p,0 => trMove .bzero p [true]
  | .b,p,1 => trMove .b p [false]
  | .b,p,2 => trMove .a p [false,false]
  | .b,p,n+3 => trExit p .one [false,false] [n]
  | .bzero,p,0 => trMove .a p []
  | .bzero,p,n+1 => trExit p .one [] [n]
  | .f,_,0 => none
  | .f,p,n+1 =>
    match v with
    | .ra0 => trExit p .one [false] [n+1]
    | .ra1 => trExit p .one [false] [0,n]
    | .re0 => trExit p .two [false] [n]
    | .rb0 => trExit p .two [] [n+2]
    | .lb1 => match n with
      | 0 => trExit p .two [] [] .inc
      | k+1 => trExit p .two [false] [k+1]
    | .la1 => match n with
      | 0 => trMove .a p [false,false]
      | k+1 => trExit p .one [false,false] [k]
  | .copy,_,g => some ((.copy,.empty),[g])
  | .inc,_,g => some ((.copy,.empty),[g+3])

def trFinish (p : Pending) (a : First) (B : List Bool)
    (J : List Nat) : Option (List Nat) :=
  let x := reverseStream p B
  (finishBits x.1 a).map (fun W => x.2 ++ W ++ J)

def trEnd (v : Variant) : TrPhase → Pending → Option (List Nat)
  | .a,p => trFinish p .one [false,false] []
  | .b,p => trFinish p .one [false,false] []
  | .bzero,p => trFinish p .one [] []
  | .f,p => match v with
    | .ra0 => trFinish p .one [false] []
    | .ra1 => trFinish p .one [false] [0]
    | .re0 => trFinish p .two [false] []
    | .rb0 => trFinish p .two [] []
    | .lb1 => trFinish p .two [false] []
    | .la1 => trFinish p .one [false,false] []
  | .copy,_ => some []
  | .inc,_ => some []

def trRun (v : Variant) (q : TrPhase) (p : Pending) : List Nat → Option (List Nat)
  | [] => trEnd v q p
  | g::G =>
    (trStep v q p g).bind fun (s,W) =>
      (trRun v s.1 s.2 G).map (fun J => W ++ J)

@[simp] theorem trRun_copy (v : Variant) (p : Pending) (G : List Nat) :
    trRun v .copy p G = some G := by
  induction G generalizing p with
  | nil => rfl
  | cons g G ih => simp [trRun,trStep,ih]

@[simp] theorem trRun_inc (v : Variant) (p : Pending) (G : List Nat) :
    trRun v .inc p G = some (match G with | [] => [] | g::J => (g+3)::J) := by
  cases G <;> simp [trRun,trStep,trEnd]

def streamStop (p : Pending) : ScanEnd → Option (List Nat)
  | .halt _ _ => none
  | .exit J a T =>
    (finishStream p T a).map (fun W => W ++ J)

theorem reverseStream_append (p : Pending) (B T : List Bool) :
    reverseStream p (B++T) =
      let x := reverseStream p T
      let y := reverseStream x.1 B
      (y.1,x.2 ++ y.2) := by
  induction B with
  | nil => simp [reverseStream]
  | cons b B ih => simp [reverseStream,ih,List.append_assoc]

theorem streamStop_exit (p : Pending) (T B : List Bool) (a : First) (J : List Nat) :
    streamStop p (.exit J a (B++T)) =
      (trFinish (reverseStream p T).1 a B J).map (fun W => (reverseStream p T).2 ++ W) := by
  simp [streamStop,finishStream,reverseStream_append,trFinish,Option.map_map,List.append_assoc,Function.comp_def]

theorem trRun_exit (v : Variant) (p : Pending) (a : First)
    (J G : List Nat) (bits : List Bool) :
    ((trExit p a bits J).bind fun (s,W) =>
        (trRun v s.1 s.2 G).map (fun H => W++H)) =
      trFinish p a bits (J++G) := by
  simp [trExit,trFinish]
  cases finishBits (reverseStream p bits).1 a <;> simp [List.append_assoc]

theorem trRun_incExit (v : Variant) (p : Pending) (a : First)
    (B : List Bool) (G : List Nat) :
    ((trExit p a B [] .inc).bind fun (s,W) =>
        (trRun v s.1 s.2 G).map (fun H => W++H)) =
      trFinish p a B (match G with | [] => [] | g::J => (g+3)::J) := by
  simp [trExit,trFinish]
  cases finishBits (reverseStream p B).1 a <;> simp [List.append_assoc]

theorem trRun_move (v : Variant) (q : TrPhase) (p : Pending)
    (B : List Bool) (G : List Nat) :
    ((trMove q p B).bind fun (s,W) =>
        (trRun v s.1 s.2 G).map (fun H => W++H)) =
      (trRun v q (reverseStream p B).1 G).map (fun H => (reverseStream p B).2 ++ H) := by
  rfl

/-- Streaming the scanner is exact for every initial decoder tail,
    including both guesses of its final parity. -/
theorem scan_transducer (v : Variant) (q : Phase) (G : List Nat) (T : List Bool)
    (p : Pending) :
    streamStop p (scan v q G T).stop =
      (trRun v (trPhase q) (reverseStream p T).1 G).map
        (fun W => (reverseStream p T).2 ++ W) := by
  fun_induction scan v q G T
  all_goals try subst v
  all_goals simp only [bump]
  all_goals try
    (rename_i ih; rw [ih]; simp [trPhase,trRun,trStep,trRun_move,reverseStream,Option.map_map,List.append_assoc])
  all_goals try
    (simp [trPhase,trRun,trStep,trEnd,trRun_exit,trRun_incExit,trRun_move,streamStop,finishStream,trFinish,reverseStream,Option.map_map,List.append_assoc])
  all_goals try
    (generalize he : reverseStream p _ = x
     rcases x with ⟨s,W⟩
     cases s <;> simp [trExit,trMove,trFinish,trRun,trStep,trEnd,reverseStream,pushBit,finishBits,pendingOf,emitPair,emitEnd,afterFirst,First.val,List.append_assoc,Function.comp_def,Option.map_map])


/-- Two parity guesses, with the original singleton right-tail included. -/
def branch (v : Variant) (p : Pending) (G : List Nat) : Option (List Nat) :=
  let x := pushBit p false
  (trRun v .a x.1 G).map (fun W => x.2++W)

theorem branch_scan (v : Variant) (p : Pending) (G : List Nat) :
    branch v p G = streamStop p (scan v .a G [false]).stop := by
  rw [scan_transducer]
  simp [branch,reverseStream,trPhase]

theorem branch_sound (v : Variant) (p : Pending) (G H : List Nat)
    (hp : p=.first ∨ p=.empty) (h : branch v p G = some H) :
    ∃ n, canonical v G = .live n H := by
  rw [branch_scan] at h
  unfold canonical
  cases hs : scan v .a G [false] with
  | mk k stop =>
    cases stop with
    | halt J T => rw [hs] at h; contradiction
    | exit J a T =>
      rw [hs] at h
      simp only [streamStop] at h
      cases he : finishStream p T a with
      | none => rw [he] at h; contradiction
      | some W =>
        rw [he] at h
        simp only [Option.map_some,Option.some.injEq] at h
        subst H
        exact ⟨k+(decode a J T).1,by simp [finishStream_sound a J T p hp W he]⟩

theorem branch_complete (v : Variant) (G H : List Nat) (n : Nat)
    (h : canonical v G = .live n H) :
    ∃ p, (p=.first ∨ p=.empty) ∧ branch v p G = some H := by
  unfold canonical at h
  cases hs : scan v .a G [false] with
  | mk k stop =>
    cases stop with
    | halt J T => rw [hs] at h; contradiction
    | exit J a T =>
      rw [hs] at h
      simp only [ReturnResult.live.injEq] at h
      rcases h with ⟨_,hH⟩
      obtain ⟨p,W,hp,he⟩ := finishStream_total a T
      refine ⟨p,hp,?_⟩
      rw [branch_scan,hs]
      simp [streamStop,he,←hH,finishStream_sound a J T p hp W he]

#print axioms scan_transducer
#print axioms branch_sound
#print axioms branch_complete
end BB6Coverage.Agent46Gap


namespace BB6Coverage.Agent46Gap

/-- A finite alphabet and finite DFA state set. Symbols outside the
    declared alphabet are rejected, not clamped. -/
structure GapDFA (n K : Nat) where
  start : Fin n
  next : Fin n → Fin K → Fin n
  accept : Fin n → Bool

def dNext (D : GapDFA n K) (q : Option (Fin n)) (g : Nat) : Option (Fin n) :=
  if h : g < K then q.map (fun r => D.next r ⟨g,h⟩) else none

def dRead (D : GapDFA n K) (q : Option (Fin n)) : List Nat → Option (Fin n)
  | [] => q
  | g::G => dRead D (dNext D q g) G

def dAccept (D : GapDFA n K) : Option (Fin n) → Bool
  | none => false
  | some q => D.accept q

def accepted (D : GapDFA n K) (G : List Nat) : Bool :=
  dAccept D (dRead D (some D.start) G)

theorem dRead_append (D : GapDFA n K) (q : Option (Fin n)) (G H : List Nat) :
    dRead D q (G++H) = dRead D (dRead D q G) H := by
  induction G generalizing q with
  | nil => rfl
  | cons g G ih => exact ih _

@[simp] theorem dRead_none (D : GapDFA n K) (G : List Nat) :
    dRead D none G = none := by
  induction G with
  | nil => rfl
  | cons g G ih => simp [dRead,dNext,ih]

theorem dRead_alphabet (D : GapDFA n K) (q : Option (Fin n)) (G : List Nat)
    (h : dAccept D (dRead D q G) = true) :
    ∀ g ∈ G, g < K := by
  induction G generalizing q with
  | nil => simp
  | cons x G ih =>
    have hx : x < K := by
      by_cases hn : x < K
      · exact hn
      · simp [dRead,dNext,hn,dAccept] at h
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl|hg
    · exact hx
    · exact ih (dNext D q x) h g hg

/-- A rejected parity branch is none. An output-alphabet overflow is
    kept as an explicit none DFA state in an otherwise live branch. -/
structure BState (n : Nat) where
  phase : TrPhase
  pending : Pending
  out : Option (Fin n)
  deriving DecidableEq, Repr

def bInit (D : GapDFA n K) (p : Pending) : Option (BState n) :=
  let x := pushBit p false
  some ⟨.a,x.1,dRead D (some D.start) x.2⟩

def bStep (v : Variant) (D : GapDFA n K) (b : Option (BState n)) (g : Nat) :
    Option (BState n) :=
  b.bind fun t =>
    (trStep v t.phase t.pending g).map fun (s,W) =>
      ⟨s.1,s.2,dRead D t.out W⟩

def bEval (v : Variant) (D : GapDFA n K) (b : Option (BState n)) (G : List Nat) : Bool :=
  match b with
  | none => false
  | some t =>
    match trRun v t.phase t.pending G with
    | none => false
    | some W => dAccept D (dRead D t.out W)

theorem bEval_cons (v : Variant) (D : GapDFA n K) (b : Option (BState n))
    (g : Nat) (G : List Nat) :
    bEval v D b (g::G) = bEval v D (bStep v D b g) G := by
  cases b with
  | none => rfl
  | some b =>
    simp only [bEval,bStep,Option.bind_some,trRun]
    cases he : trStep v b.phase b.pending g with
    | none => rfl
    | some x =>
      rcases x with ⟨⟨q,p⟩,W⟩
      simp only [Option.bind_some,Option.map_some]
      cases hr : trRun v q p G with
      | none => rfl
      | some H => simp [hr,dRead_append]

def branchAccept (v : Variant) (D : GapDFA n K) (p : Pending) (G : List Nat) : Bool :=
  match branch v p G with
  | none => false
  | some H => accepted D H

theorem bEval_init (v : Variant) (D : GapDFA n K) (p : Pending) (G : List Nat) :
    bEval v D (bInit D p) G = branchAccept v D p G := by
  simp only [bInit,bEval,branchAccept,branch]
  cases h : trRun v TrPhase.a (pushBit p false).1 G with
  | none => rfl
  | some W => simp [h,accepted,dRead_append]

structure PairState (n : Nat) where
  input : Option (Fin n)
  evenBranch : Option (BState n)
  oddBranch : Option (BState n)
  deriving DecidableEq, Repr

def pairInit (D : GapDFA n K) : PairState n :=
  ⟨some D.start,bInit D .first,bInit D .empty⟩

def pairStep (v : Variant) (D : GapDFA n K) (s : PairState n) (g : Nat) : PairState n :=
  ⟨dNext D s.input g,bStep v D s.evenBranch g,bStep v D s.oddBranch g⟩

def walk (v : Variant) (D : GapDFA n K) (s : PairState n) : List Nat → PairState n
  | [] => s
  | g::G => walk v D (pairStep v D s g) G

theorem walk_input (v : Variant) (D : GapDFA n K) (s : PairState n) (G : List Nat) :
    (walk v D s G).input = dRead D s.input G := by
  induction G generalizing s with
  | nil => rfl
  | cons g G ih => exact ih _

theorem walk_even (v : Variant) (D : GapDFA n K) (s : PairState n) (G : List Nat) :
    bEval v D (walk v D s G).evenBranch [] = bEval v D s.evenBranch G := by
  induction G generalizing s with
  | nil => rfl
  | cons g G ih =>
    rw [walk,ih,bEval_cons]
    rfl

theorem walk_odd (v : Variant) (D : GapDFA n K) (s : PairState n) (G : List Nat) :
    bEval v D (walk v D s G).oddBranch [] = bEval v D s.oddBranch G := by
  induction G generalizing s with
  | nil => rfl
  | cons g G ih =>
    rw [walk,ih,bEval_cons]
    rfl

/-- At every accepted complete input, at least one branch must be a
    successful return with an accepted output. Thus actual halt,
    overflow and wrong parity cannot be mistaken for accepted output. -/
def terminalOK (v : Variant) (D : GapDFA n K) (s : PairState n) : Bool :=
  !dAccept D s.input || bEval v D s.evenBranch [] || bEval v D s.oddBranch []

/-- A finite list of product states is a checkable forward-closed
    witness. No completeness or minimality of the list is trusted. -/
def certificateOK (v : Variant) (D : GapDFA n K) (S : List (PairState n)) : Bool :=
  decide (pairInit D ∈ S) &&
  S.all (fun s => terminalOK v D s &&
    (List.finRange K).all (fun g => decide (pairStep v D s g.val ∈ S)))

theorem certificate_init (v : Variant) (D : GapDFA n K) (S : List (PairState n))
    (h : certificateOK v D S = true) : pairInit D ∈ S := by
  simp [certificateOK] at h
  exact h.1

theorem certificate_step (v : Variant) (D : GapDFA n K) (S : List (PairState n))
    (h : certificateOK v D S = true) (s : PairState n) (hs : s ∈ S)
    (g : Nat) (hg : g < K) : pairStep v D s g ∈ S := by
  simp [certificateOK] at h
  have hp := (h.2 s hs).2 ⟨g,hg⟩
  exact hp

theorem certificate_terminal (v : Variant) (D : GapDFA n K) (S : List (PairState n))
    (h : certificateOK v D S = true) (s : PairState n) (hs : s ∈ S) :
    terminalOK v D s = true := by
  simp [certificateOK] at h
  exact (h.2 s hs).1

theorem certificate_walk (v : Variant) (D : GapDFA n K) (S : List (PairState n))
    (h : certificateOK v D S = true) (s : PairState n) (hs : s ∈ S)
    (G : List Nat) (hG : ∀ g ∈ G, g<K) : walk v D s G ∈ S := by
  induction G generalizing s with
  | nil => exact hs
  | cons g G ih =>
    apply ih (pairStep v D s g)
    · exact certificate_step v D S h s hs g (hG g (by simp))
    · intro x hx
      exact hG x (by simp [hx])

theorem certificate_branch (v : Variant) (D : GapDFA n K) (S : List (PairState n))
    (h : certificateOK v D S = true) (G : List Nat) (hG : accepted D G = true) :
    branchAccept v D .first G = true ∨ branchAccept v D .empty G = true := by
  have ha := dRead_alphabet D (some D.start) G hG
  have hw := certificate_walk v D S h (pairInit D) (certificate_init v D S h) G ha
  have ht := certificate_terminal v D S h _ hw
  simp only [terminalOK,walk_input,walk_even,walk_odd,pairInit,bEval_init] at ht
  change dAccept D (dRead D (some D.start) G) = true at hG
  rw [hG] at ht
  simpa using ht

theorem branchAccept_sound (v : Variant) (D : GapDFA n K) (p : Pending)
    (hp : p=.first ∨ p=.empty) (G : List Nat) (h : branchAccept v D p G = true) :
    ∃ t H, canonical v G = .live t H ∧ accepted D H = true := by
  unfold branchAccept at h
  cases he : branch v p G with
  | none => rw [he] at h; contradiction
  | some H =>
    rw [he] at h
    obtain ⟨t,ht⟩ := branch_sound v p G H hp he
    exact ⟨t,H,ht,h⟩

theorem certificate_sound (v : Variant) (D : GapDFA n K) (S : List (PairState n))
    (h : certificateOK v D S = true) (G : List Nat) (hG : accepted D G = true) :
    ∃ t H, canonical v G = .live t H ∧ accepted D H = true := by
  rcases certificate_branch v D S h G hG with h|h
  · exact branchAccept_sound v D .first (Or.inl rfl) G h
  · exact branchAccept_sound v D .empty (Or.inr rfl) G h

theorem certificate_iterate (v : Variant) (D : GapDFA n K) (S : List (PairState n))
    (h : certificateOK v D S = true) (k : Nat) (G : List Nat)
    (hG : accepted D G = true) :
    ∃ t H, iterate v k G = .live t H ∧ accepted D H = true := by
  induction k generalizing G with
  | zero => exact ⟨0,G,rfl,hG⟩
  | succ k ih =>
    obtain ⟨t,J,ht,hJ⟩ := certificate_sound v D S h G hG
    obtain ⟨u,H,hu,hH⟩ := ih J hJ
    exact ⟨t+u,H,by simp [iterate,ht,hu,addReturn],hH⟩
/-- A finite DFA certificate, rooted at the authentic blank section,
    directly proves the original raw six-state machine never halts. -/
theorem root_certificate_never (v : Variant) (D : GapDFA n K) (S : List (PairState n))
    (h : certificateOK v D S = true) (hroot : accepted D [2,0,2] = true) :
    BB6Coverage.NeverHalts (machine v) := by
  apply (never_iff v).2
  intro k
  obtain ⟨t,H,ht,_⟩ := certificate_iterate v D S h k [2,0,2] hroot
  exact ⟨t,H,ht⟩

#print axioms certificate_sound
#print axioms certificate_iterate
#print axioms root_certificate_never
end BB6Coverage.Agent46Gap
