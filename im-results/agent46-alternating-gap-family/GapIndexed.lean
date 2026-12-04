import GapRegular

namespace BB6Coverage.Agent46Gap

/-- An indexed forward-closed witness. Checking one transition requires
    only a state lookup, rather than a search of the whole witness. -/
structure IndexedWitness (n K m : Nat) where
  states : Fin m → PairState n
  entry : Fin m
  edge : Fin m → Fin K → Fin m

def indexedOK (v : Variant) (D : GapDFA n K)
    (W : IndexedWitness n K m) (terminal : PairState n → Bool) : Bool :=
  decide (W.states W.entry = pairInit D) &&
  (List.finRange m).all (fun i =>
    terminal (W.states i) &&
    (List.finRange K).all (fun g =>
      decide (W.states (W.edge i g) = pairStep v D (W.states i) g.val)))

theorem indexed_walk (v : Variant) (D : GapDFA n K)
    (W : IndexedWitness n K m) (terminal : PairState n → Bool)
    (h : indexedOK v D W terminal = true)
    (i : Fin m) (G : List Nat) (hG : ∀ g ∈ G, g<K) :
    ∃ j, W.states j = walk v D (W.states i) G := by
  induction G generalizing i with
  | nil => exact ⟨i,rfl⟩
  | cons g G ih =>
    have hg := hG g (by simp)
    have ht : ∀ x ∈ G, x<K := by
      intro x hx
      exact hG x (by simp [hx])
    obtain ⟨j,hj⟩ := ih (W.edge i ⟨g,hg⟩) ht
    simp [indexedOK] at h
    have he := (h.2 i).2 ⟨g,hg⟩
    exact ⟨j,by rw [hj,he]; rfl⟩

theorem indexed_terminal (v : Variant) (D : GapDFA n K)
    (W : IndexedWitness n K m) (terminal : PairState n → Bool)
    (h : indexedOK v D W terminal = true)
    (G : List Nat) (hG : accepted D G = true) :
    terminal (walk v D (pairInit D) G) = true := by
  have ha := dRead_alphabet D (some D.start) G hG
  obtain ⟨j,hj⟩ := indexed_walk v D W terminal h W.entry G ha
  simp [indexedOK] at h
  rw [h.1] at hj
  rw [←hj]
  exact (h.2 j).1

theorem indexed_safe (v : Variant) (D : GapDFA n K)
    (W : IndexedWitness n K m)
    (h : indexedOK v D W (terminalOK v D) = true)
    (G : List Nat) (hG : accepted D G = true) :
    ∃ t H, canonical v G = .live t H ∧ accepted D H = true := by
  have ht := indexed_terminal v D W (terminalOK v D) h G hG
  simp only [terminalOK,walk_input,walk_even,walk_odd,pairInit,bEval_init] at ht
  change dAccept D (dRead D (some D.start) G) = true at hG
  rw [hG] at ht
  have hh : branchAccept v D .first G = true ∨ branchAccept v D .empty G = true := by
    simpa using ht
  rcases hh with hh|hh
  · exact branchAccept_sound v D .first (Or.inl rfl) G hh
  · exact branchAccept_sound v D .empty (Or.inr rfl) G hh

/-- A branch can be rejected without being unsafe: this predicate checks
    successful-return closure, not nonhalting. In particular it never
    excludes a genuine halt solely because no parity branch succeeds. -/
def bClosed (v : Variant) (D : GapDFA n K) (b : Option (BState n)) (G : List Nat) : Bool :=
  match b with
  | none => true
  | some t =>
    match trRun v t.phase t.pending G with
    | none => true
    | some H => dAccept D (dRead D t.out H)

theorem bClosed_cons (v : Variant) (D : GapDFA n K) (b : Option (BState n))
    (g : Nat) (G : List Nat) :
    bClosed v D b (g::G) = bClosed v D (bStep v D b g) G := by
  cases b with
  | none => rfl
  | some b =>
    simp only [bClosed,bStep,Option.bind_some,trRun]
    cases he : trStep v b.phase b.pending g with
    | none => rfl
    | some x =>
      rcases x with ⟨⟨q,p⟩,J⟩
      simp only [Option.bind_some,Option.map_some]
      cases hr : trRun v q p G with
      | none => rfl
      | some H => simp [hr,dRead_append]

def branchClosed (v : Variant) (D : GapDFA n K) (p : Pending) (G : List Nat) : Bool :=
  match branch v p G with
  | none => true
  | some H => accepted D H

theorem bClosed_init (v : Variant) (D : GapDFA n K) (p : Pending) (G : List Nat) :
    bClosed v D (bInit D p) G = branchClosed v D p G := by
  simp only [bInit,bClosed,branchClosed,branch]
  cases h : trRun v TrPhase.a (pushBit p false).1 G with
  | none => rfl
  | some W => simp [h,accepted,dRead_append]

theorem walk_closed_even (v : Variant) (D : GapDFA n K) (s : PairState n) (G : List Nat) :
    bClosed v D (walk v D s G).evenBranch [] = bClosed v D s.evenBranch G := by
  induction G generalizing s with
  | nil => rfl
  | cons g G ih => rw [walk,ih,bClosed_cons]; rfl

theorem walk_closed_odd (v : Variant) (D : GapDFA n K) (s : PairState n) (G : List Nat) :
    bClosed v D (walk v D s G).oddBranch [] = bClosed v D s.oddBranch G := by
  induction G generalizing s with
  | nil => rfl
  | cons g G ih => rw [walk,ih,bClosed_cons]; rfl

def terminalClosed (v : Variant) (D : GapDFA n K) (s : PairState n) : Bool :=
  !dAccept D s.input || (bClosed v D s.evenBranch [] && bClosed v D s.oddBranch [])

theorem indexed_closed (v : Variant) (D : GapDFA n K)
    (W : IndexedWitness n K m)
    (h : indexedOK v D W (terminalClosed v D) = true)
    (G H : List Nat) (t : Nat)
    (hG : accepted D G = true) (hstep : canonical v G = .live t H) :
    accepted D H = true := by
  have ht := indexed_terminal v D W (terminalClosed v D) h G hG
  simp only [terminalClosed,walk_input,walk_closed_even,walk_closed_odd,pairInit,bClosed_init] at ht
  change dAccept D (dRead D (some D.start) G) = true at hG
  rw [hG] at ht
  have hh : branchClosed v D .first G = true ∧ branchClosed v D .empty G = true := by
    simpa using ht
  obtain ⟨p,hp,hb⟩ := branch_complete v G H t hstep
  rcases hp with rfl|rfl
  · simpa [branchClosed,hb] using hh.1
  · simpa [branchClosed,hb] using hh.2

#print axioms indexed_safe
#print axioms indexed_closed
end BB6Coverage.Agent46Gap

namespace BB6Coverage.Agent46Gap

/-- A proof-producing regular closure also covers every finite live path,
    regardless of whether a later return halts. -/
inductive LiveReach (v : Variant) : List Nat → List Nat → Prop
  | refl (G) : LiveReach v G G
  | step {G H J t} : LiveReach v G H → canonical v H = .live t J → LiveReach v G J

theorem indexed_reach (v : Variant) (D : GapDFA n K)
    (W : IndexedWitness n K m)
    (h : indexedOK v D W (terminalClosed v D) = true)
    {G H : List Nat} (hG : accepted D G = true) (hR : LiveReach v G H) :
    accepted D H = true := by
  induction hR with
  | refl => exact hG
  | step _ hs ih => exact indexed_closed v D W h _ _ _ ih hs

/-- A finite checked product between two deterministic automata. -/
structure DisjointWitness (n l K m : Nat) where
  states : Fin m → (Fin n × Fin l)
  entry : Fin m
  edge : Fin m → Fin K → Fin m

def disjointOK (D : GapDFA n K) (E : GapDFA l K)
    (W : DisjointWitness n l K m) : Bool :=
  decide (W.states W.entry = (D.start,E.start)) &&
  (List.finRange m).all (fun i =>
    !(D.accept (W.states i).1 && E.accept (W.states i).2) &&
    (List.finRange K).all (fun g =>
      decide (W.states (W.edge i g) =
        (D.next (W.states i).1 g,E.next (W.states i).2 g))))

theorem disjoint_walk (D : GapDFA n K) (E : GapDFA l K)
    (W : DisjointWitness n l K m)
    (h : disjointOK D E W = true) (i : Fin m) (G : List Nat)
    (hG : ∀ g ∈ G, g<K) :
    ∃ j, dRead D (some (W.states i).1) G = some (W.states j).1 ∧
         dRead E (some (W.states i).2) G = some (W.states j).2 := by
  induction G generalizing i with
  | nil => exact ⟨i,rfl,rfl⟩
  | cons g G ih =>
    have hg := hG g (by simp)
    have ht : ∀ x ∈ G, x<K := by
      intro x hx
      exact hG x (by simp [hx])
    obtain ⟨j,hj,hk⟩ := ih (W.edge i ⟨g,hg⟩) ht
    simp [disjointOK] at h
    have he := (h.2 i).2 ⟨g,hg⟩
    rw [he] at hj hk
    exact ⟨j,by simpa [dRead,dNext,hg] using hj,
             by simpa [dRead,dNext,hg] using hk⟩

theorem disjoint_sound (D : GapDFA n K) (E : GapDFA l K)
    (W : DisjointWitness n l K m) (h : disjointOK D E W = true)
    (G : List Nat) (hG : accepted D G = true) :
    accepted E G = false := by
  have ha := dRead_alphabet D (some D.start) G hG
  obtain ⟨j,hj,hk⟩ := disjoint_walk D E W h W.entry G ha
  simp [disjointOK] at h
  rw [h.1] at hj hk
  unfold accepted at hG ⊢
  rw [hj] at hG
  rw [hk]
  have ht := (h.2 j).1
  simp [dAccept] at hG ⊢
  simp [hG] at ht
  exact ht

theorem root_exclusion (v : Variant) (D : GapDFA n K)
    (W : IndexedWitness n K m) (E : GapDFA l K)
    (U : DisjointWitness n l K p)
    (h : indexedOK v D W (terminalClosed v D) = true)
    (hr : accepted D [2,0,2] = true)
    (hd : disjointOK D E U = true)
    (G : List Nat) (hG : LiveReach v [2,0,2] G) :
    accepted E G = false :=
  disjoint_sound D E U hd G (indexed_reach v D W h hr hG)

#print axioms indexed_reach
#print axioms root_exclusion
end BB6Coverage.Agent46Gap

namespace BB6Coverage.Agent46Gap

theorem liveReach_trans {v : Variant} {G H J : List Nat}
    (h : LiveReach v G H) (k : LiveReach v H J) : LiveReach v G J := by
  induction k with
  | refl => exact h
  | step _ hs ih => exact LiveReach.step ih hs

theorem iterate_liveReach (v : Variant) (k n : Nat) (G H : List Nat)
    (h : iterate v k G = .live n H) : LiveReach v G H := by
  induction k generalizing n G H with
  | zero =>
    simp [iterate] at h
    rcases h with ⟨_,rfl⟩
    exact .refl _
  | succ k ih =>
    rw [iterate] at h
    cases he : canonical v G with
    | halted t => rw [he] at h; contradiction
    | live t J =>
      rw [he] at h
      change addReturn t (iterate v k J) = .live n H at h
      cases hj : iterate v k J with
      | halted u => rw [hj] at h; contradiction
      | live u L =>
        rw [hj] at h
        simp only [addReturn,ReturnResult.live.injEq] at h
        rcases h with ⟨_,rfl⟩
        exact liveReach_trans (LiveReach.step (LiveReach.refl G) he) (ih u J L hj)

theorem indexed_root_never (v : Variant) (D : GapDFA n K)
    (W : IndexedWitness n K m)
    (h : indexedOK v D W (terminalOK v D) = true)
    (hr : accepted D [2,0,2] = true) : BB6Coverage.NeverHalts (machine v) := by
  apply (never_iff v).2
  have H (k : Nat) (G : List Nat) (hG : accepted D G = true) :
      ∃ t J, iterate v k G = .live t J ∧ accepted D J = true := by
    induction k generalizing G with
    | zero => exact ⟨0,G,rfl,hG⟩
    | succ k ih =>
      obtain ⟨t,J,ht,hJ⟩ := indexed_safe v D W h G hG
      obtain ⟨u,L,hu,hL⟩ := ih J hJ
      exact ⟨t+u,L,by simp [iterate,ht,hu,addReturn],hL⟩
  intro k
  obtain ⟨t,J,ht,_⟩ := H k [2,0,2] hr
  exact ⟨t,J,ht⟩

#print axioms iterate_liveReach
#print axioms indexed_root_never
end BB6Coverage.Agent46Gap
