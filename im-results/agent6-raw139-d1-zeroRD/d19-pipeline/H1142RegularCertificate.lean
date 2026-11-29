import H1142RegularAutomata

namespace BB6.Agent6H1142.Regular
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142

structure WordDFA (S : Type) where
  start : S
  step : S → Nat → S
  final : S → Bool

def WordDFA.run (D : WordDFA S) (s : S) (w : List Nat) := w.foldl D.step s

def WordDFA.accept (D : WordDFA S) (w : List Nat) : Prop := D.final (D.run D.start w) = true

def graphCheck [BEq S] (D : WordDFA S) (T : List (Nat × S × S)) : Bool :=
  T.contains (0,D.start,D.start) && T.all (fun (t,l,r) =>
    (t != sectionDFA.final || !D.final l || D.final r) &&
      (sectionDFA.edges[t]?.getD []).all (fun (a,b,u) => T.contains (u,D.step l a,D.step r b)))

theorem graph_run [BEq S] [LawfulBEq S] {D : WordDFA S} {T : List (Nat × S × S)}
    (hcheck : graphCheck D T = true) {t : Nat} {l r : S} {x y : List Nat}
    (hstart : (t,l,r) ∈ T) (h : sectionDFA.run t x y = some sectionDFA.final)
    (ha : D.final (D.run l x) = true) : D.final (D.run r y) = true := by
  have hrows := (Bool.and_eq_true_iff.mp hcheck).2
  induction x generalizing y t l r with
  | nil =>
    cases y with
    | nil =>
      simp [PairDFA.run] at h
      subst t
      have hh := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hrows _ hstart)).1
      simp [WordDFA.run] at ha ⊢
      simpa [ha] using hh
    | cons b y => simp [PairDFA.run] at h
  | cons a x ih =>
    cases y with
    | nil => simp [PairDFA.run] at h
    | cons b y =>
      cases he : sectionDFA.step t a b with
      | none => simp [PairDFA.run,he] at h
      | some u =>
        have hr : sectionDFA.run u x y = some sectionDFA.final := by simpa [PairDFA.run,he] using h
        have hm := PairDFA.step_mem he
        have hh := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hrows _ hstart)).2
        have hn := List.contains_iff_mem.mp (List.all_eq_true.mp hh (a,b,u) hm)
        exact ih (y := y) hn hr ha

theorem graph_closed [BEq S] [LawfulBEq S] {D : WordDFA S} {T : List (Nat × S × S)}
    (h : graphCheck D T = true) {x y : List Nat} (hx : D.accept x) (hr : SectionRel x y) : D.accept y :=
  graph_run h (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).1) (sectionDFA_sound hr) hx

theorem WordDFA.pad {D : WordDFA S} (h0 : D.step D.start 0 = D.start)
    (hf : ∀ s, D.final (D.step s 0) = D.final s) (w : List Nat) (a b : Nat) :
    D.accept (padWord w a b) ↔ D.accept w := by
  have ha : D.run D.start (List.replicate a 0) = D.start := by
    induction a with
    | zero => rfl
    | succ a ih => simpa [WordDFA.run,List.replicate_succ,h0] using ih
  have hb (s : S) : D.final (D.run s (List.replicate b 0)) = D.final s := by
    induction b generalizing s with
    | zero => rfl
    | succ b ih => simpa [WordDFA.run,List.replicate_succ,hf] using (ih (D.step s 0)).trans (hf s)
  unfold WordDFA.accept padWord WordDFA.run at *
  simp only [List.foldl_append,ha,hb]

/-- Guard a word recognizer by a three-phase safety automaton: before C0,
    after C0, rejected. Ordinary tape bits preserve the phase. -/
def phase (s a : Nat) : Nat := if a ≤ 1 then s else if s = 0 ∧ a = 6 then 1 else 2

def guarded (D : WordDFA S) : WordDFA (S × Nat) :=
  ⟨(D.start,0),fun (s,q) a => (D.step s a,phase q a),fun (s,q) => D.final s && q == 1⟩

theorem phase_plain (q : Nat) (w : List Bool) : (w.map plain).foldl phase q = q := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simpa [plain,phase] using ih

theorem guarded_safe {D : WordDFA S} (z : Z0) (h : (guarded D).accept (word z)) : sectionPoint z := by
  have hg (w : List Nat) (s : S) (q : Nat) : ((guarded D).run (s,q) w).2 = w.foldl phase q := by
    induction w generalizing s q with
    | nil => rfl
    | cons a w ih => exact ih (D.step s a) (phase q a)
  have hp := (Bool.and_eq_true_iff.mp h).2
  change (((guarded D).run (D.start,0) (word z)).2 == 1) = true at hp
  rw [hg] at hp
  simp only [word,List.foldl_append,phase_plain,List.foldl_cons,List.foldl_nil,beq_iff_eq] at hp
  have hm : mark z.q (z.l.headD false) = 6 := by
    unfold phase at hp
    split at hp
    · contradiction
    · split at hp
      · rename_i hh; exact hh.2
      · contradiction
  unfold mark at hm
  cases hb : z.l.headD false <;> rw [hb] at hm <;> simp [plain] at hm
  · exact ⟨Fin.ext (by omega),hb⟩
  · omega

/-- Kernel-checkable finite product certificate. A supplied graph is allowed
    to overapproximate reachability, provided every accepting input has an
    accepting output and every transition stays in the graph. -/
theorem never_of_dfa_certificate [BEq S] [LawfulBEq S] (D : WordDFA S)
    (T : List (Nat × (S × Nat) × (S × Nat)))
    (h0 : D.step D.start 0 = D.start)
    (hf : ∀ s, D.final (D.step s 0) = D.final s)
    (hi : (guarded D).accept (word seed))
    (hc : graphCheck (guarded D) T = true)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply never_of_regular_invariant (guarded D).accept _ hi (guarded_safe) (fun _ _ hx hr => graph_closed hc hx hr) m hm
  apply WordDFA.pad
  · simp [guarded,phase,h0]
  · rintro ⟨s,q⟩
    simp [guarded,phase,hf]

#print axioms never_of_dfa_certificate
end BB6.Agent6H1142.Regular
