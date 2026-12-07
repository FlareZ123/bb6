import F224RunCertificate
import F224Clock
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent40F224Runs
open BB6.Agent40F224Clock (WordClock prepend_ones_clock)
open BB6.Agent46Raw131F224 (Bad)

theorem toggle_eq (a : Nat) (g : Bool) :
    BB6.Agent40F224Clock.toggleN a g = toggleN a g := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [BB6.Agent40F224Clock.toggleN,toggleN,ih]

theorem alt_eq (a : Nat) (g : Bool) :
    BB6.Agent40F224Clock.alt a g = alt a g := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [BB6.Agent40F224Clock.alt,alt,toggle_eq,ih]

/-- Every successful unbounded run evaluation is an original clocked
    word step. No finite alphabet or automaton is assumed. -/
theorem eval_clock {w o} (h : Eval w o) :
    ∀ v, o = some v → ∃ g n, WordClock g (runWord w) (runWord v) n := by
  induction h with
  | empty =>
    intro v hv
    cases hv
    exact ⟨_,_,.empty⟩
  | short1 a =>
    intro v hv
    cases hv
    refine ⟨BB6.Agent40F224Clock.toggleN a true,8+2*a,?_⟩
    rw [runWord_blankOut]
    simpa [runWord,alt_eq] using prepend_ones_clock WordClock.short1 a
  | short2 a =>
    intro v hv
    cases hv
    refine ⟨BB6.Agent40F224Clock.toggleN a true,8+2*a,?_⟩
    rw [runWord_blankOut]
    simpa [runWord,alt_eq] using prepend_ones_clock WordClock.short2 a
  | short3 a =>
    intro v hv
    cases hv
    refine ⟨BB6.Agent40F224Clock.toggleN a true,8+2*a,?_⟩
    rw [runWord_blankOut]
    simpa [runWord,alt_eq] using prepend_ones_clock WordClock.short3 a
  | turn1 a b w hb =>
    intro v hv
    cases hv
    obtain ⟨j,rfl⟩ : ∃ j, b=j+2 := ⟨b-2,by omega⟩
    refine ⟨BB6.Agent40F224Clock.toggleN a false,8+2*a,?_⟩
    rw [runWord_turn1Out]
    simpa [runWord,alt_eq,List.replicate_succ,List.append_assoc] using
      prepend_ones_clock (WordClock.turn1 (runWord (j::w))) a
  | turn2 a b w hb =>
    intro v hv
    cases hv
    obtain ⟨j,rfl⟩ : ∃ j, b=j+1 := ⟨b-1,by omega⟩
    refine ⟨BB6.Agent40F224Clock.toggleN a true,6+2*a,?_⟩
    rw [runWord_turn2Out]
    simpa [runWord,alt_eq,List.replicate_succ,List.append_assoc] using
      prepend_ones_clock (WordClock.turn2 (runWord (j::w))) a
  | turn3 a w =>
    intro v hv
    cases hv
    refine ⟨BB6.Agent40F224Clock.toggleN a true,8+2*a,?_⟩
    rw [runWord_append,runWord_blankOut]
    simpa [runWord,alt_eq,List.append_assoc] using
      prepend_ones_clock (WordClock.turn3 (runWord w)) a
  | stop => intro v hv; contradiction
  | scanBad => intro v hv; contradiction
  | @scanGood a w v he ih =>
    intro V hV
    cases hV
    cases v with
    | nil => exact False.elim (eval_nonempty he rfl)
    | cons f v =>
      obtain ⟨g,n,hc⟩ := ih (f::v) rfl
      refine ⟨BB6.Agent40F224Clock.toggleN a false,(n + if g then 10 else 8)+2*a,?_⟩
      rw [runWord_scanOut]
      simpa [runWord,alt_eq,List.append_assoc] using
        prepend_ones_clock (WordClock.block hc) a

theorem clock_not_bad {g R S n} (h : WordClock g R S n) : ¬ Bad R := by
  induction h <;> intro hb <;> cases hb <;> contradiction


/-- A finite run-alphabet certificate closes the original F224 literal
    for every compatible completion of its missing D1 instruction. -/
theorem never_of_run_certificate {d : DFA k} {c : Certificate k} {M}
    (h : Valid d c M) (m : BB6Coverage.Machine)
    (hm : BB6Coverage.compatible BB6.Agent46Raw131F224.table m) :
    BB6Coverage.NeverHalts m := by
  apply BB6.Agent46Raw131F224.never_of_invariant
    (fun R => ∃ w, runWord w = R ∧ Bounded M w ∧ d.accept w) _ _ _ m hm
  · exact ⟨[3],rfl,by simpa using h.alphabet,h.seed⟩
  · rintro R ⟨w,rfl,hw,ha⟩
    obtain ⟨v,he,_,_⟩ := accepted_successor h hw ha
    obtain ⟨g,n,hc⟩ := eval_clock he v rfl
    exact clock_not_bad hc
  · rintro R V n ⟨w,rfl,hw,ha⟩ hm
    obtain ⟨v,he,hv,hav⟩ := accepted_successor h hw ha
    obtain ⟨g,e,hc⟩ := eval_clock he v rfl
    have hh := BB6.Agent40F224Clock.macro_clock_unique hm hc.macro
    exact ⟨v,hh.1.symm,hv,hav⟩

#print axioms never_of_run_certificate

#print axioms eval_clock
#print axioms clock_not_bad
end BB6.Agent40F224Runs
