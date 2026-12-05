import GapExtendedOrbit

namespace BB6Coverage.Agent46GapExt
open BB6Coverage Agent31Pump Agent50Zipper

/-- All twelve entries of the literal table are fixed, including F1 halt. -/
def machine (v : Variant) : Machine := fun s => (table v s).getD none

theorem table_full (v : Variant) (s : Slot) :
    table v s = some (machine v s) := by
  rcases s with ⟨q,b⟩
  rfl

theorem table_compatible (v : Variant) : compatible (table v) (machine v) := by
  intro s t h
  rw [table_full] at h
  exact Option.some.inj h

/-- Full-table zipper semantics, including the failing step rather than
    only successful partial-machine traces. -/
theorem full_step (v : Variant) (z : Z) :
    (Agent50Zipper.step (table v) z).map embed =
      rawStep (machine v) (embed z) := by
  unfold Agent50Zipper.step
  rw [table_full,rawStep,read_embed]
  cases h : machine v (z.q,z.l.headD false) with
  | none => rfl
  | some mv => simp [embed_move]

theorem full_run (v : Variant) (n : Nat) (z : Z) :
    (zrun (table v) n z).map embed =
      run (machine v) n (embed z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [show n+1=1+n by omega,run_append]
    rw [show 1+n=n+1 by omega]
    change (zrun (table v) (n+1) z).map embed =
      (rawStep (machine v) (embed z)).bind (run (machine v) n)
    rw [← full_step]
    cases hs : Agent50Zipper.step (table v) z with
    | none => simp [zrun,hs]
    | some t =>
      simp only [zrun,hs,Option.bind_some,Option.map_some]
      exact ih t

theorem root_status (v : Variant) (n : Nat) :
    (run0 (table v) n ⟨0,[],[]⟩).isSome =
      (run (machine v) n blank).isSome := by
  have hp := run_project (table v) n Agent31Pump.start
  have hr := full_run v n Agent31Pump.start
  rw [start_embed] at hr
  change (zrun (table v) n Agent31Pump.start).map project =
    run0 (table v) n ⟨0,[],[]⟩ at hp
  rw [← hp,← hr]
  cases zrun (table v) n Agent31Pump.start <;> rfl

theorem root_live_raw (v : Variant) (k n : Nat) (G : List Nat)
    (h : iterate v k [2,0,2] = .live n G) :
    (run (machine v) (32+n) blank).isSome = true := by
  obtain ⟨z,hz,_⟩ := root_iterate_live v k n G h
  rw [← root_status,hz]
  rfl

theorem root_halt_raw (v : Variant) (k n : Nat)
    (h : iterate v k [2,0,2] = .halted n) :
    HaltsAfter (machine v) (32+n) := by
  obtain ⟨hs,hn⟩ := root_iterate_halt v k n h
  constructor
  · rw [← root_status]
    exact hs
  · have hh : (run (machine v) (32+n+1) blank).isSome = false := by
      rw [← root_status,hn]; rfl
    cases he : run (machine v) (32+n+1) blank with
    | none => rfl
    | some c => simp [he] at hh

/-- Exact, unbounded equivalence: an invariant proving the counted root
    orbit live at every finite return count is enough for the repository's
    original raw-machine nonhalting predicate, and is also necessary. -/
theorem never_iff (v : Variant) :
    NeverHalts (machine v) ↔ ∀ k, ∃ n G, iterate v k [2,0,2] = .live n G := by
  constructor
  · intro hn k
    cases h : iterate v k [2,0,2] with
    | live n G => exact ⟨n,G,rfl⟩
    | halted n =>
      have hh := root_halt_raw v k n h
      have hl := hn (32+n+1)
      rw [hh.2] at hl
      contradiction
  · intro h n
    obtain ⟨t,G,ht⟩ := h n
    have hl := root_live_raw v n t G ht
    have hb := (iterate_live_bound v n t [2,0,2] G ht).1
    cases he : run (machine v) n blank with
    | some c => rfl
    | none =>
      have hn := run_none_add (machine v) blank n (32+t-n) he
      rw [show n+(32+t-n)=32+t by omega] at hn
      rw [hn] at hl
      contradiction

/-- Halting time equivalence, not just preservation of successful prefixes.
    The primitive move count is 32 plus the exact canonical count. -/
theorem halt_iff (v : Variant) (n : Nat) :
    HaltsAfter (machine v) n ↔
      ∃ k t, n=32+t ∧ iterate v k [2,0,2] = .halted t := by
  constructor
  · intro h
    cases hi : iterate v (n+1) [2,0,2] with
    | halted t =>
      have hh := root_halt_raw v (n+1) t hi
      exact ⟨n+1,t,halting_time_unique (machine v) n (32+t) h hh,hi⟩
    | live t G =>
      have hl := root_live_raw v (n+1) t G hi
      have hb := (iterate_live_bound v (n+1) t [2,0,2] G hi).1
      have hn := run_none_add (machine v) blank (n+1) (32+t-(n+1)) h.2
      rw [show n+1+(32+t-(n+1))=32+t by omega] at hn
      rw [hn] at hl
      contradiction
  · rintro ⟨k,t,rfl,h⟩
    exact root_halt_raw v k t h

/-- If an authentic blank halt occurs, its primitive score is bounded by
    the final canonical span, without a bound on the number of returns. -/
theorem raw_halt_span_bound (v : Variant) (n : Nat)
    (h : HaltsAfter (machine v) n) :
    ∃ j u H c, iterate v j [2,0,2] = .live u H ∧
      canonical v H = .halted c ∧ n=32+u+c ∧
      6*(n+1)+614 ≤ potential (span H+3) := by
  obtain ⟨k,t,hn,ht⟩ := (halt_iff v n).1 h
  obtain ⟨j,u,H,c,_,hu,hc,he,hp⟩ := halted_clock_bound v k t [2,0,2] ht
  rw [root_potential] at hp
  exact ⟨j,u,H,c,hu,hc,by omega,by omega⟩

/-- A sufficient weighted-BB obligation, needing only a span fence on
    authentic halts, not a proof of nonhalting. -/
theorem bounded_halt_span_score (v : Variant) (B s : Nat)
    (hB : potential (s+3) ≤ 6*B+614)
    (hspan : ∀ j u H c, iterate v j [2,0,2] = .live u H →
      canonical v H = .halted c → span H ≤ s) :
    DecidedBelow B (machine v) := by
  classical
  by_cases hn : NeverHalts (machine v)
  · exact Or.inl hn
  · right
    have h : ∃ t, (run (machine v) t blank).isSome = false := by
      unfold NeverHalts at hn
      obtain ⟨t,ht⟩ := Classical.not_forall.mp hn
      exact ⟨t,by cases h : run (machine v) t blank <;> simp_all⟩
    -- Minimal undefined query, established by induction on a failing prefix.
    have ex : ∀ t, (run (machine v) t blank).isSome = false → ∃ n, HaltsAfter (machine v) n := by
      intro t
      induction t with
      | zero => simp [run]
      | succ t ih =>
        intro hf
        cases ht : run (machine v) t blank with
        | none => exact ih (by rw [ht]; rfl)
        | some z =>
          refine ⟨t,?_,?_⟩
          · rw [ht]; rfl
          · cases he : run (machine v) (t+1) blank with
            | none => rfl
            | some z => simp [he] at hf
    obtain ⟨t,ht⟩ := h
    obtain ⟨n,hh⟩ := ex t ht
    obtain ⟨j,u,H,c,hu,hc,_,hb⟩ := raw_halt_span_bound v n hh
    have hs := hspan j u H c hu hc
    have hm := potential_mono (r:=span H+3) (s:=s+3) (by omega)
    exact ⟨n,by omega,hh⟩

#print axioms full_run
#print axioms root_status
#print axioms never_iff
#print axioms halt_iff
#print axioms raw_halt_span_bound
#print axioms bounded_halt_span_score
end BB6Coverage.Agent46GapExt
