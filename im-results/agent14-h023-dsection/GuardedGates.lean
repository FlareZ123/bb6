import GuardedEdges
import H023Counted

namespace H023.Frontier

/-- Forget only the guard, never the successful primitive clock. -/
theorem SafePath.run_exact {c c' : Cfg} {n m t : Nat}
    (path : SafePath c n t c' m) :
    run t c=some c' := by
  induction path with
  | nil => rfl
  | cons ok hs rest ih => simp only [run,hs,Option.bind_some,ih]

theorem safe_gate_entry_core (b k : Nat) :
    SafePath (gate b k) 4 4
      (cfgPatch S (b+1) (cons true (pair false true k zero))) 0 := by
  apply guardedRun_sound
  unfold gate S cfgPatch
  simp only [D]
  rw [patch_blank]
  have he : rep false b (pair false true (k+1) zero) =
      rep false (b+1) (cons true (pair false true k zero)) := by
    rw [←rep_append false b 1]
    rfl
  rw [show b+5=5+b by omega,←rep_append false 5,he]
  rfl

theorem safe_gate_entry (b k : Nat) :
    SafePath (gate b k) (b+2*k+6) 4
      (cfgPatch S (b+1) (cons true (pair false true k zero))) (b+2*k+2) := by
  simpa only [Nat.zero_add,show 4+(b+2*k+2)=b+2*k+6 by omega] using
    (safe_gate_entry_core b k).addDepth (b+2*k+2)

/-- A large gate replays a genuine historical contact with no additional
    frontier growth. This theorem works for every control state and
    arbitrary historical right ray, not just C or D. -/
theorem At.gate_prefix {F t b k u : Nat} {q : Q} {r : Stream}
    (h : At F t (gate b k) (b+2*k+6))
    (hc : FirstContact (b+1) u q r) :
    At F (t+4+(u+1)) ⟨q,pair false true k zero,true,r⟩ (2*k) := by
  have hp := SafePath.join h (safe_gate_entry b k)
  have hr := hc.replay_guarded (pair false true k zero) (2*k)
  rw [show b+1+2*k+1=b+2*k+2 by omega] at hr
  exact SafePath.join hp hr

/-- D1 with a right leading one finishes at a root two cells deeper,
    regardless of the right tail. -/
theorem safe_finish (k : Nat) (r : Stream) :
    SafePath (D (pair false true k zero) true (cons true r)) (2*k+2)
      (4*k+4) (root (pair true false (k+1) (cons true r))) 0 := by
  have hp := safe_sweepLeft k 2 zero r
  have hh := safe_d11 zero (pair false true k r) false false 0
  simp only [zero_cons,Nat.zero_add,Bool.not_false] at hh
  have hp' : SafePath (D (pair false true k zero) true (cons true r))
      (2*k+2) (4*k) (D zero true (cons true (pair false true k r))) 2 := by
    simpa only [show 2+2*k=2*k+2 by omega] using hp
  simpa only [root,pair_slide,pair_succ] using SafePath.join hp' hh

theorem At.finish {F t k : Nat} {r : Stream}
    (h : At F t (D (pair false true k zero) true (cons true r)) (2*k)) :
    RootAt (F+2) (t+(4*k+4)) (pair true false (k+1) (cons true r)) := by
  exact SafePath.join (h.addDepth 2) (safe_finish k r)

/-- The newly created D contact at the final left cell of a finish
    carries a genuine chronological witness, not a simulator guess. -/
theorem At.finish_D {F t k : Nat} {r : Stream}
    (h : At F t (D (pair false true k zero) true (cons true r)) (2*k)) :
    FirstContact (F+1) (t+4*k+3) .D
      (pair true false (k+1) (cons true r)) := by
  have hp := safe_sweepLeft k 1 zero r
  have hp' : SafePath (D (pair false true k zero) true (cons true r))
      (2*k+1) (4*k) (D zero true (cons true (pair false true k r))) 1 := by
    simpa only [show 1+2*k=2*k+1 by omega] using hp
  have hh : SafePath (D zero true (cons true (pair false true k r))) 1 3
      ⟨.C,zero,false,cons false (cons true (pair false true k r))⟩ 0 := by
    apply guardedRun_sound
    rfl
  refine ⟨⟨.C,zero,false,cons false (cons true (pair false true k r))⟩,?_,rfl,?_⟩
  · exact SafePath.join (SafePath.join (h.addDepth 1) hp') hh
  · simp only [step,left,zero_hd,zero_tl,pair_succ,pair_slide]

/-- Compose a large gate and D/T historical contact into the new root
    and its newly born D label. The right-ray form is arbitrary. -/
theorem At.gate_finish {F t b k u : Nat} {r : Stream}
    (h : At F t (gate b k) (b+2*k+6))
    (hc : FirstContact (b+1) u .D (cons true r)) :
    RootAt (F+2) (t+4+(u+1)+(4*k+4))
        (pair true false (k+1) (cons true r)) ∧
    FirstContact (F+1) (t+4+(u+1)+4*k+3) .D
        (pair true false (k+1) (cons true r)) := by
  have hp := h.gate_prefix hc
  exact ⟨hp.finish,hp.finish_D⟩

/-- A C contact's complete transfer back to the odd counter. -/
theorem safe_contact_C (j : Nat) (r : Stream) :
    SafePath (⟨.C,pair false true (j+2) zero,true,cons false r⟩ : Cfg)
      (2*j+4) 9 (D (alt j) false (pair true false 2 r)) (2*j+1) := by
  have hp : SafePath (⟨.C,pair false true (j+2) zero,true,cons false r⟩ : Cfg)
      3 9 (D (alt j) false (pair true false 2 r)) 0 := by
    apply guardedRun_sound
    simp [guardedRun,step,left,right,D,alt,pair_succ,pair_slide,leftward,nextDepth]
  simpa only [Nat.zero_add,show 3+(2*j+1)=2*j+4 by omega] using hp.addDepth (2*j+1)

/-- An E1 contact's complete transfer, uniform in the right tail. -/
theorem safe_contact_E (j : Nat) (r : Stream) :
    SafePath (E (cons true (pair false true (j+1) zero)) (cons true (cons true r)))
      (2*j+2) 5 (D (alt j) false (pair true false 1 (cons true r))) (2*j+1) := by
  have hp : SafePath (E (cons true (pair false true (j+1) zero)) (cons true (cons true r)))
      1 5 (D (alt j) false (pair true false 1 (cons true r))) 0 := by
    apply guardedRun_sound
    simp [guardedRun,step,left,right,D,E,alt,pair_succ,pair_slide,leftward,nextDepth]
  simpa only [Nat.zero_add,show 1+(2*j+1)=2*j+2 by omega] using hp.addDepth (2*j+1)

theorem At.gate_C {F t b j u : Nat} {r : Stream}
    (h : At F t (gate b (j+2)) (b+2*(j+2)+6))
    (hc : FirstContact (b+1) u .C (cons false r)) :
    At F (t+4+(u+1)+9) (D (alt j) false (pair true false 2 r)) (2*j+1) := by
  have hp := h.gate_prefix hc
  rw [show 2*(j+2)=2*j+4 by omega] at hp
  exact SafePath.join hp (safe_contact_C j r)

theorem At.gate_E {F t b j u : Nat} {r : Stream}
    (h : At F t (gate b (j+1)) (b+2*(j+1)+6))
    (hc : FirstContact (b+1) u .E (cons true (cons true r))) :
    At F (t+4+(u+1)+5) (D (alt j) false (pair true false 1 (cons true r))) (2*j+1) := by
  have hp := h.gate_prefix hc
  rw [show 2*(j+1)=2*j+2 by omega] at hp
  exact SafePath.join hp (safe_contact_E j r)

/-- The first failed query is one after the historical B arrival.
    No unproved assertion about the actual orbit is required. -/
theorem At.gate_B {F t b k u : Nat} {r : Stream}
    (h : At F t (gate b k) (b+2*k+6))
    (hc : FirstContact (b+1) u .B r) :
    (run (t+4+(u+1)) S).isSome=true ∧ run (t+4+(u+1)+1) S=none := by
  have hp := (h.gate_prefix hc).run_exact
  constructor
  · rw [hp]; rfl
  · rw [run_add,hp]; rfl

/-- The actual S configuration occurs 15 successful moves after seed. -/
theorem seed_S : run 15 H023.seed=some S := by
  rfl

theorem S_halt_selected {n : Nat}
    (h : (run n S).isSome=true ∧ run (n+1) S=none) :
    BB6Coverage.HaltsAfter H023.Source.selected (6+15+n) := by
  rw [show 6+15+n=6+(15+n) by omega,H023.Source.sel_halt]
  unfold H023.Source.SeedHaltsAfter
  rw [run_add,seed_S,show 15+n+1=15+(n+1) by omega,run_add,seed_S]
  exact h

theorem At.gate_B_selected {F t b k u : Nat} {r : Stream}
    (h : At F t (gate b k) (b+2*k+6))
    (hc : FirstContact (b+1) u .B r) :
    BB6Coverage.HaltsAfter H023.Source.selected (6+15+t+4+u+1) := by
  have hh := S_halt_selected (h.gate_B hc)
  simpa only [show 6+15+(t+4+(u+1))=6+15+t+4+u+1 by omega] using hh

#print axioms At.gate_finish
#print axioms At.gate_C
#print axioms At.gate_E
#print axioms At.gate_B_selected
end H023.Frontier
