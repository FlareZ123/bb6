import Lean.Elab.Tactic.Omega
import OriginalRootChain
import DRegularFast

set_option maxHeartbeats 100000000
set_option maxRecDepth 55000

namespace BB6.Agent37DRegularSourceBlocked

open CryptidBoundary BB6.BoundaryPadding BB6.Padding

/-- Concatenation law for exact successful DRegular runs and their primitive
    costs. -/
theorem accumulated_append (n m : Nat) :
    ∀ s t : DRegular.L, DRegular.run n s = some t →
      DRegular.accumulated (n+m) s =
        DRegular.accumulated n s + DRegular.accumulated m t := by
  induction n with
  | zero =>
      intro s t h
      simp [DRegular.run] at h
      cases h
      simp [DRegular.accumulated]
  | succ n ih =>
      intro s t h
      cases hn : DRegular.next s with
      | none =>
          simp [DRegular.run, hn] at h
      | some u =>
          have hu : DRegular.run n u = some t := by
            simpa [DRegular.run, hn] using h
          calc
            DRegular.accumulated ((n+1)+m) s =
                DRegular.duration s + DRegular.accumulated (n+m) u := by
                  rw [show (n+1)+m = (n+m)+1 by omega]
                  simp [DRegular.accumulated, hn]
            _ = DRegular.duration s +
                  (DRegular.accumulated n u + DRegular.accumulated m t) := by
                  rw [ih u t hu]
            _ = DRegular.accumulated (n+1) s +
                  DRegular.accumulated m t := by
                  simp [DRegular.accumulated, hn]
                  rw [← Nat.add_assoc]

/-- Lift a bounded regular-model segment to the original six-state source. -/
theorem source_transport (n : Nat) (s t : DRegular.L)
    (hc : DRegular.Canon s) (hr : DRegular.run n s = some t) :
    ObsEq
      (CryptidBoundary.run (DRegular.accumulated n s)
        (DRegularSource.sourceSection s))
      (DRegularSource.sourceSection t) :=
  DRegular.transport_obs
    CryptidBoundary.run DRegularSource.sourceSection ObsEq
    (fun _ => rfl) CryptidBoundary.run_add
    (fun c => cfgEq_refl (represent c))
    (fun _ _ _ h g => cfgEq_trans h g)
    (fun n _ _ h => source_congr n h)
    BB6.ERemaining.source_contract n s t hc hr

/-- Compose original-source transport over n bounded blocks and a final
    remainder.  The residue-reduced evaluator keeps large unary parameters
    out of the per-block computation; each physical induction is only B steps. -/
theorem source_transport_blocked (B n r : Nat) :
    ∀ s t : DRegular.L, DRegular.Canon s →
      DRegular.run (B*n+r) s = some t →
      ObsEq
        (CryptidBoundary.run
          (DRegular.accumulated (B*n+r) s)
          (DRegularSource.sourceSection s))
        (DRegularSource.sourceSection t) := by
  induction n with
  | zero =>
      intro s t hs hr
      have hr' : DRegular.run r s = some t := by simpa using hr
      simpa using source_transport r s t hs hr'
  | succ n ih =>
      intro s t hs hr
      have hlen : B*(n+1)+r = B+(B*n+r) := by
        rw [Nat.mul_succ]
        omega
      rw [hlen, BB6.DRegularFast.run_add] at hr
      have hblock := BB6.DRegularFast.run_block s B hs
      rw [hblock] at hr
      cases hbase : DRegular.run B (BB6.DRegularFast.baseState s B) with
      | none =>
          simp [hbase] at hr
      | some v =>
          let u := BB6.DRegularShift.shiftNat v
            (8^B * BB6.DRegularFast.liftParam s B)
          have hB : DRegular.run B s = some u := by
            rw [hblock, hbase]
            rfl
          have hrest : DRegular.run (B*n+r) u = some t := by
            simpa [hbase, u] using hr
          have hu : DRegular.Canon u :=
            BB6.DRegularFast.run_canon B s u hs hB
          have hfirst := source_transport B s u hs hB
          have hsecond := ih u t hu hrest
          have hacc := accumulated_append B (B*n+r) s u hB
          rw [hlen, hacc]
          exact source_chain
            (DRegular.accumulated B s)
            (DRegular.accumulated (B*n+r) u)
            (DRegularSource.sourceSection s)
            (DRegularSource.sourceSection u)
            (DRegularSource.sourceSection t)
            hfirst hsecond

#print axioms source_transport_blocked

end BB6.Agent37DRegularSourceBlocked
