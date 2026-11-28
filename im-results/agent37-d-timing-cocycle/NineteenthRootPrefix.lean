import NineteenthTerminalCertificate
import BlankEighteenthRejoin

set_option maxHeartbeats 100000000
set_option maxRecDepth 55000

namespace BB6.Agent2NineteenthRoot

open CryptidBoundary BB6.BoundaryPadding BB6.Padding

def exception19Time : Nat :=
  BB6.Agent2EighteenthRoot.reentry18Time +
    DRegular.accumulated 9780 seed19

/-- Concatenation law for exact successful DRegular runs and their primitive
    costs.  Keeping this as a reusable theorem lets the source transport be
    composed in bounded blocks instead of one 9,780-deep induction. -/
private theorem accumulated_append (n m : Nat) :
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

/-- Original-source transport for one bounded regular block. -/
private theorem source_transport (n : Nat) (s t : DRegular.L)
    (hc : DRegular.Canon s) (hr : DRegular.run n s = some t) :
    ObsEq
      (CryptidBoundary.run (DRegular.accumulated n s)
        (DRegularSource.sourceSection s))
      (DRegularSource.sourceSection t) :=
  DRegular.transport_obs
    CryptidBoundary.run DRegularSource.sourceSection ObsEq
    (fun c => rfl) CryptidBoundary.run_add
    (fun c => cfgEq_refl (represent c))
    (fun x y z h g => cfgEq_trans h g)
    (fun n x y h => source_congr n h)
    BB6.ERemaining.source_contract n s t hc hr

/-- Compose source transport over n bounded blocks and a final remainder.
    The block evaluator's residue reduction avoids evaluating a huge unary
    parameter directly; each physical-source induction is only B steps. -/
private theorem source_transport_blocked (B n r : Nat) :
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
      simpa using source_transport r s t hs hr
  | succ n ih =>
      intro s t hs hr
      have hlen : B*(n+1)+r = B+(B*n+r) := by omega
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

/-- Lift the exact nineteenth regular segment to the authentic blank root.
    The source proof is deliberately chunked into 152 blocks of 64 sections
    and a 52-section tail, rather than a single 9,780-step transport induction. -/
theorem blank_nineteenth_exception :
    ObsEq (run exception19Time blank)
      (DRegularSource.sourceSection ⟨9*t19+10,9,1⟩) := by
  have hmodel : DRegular.run (64*152+52) seed19 =
      some ⟨9*t19+10,9,1⟩ := by
    simpa only [show 64*152+52 = 9780 by decide] using
      terminal9780_exact
  have hsegment := source_transport_blocked 64 152 52
    seed19 ⟨9*t19+10,9,1⟩ seed19_canon hmodel
  have hsegment' :
      ObsEq
        (CryptidBoundary.run (DRegular.accumulated 9780 seed19)
          (DRegularSource.sourceSection seed19))
        (DRegularSource.sourceSection ⟨9*t19+10,9,1⟩) := by
    simpa only [show 9780 = 64*152+52 by decide] using hsegment
  simpa only [exception19Time] using
    (source_chain
      BB6.Agent2EighteenthRoot.reentry18Time
      (DRegular.accumulated 9780 seed19)
      blank
      (DRegularSource.sourceSection seed19)
      (DRegularSource.sourceSection ⟨9*t19+10,9,1⟩)
      BB6.Agent2EighteenthRoot.blank_eighteenth_reentry
      hsegment')

#print axioms blank_nineteenth_exception

end BB6.Agent2NineteenthRoot
