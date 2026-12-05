import PairedGapRank
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

/-- Arbitrary finite right-word scan, by iteration of the now unconditional
    one-symbol scan rules. The rank bound is additive in input length. -/
theorem rankScan_all (v : Variant) (P : List Bool) (q : Q) (U : List Bool)
    (hs : ExitShape q U) :
    RankScan v q U P (defectRank U+P.length) := by
  induction P generalizing q U with
  | nil =>
    exact rankScan_exact v q U [] 0 q U (by intro R; rfl) hs _ (Nat.le_refl _)
  | cons b P ih =>
    have oracle : RankOracle v (defectRank U+1) := fun W _ => rankExit_all v W
    have h : RankScan v q U [b] (defectRank U+1) := by
      cases b with
      | false => exact rankScan_0 v _ oracle q U hs (by omega)
      | true => exact rankScan_1 v _ oracle q U hs (by omega)
    apply rankScan_cat h P
    intro p Z hz hb
    exact rankScan_mono (ih p Z hz) (by simp; omega)

/-- Full finite launch and scan: any B excursion followed by any finite
    right prefix either halts or finishes with the same opaque exterior. -/
theorem rankExit_scan_all (v : Variant) (W P : List Bool) :
    (∃ n, ∀ R, run v n (lc B W (P++R))=none) ∨
    (∃ n p U, (∀ R, run v n (lc B W (P++R))=some (rc p U R)) ∧
        ExitShape p U ∧ defectRank U≤defectRank W+P.length) := by
  rcases rankExit_all v W with ⟨n,hn⟩ | ⟨n,p,U,hn,hs,hr⟩
  · exact Or.inl ⟨n,fun R => hn _⟩
  · rcases rankScan_all v P p U hs with ⟨m,hm⟩ | ⟨m,q,Z,hm,hz,hb⟩
    · exact Or.inl ⟨n+m,fun R => chain_none v (hn _) (hm R)⟩
    · exact Or.inr ⟨n+m,q,Z,fun R => chain v (hn _) (hm R),hz,by omega⟩

#print axioms rankScan_all
#print axioms rankExit_scan_all
end BB6.Agent43.PairedGapSweep
