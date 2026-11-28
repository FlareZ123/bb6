import NineteenthFastPrefix

set_option maxHeartbeats 100000000
set_option maxRecDepth 55000

namespace BB6.Agent2NineteenthRoot

open DRegular BB6.DRegularFast BB6.DRegularFastSmall

/-- Exact 9,780-step terminal certificate.  Reuse the checked 16-block
    prefix, then compose three more 512-blocks and a 52-step tail.  This
    avoids the expensive 16-block/1,588-step residual composition that
    repeatedly caused runner shutdown. -/
theorem terminal9780_exact :
    run 9780 seed19 = some ⟨9*t19+10,9,1⟩ := by
  have htail := terminal1588_exact
  rw [run_blockedWith 512 3 52 block19_2 block19_2_canon] at htail
  have hblocks :
      ∃ x, fastRunBlocksWith 512 3 block19_2 = some x ∧
        run 52 x = some ⟨9*t19+10,9,1⟩ := by
    cases hfast : fastRunBlocksWith 512 3 block19_2 with
    | none =>
        simp [hfast] at htail
    | some x =>
        simp [hfast] at htail
        exact ⟨x,hfast,htail⟩
  obtain ⟨x,hfast3,htail52⟩ := hblocks
  have hfast19 : fastRunBlocksWith 512 19 seed19 = some x := by
    rw [show 19 = 16+3 by decide, fastRunBlocksWith_add]
    simp [fast512_16_seed19,hfast3]
  have hlen : 9780 = 512*19+52 := by decide
  rw [hlen, run_blockedWith 512 19 52 seed19 seed19_canon]
  simp [hfast19,htail52]

theorem t19_mod27_exact : t19 % 27 = 12 :=
  t19_mod27

end BB6.Agent2NineteenthRoot
