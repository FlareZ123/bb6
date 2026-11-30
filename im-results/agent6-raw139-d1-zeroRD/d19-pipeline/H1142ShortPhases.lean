import H1142Phase29

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142

/-- The 45 short boundary phases between the six sweeping excursions reduce
    to six finite, arbitrary-suffix prefix rewrites. -/
theorem short_2_12 (R : List Bool) :
    rightRun 79 ⟨3,0,[],bits "000010010" ++ R⟩ =
    some ⟨12,0,[],bits "000010101" ++ R⟩ := by rfl

theorem short_12_18 (R : List Bool) :
    rightRun 55 ⟨13,3,[],bits "000010" ++ R⟩ =
    some ⟨18,4,[],bits "100001" ++ R⟩ := by rfl

theorem short_18_29 (R : List Bool) :
    rightRun 60 ⟨19,3,[],bits "1000010" ++ R⟩ =
    some ⟨29,3,[],bits "1010101" ++ R⟩ := by rfl

theorem short_29_39 (R : List Bool) :
    rightRun 91 ⟨30,4,[],bits "1000010010" ++ R⟩ =
    some ⟨39,1,[],bits "0001010101" ++ R⟩ := by rfl

theorem short_39_48 (R : List Bool) :
    rightRun 34 ⟨40,4,[],bits "00010" ++ R⟩ =
    some ⟨48,4,[],bits "10101" ++ R⟩ := by rfl

theorem short_48_2 (R : List Bool) :
    rightRun 62 ⟨49,1,[],bits "00010010" ++ R⟩ =
    some ⟨2,3,[],bits "01010101" ++ R⟩ := by with_unfolding_all rfl

theorem seed_to_phase2 (R : List Bool) :
    rightRun 4 ⟨0,2,[],bits "10" ++ R⟩ =
    some ⟨2,3,[],bits "01" ++ R⟩ := by rfl

#print axioms short_2_12
#print axioms short_12_18
#print axioms short_18_29
#print axioms short_29_39
#print axioms short_39_48
#print axioms short_48_2
#print axioms seed_to_phase2
end BB6.Agent6H1142.Interaction
