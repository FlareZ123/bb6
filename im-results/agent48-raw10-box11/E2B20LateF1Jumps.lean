import E2B20LateF1Compressed

namespace BB6.Agent48LateF1
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def jumps : Nat → Word → Nat → COutcome
  | 0,s,t => .reset t s
  | n+1,s,t =>
    match scanC 500 .a [] s with
    | .invalid => .invalid
    | .hole k => .hole (t+k)
    | .reset k r => jumps n r (t+k)

theorem jumps_sound (n : Nat) (s : Word) (t : Nat)
    (hstart : run0 table t ⟨0,[],[]⟩ = some (frame .a [] (decode s))) :
    Means ⟨0,[],[]⟩ (unpack (jumps n s t)) := by
  induction n generalizing s t with
  | zero => exact hstart
  | succ n ih =>
    have hs := scanC_sound 500 .a [] s
    cases he : scanC 500 .a [] s with
    | invalid => simp only [jumps,he,unpack,Means]; trivial
    | hole k =>
      simp only [jumps,he,unpack,Means]
      simp only [he,unpack,Means] at hs
      obtain ⟨z,hz,hq,hl⟩ := hs
      exact ⟨z,join0 hstart hz,hq,hl⟩
    | reset k r =>
      simp only [jumps,he]
      simp only [he,unpack,Means] at hs
      exact ih r (t+k) (join0 hstart hs)

#print axioms jumps_sound
end BB6.Agent48LateF1
