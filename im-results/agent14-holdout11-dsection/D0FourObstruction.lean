import D0CertifiedReplay
namespace BB6.Agent14Holdout11
set_option maxRecDepth 30000
set_option maxHeartbeats 0

/-- A prepared tape with all positive one-runs divisible by four and
    all internal zero-gaps of length two. Not claimed blank-reachable. -/
def fourObstruction : Nat :=
  pre 20 (4*pre 8 (4*pre 12 (4*pre 12 (4*pre 4 0))))

theorem fourObstruction_data : fourObstruction = 17582000165471911935 := by decide

theorem fourObstruction_live_exact :
    nrun 11096 (d0 0 (pre 5 (4*fourObstruction))) =
      some (⟨2,4172109499233263256018397291048371,15⟩ : N) := by
  have hs : d0 0 (pre 5 (4*fourObstruction)) = (⟨3,0,4500992042360809455422⟩ : N) := by decide
  have h1 : nrun 1000 (⟨3,0,4500992042360809455422⟩ : N) = some (⟨1,7067828874649,16170028863⟩ : N) := by decide
  have h2 : nrun 1000 (⟨1,7067828874649,16170028863⟩ : N) = some (⟨5,107846511,16955517221994302⟩ : N) := by decide
  have h3 : nrun 1000 (⟨5,107846511,16955517221994302⟩ : N) = some (⟨1,1725544045,16955517272313841⟩ : N) := by decide
  have h4 : nrun 1000 (⟨1,1725544045,16955517272313841⟩ : N) = some (⟨5,1644,284522360989586141691855⟩ : N) := by decide
  have h5 : nrun 1000 (⟨5,1644,284522360989586141691855⟩ : N) = some (⟨0,1852788810922440303,1038588319⟩ : N) := by decide
  have h6 : nrun 1000 (⟨0,1852788810922440303,1038588319⟩ : N) = some (⟨4,215707062,1141940039452737535608⟩ : N) := by decide
  have h7 : nrun 1000 (⟨4,215707062,1141940039452737535608⟩ : N) = some (⟨0,55217413083,71371351441188841465⟩ : N) := by decide
  have h8 : nrun 1000 (⟨0,55217413083,71371351441188841465⟩ : N) = some (⟨3,3,78473630799674506619460540932070⟩ : N) := by decide
  have h9 : nrun 1000 (⟨3,3,78473630799674506619460540932070⟩ : N) = some (⟨3,0,1255578092794792213971758357651071⟩ : N) := by decide
  have h10 : nrun 1000 (⟨3,0,1255578092794792213971758357651071⟩ : N) = some (⟨0,3,1257360813579107341779745869129624⟩ : N) := by decide
  have h11 : nrun 1000 (⟨0,3,1257360813579107341779745869129624⟩ : N) = some (⟨3,62169276166457880378043611,1040064486⟩ : N) := by decide
  have h12 : nrun 96 (⟨3,62169276166457880378043611,1040064486⟩ : N) = some (⟨2,4172109499233263256018397291048371,15⟩ : N) := by decide
  rw [hs, show (11096 : Nat) = 1000+(1000+(1000+(1000+(1000+(1000+(1000+(1000+(1000+(1000+(1000+(96))))))))))) by decide,
      nrun_add, h1, Option.bind_some,
      nrun_add, h2, Option.bind_some,
      nrun_add, h3, Option.bind_some,
      nrun_add, h4, Option.bind_some,
      nrun_add, h5, Option.bind_some,
      nrun_add, h6, Option.bind_some,
      nrun_add, h7, Option.bind_some,
      nrun_add, h8, Option.bind_some,
      nrun_add, h9, Option.bind_some,
      nrun_add, h10, Option.bind_some,
      nrun_add, h11, Option.bind_some, h12]

theorem fourObstruction_halts :
    nrun 11097 (d0 0 (pre 5 (4*fourObstruction))) = none := by
  rw [show (11097 : Nat) = 11096+1 by decide, nrun_add,
      fourObstruction_live_exact, Option.bind_some]
  decide

theorem fourObstruction_live_before :
    nrun 11096 (d0 0 (pre 5 (4*fourObstruction))) ≠ none := by
  rw [fourObstruction_live_exact]
  simp

#print axioms fourObstruction_halts
#print axioms fourObstruction_live_before
end BB6.Agent14Holdout11
