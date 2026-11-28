import F421PhysicalSource
import F421PendingResult

namespace F421PendingData
open F421PhysicalLedger F421PhysicalSource F421CreditLedger F421IntervalCertificate
open BB6Coverage.Agent41F421.EpochWords

theorem exactTags : physicalIterate 4 32750 (physical 4 firstTags)=factoredEndpoint := by
  rw [show physical 4 firstTags=initial.map (fun r=>(r.initial,r.credit)) from rfl,exact_endpoint,factored_eq]

theorem factored_count : factoredEndpoint.length=8215 := by rw [←factored_eq]; exact endpoint_count

theorem source_endpoint :
    sIter 32750 (2047,3071,firstPrimary) =
      (2*2^8217-1,3*2^8217-1,⟨2818045,131073⟩::⟨6946811,2883586⟩::F421PhysicalSource.decode 4 0 factoredEndpoint) := by
  have h := firstPhysicalEndpoint factoredEndpoint exactTags
  simpa only [decode_length,factored_count,show 8215+2=8217 by decide] using h

#print axioms exactTags
#print axioms source_endpoint
end F421PendingData

namespace BB6Coverage.Agent41F421.Compressed
open BB6Coverage Agent31Pump Agent50Zipper EpochWords F421PhysicalSource F421PendingData

theorem blankFirstInterval :
    ∀ (m : Machine), compatible table m →
      ∃ n pos, 24+seedBound+32750≤n ∧
        run m n blank = some (embed ⟨3,pos,
          sbody (2*2^8217-1) (3*2^8217-1) 1671166 229374
            (⟨2818045,131073⟩::⟨6946811,2883586⟩::F421PhysicalSource.decode 4 0 factoredEndpoint)
            (sTailFinal firstTail) (spell firstSuffix),[true]⟩) := by
  intro m hm
  simpa only [decode_length,factored_count,show 8215+2=8217 by decide] using
    blankFirstPhysicalEndpoint m hm factoredEndpoint exactTags

#print axioms blankFirstInterval
end BB6Coverage.Agent41F421.Compressed
