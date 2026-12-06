import H013CreditBoundary

namespace H013Separator
open Mode

/-- Finite macro replay is executable, but its soundness is proved
against the original source transducer. No native compiler trust. -/
def boundaryReplay : Nat → State → Option (Nat × State)
  | 0,s => some (0,s)
  | m+1,s => do
    let (k,t) ← next s
    let (l,v) ← boundaryReplay m t
    pure (k+l,v)

theorem boundaryReplay_sound (m : Nat) (s t : State) (k : Nat)
    (h : boundaryReplay m s=some (k,t)) : Path k s t := by
  induction m generalizing s t k with
  | zero =>
    simp [boundaryReplay] at h
    obtain ⟨rfl,rfl⟩ := h
    exact .nil _
  | succ m ih =>
    cases e : next s with
    | none => simp [boundaryReplay,e] at h
    | some p =>
      obtain ⟨a,u⟩ := p
      cases f : boundaryReplay m u with
      | none => simp [boundaryReplay,e,f] at h
      | some p =>
        obtain ⟨b,v⟩ := p
        simp [boundaryReplay,e,f] at h
        obtain ⟨rfl,rfl⟩ := h
        exact .cons e (ih u v b f)

/-- All four boundaries are reachable from *some* recognized
stable roots. This does not claim that any are reachable from blank.
In particular, the abstract root invariant cannot by itself exclude
the four frontier shapes. -/

def c0ExampleRoot : State := ⟨A,4::extendedWord [] (1::bitsL [false]),[]⟩
def c0ExampleShape : RecoveryShape := RecoveryShape.stable .c0 [] [false,false]

theorem c0Example_region : CreditRegion c0ExampleRoot :=
  .stable [] [false] (by exact ⟨by decide,by decide,by decide⟩)

theorem c0Example_boundary :
    CreditBoundary (offer (c0ExampleShape.state []) closeWord) := by
  exact .c0 [] [false,false] ⟨by decide,by decide⟩ (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem c0Example_path :
    Path 53 c0ExampleRoot (offer (c0ExampleShape.state []) closeWord) :=
  boundaryReplay_sound 17 _ _ 53 (by decide)

#print axioms c0Example_path
#print axioms c0Example_boundary

def eUnitExampleRoot : State := ⟨A,4::extendedWord [.pass, .double, .double] (1::bitsL [false,false,false]),[]⟩
def eUnitExampleShape : RecoveryShape := RecoveryShape.stable .e [.counter [], .double] [false,true,true,true]

theorem eUnitExample_region : CreditRegion eUnitExampleRoot :=
  .stable [.pass, .double, .double] [false,false,false] (by exact ⟨by decide,by decide,by decide⟩)

theorem eUnitExample_boundary :
    CreditBoundary (offer (eUnitExampleShape.state []) closeWord) := by
  exact .eUnit [.counter [], .double] [false,true,true,true] ⟨by decide,by decide⟩ (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem eUnitExample_path :
    Path 600 eUnitExampleRoot (offer (eUnitExampleShape.state []) closeWord) :=
  boundaryReplay_sound 202 _ _ 600 (by decide)

#print axioms eUnitExample_path
#print axioms eUnitExample_boundary

def dormantUnitExampleRoot : State := ⟨A,4::extendedWord [.double, .pass, .pass, .double] (1::bitsL [false,false,false]),[]⟩
def dormantUnitExampleShape : RecoveryShape := RecoveryShape.dormant [.double] ⟨.one,[true]⟩ [.counter []] [false,true,true,false]

theorem dormantUnitExample_region : CreditRegion dormantUnitExampleRoot :=
  .stable [.double, .pass, .pass, .double] [false,false,false] (by exact ⟨by decide,by decide,by decide⟩)

theorem dormantUnitExample_boundary :
    CreditBoundary (offer (dormantUnitExampleShape.state []) closeWord) := by
  exact .dormantUnit [.double] [.counter []] ⟨.one,[true]⟩ [false,true,true,false] ⟨by decide,by decide,by decide⟩ (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem dormantUnitExample_path :
    Path 466 dormantUnitExampleRoot (offer (dormantUnitExampleShape.state []) closeWord) :=
  boundaryReplay_sound 153 _ _ 466 (by decide)

#print axioms dormantUnitExample_path
#print axioms dormantUnitExample_boundary

def oddDormantExampleRoot : State := ⟨A,4::extendedWord [.pass, .counter [true], .pass, .pass, .double] (1::bitsL [false,false,true]),[]⟩
def oddDormantExampleShape : RecoveryShape := RecoveryShape.dormant [.pass, .counter [false]] ⟨.one,[true]⟩ [.counter []] [false,true,true,false]

theorem oddDormantExample_region : CreditRegion oddDormantExampleRoot :=
  .stable [.pass, .counter [true], .pass, .pass, .double] [false,false,true] (by exact ⟨by decide,by decide,by decide⟩)

theorem oddDormantExample_boundary :
    CreditBoundary (offer (oddDormantExampleShape.state []) closeWord) := by
  exact .oddDormant [.pass, .counter [false]] [.counter []] ⟨.one,[true]⟩ [false,true,true,false] ⟨by decide,by decide,by decide⟩ ⟨1,by decide⟩ (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem oddDormantExample_path :
    Path 362 oddDormantExampleRoot (offer (oddDormantExampleShape.state []) closeWord) :=
  boundaryReplay_sound 120 _ _ 362 (by decide)

#print axioms oddDormantExample_path
#print axioms oddDormantExample_boundary

end H013Separator
