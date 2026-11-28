import SweepPumping
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace BB6.Agent24Raw45D2DLGrowth
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- Four one-hole variants of the B1=0LD, C1=0LE Raw45 parent.
    Variants 0,1,2 have homogeneous sweeps; variant 3 alternates 0 and 1. -/
def table (v : Fin 4) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => if v=0 then some (some ⟨false,true,4⟩)
              else if v=2 then some (some ⟨true,true,0⟩) else some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,1⟩)
  | 4,false => if v=2 then none else if v=3 then some (some ⟨true,false,5⟩)
               else some (some ⟨true,true,5⟩)
  | 4,true => if v=2 then some (some ⟨true,false,5⟩)
              else if v=3 then some (some ⟨true,false,2⟩) else some (some ⟨true,false,4⟩)
  | 5,false => if v=2 ∨ v=3 then some (some ⟨true,true,0⟩) else none
  | 5,true => if v=2 then some (some ⟨true,false,4⟩)
              else if v=3 then none else some (some ⟨true,true,0⟩)
  | _,_ => none

def P : List Bool := [true,true]
def H : List Bool := [true,false]
def edge (v : Fin 4) : Fin 6 := if v=2 then 5 else 4
def packetCost (v : Fin 4) : Nat := if v=0 then 4 else 2

private theorem commonTurn (v : Fin 4) (L : List Bool) :
    run0 (table v) 9 ⟨0,[false]++L,[]⟩ = some ⟨2,[true,true,true,true]++L,[]⟩ := by rfl

private theorem cStart (v : Fin 4) (hv : v≠3) (L R : List Bool) :
    run0 (table v) 2 ⟨2,P++L,R⟩ = some ⟨edge v,L,H++R⟩ := by
  have hc : v=0 ∨ v=1 ∨ v=2 := by omega
  rcases hc with rfl|rfl|rfl <;> rfl
private theorem ePair (v : Fin 4) (hv : v≠3) (L R : List Bool) :
    run0 (table v) 2 ⟨edge v,P++L,R⟩ = some ⟨edge v,L,P++R⟩ := by
  have hc : v=0 ∨ v=1 ∨ v=2 := by omega
  rcases hc with rfl|rfl|rfl <;> rfl
private theorem rightStart (v : Fin 4) (hv : v≠3) (R : List Bool) :
    run0 (table v) 2 ⟨edge v,[],P++R⟩ = some ⟨0,[true]++P,R⟩ := by
  have hc : v=0 ∨ v=1 ∨ v=2 := by omega
  rcases hc with rfl|rfl|rfl <;> rfl
private theorem rightPair (v : Fin 4) (hv : v≠3) (L R : List Bool) :
    run0 (table v) (packetCost v) ⟨0,[true]++L,P++R⟩ =
      some ⟨0,[true]++P++L,R⟩ := by
  have hc : v=0 ∨ v=1 ∨ v=2 := by omega
  rcases hc with rfl|rfl|rfl <;> rfl
private theorem rightFinish (v : Fin 4) (hv : v≠3) (L : List Bool) :
    run0 (table v) (packetCost v) ⟨0,[true]++L,H⟩ =
      some ⟨0,[false]++P++L,[]⟩ := by
  have hc : v=0 ∨ v=1 ∨ v=2 := by omega
  rcases hc with rfl|rfl|rfl <;> rfl

def phase (n : Nat) : Z0 := ⟨2,rep P (2*n+2),[]⟩

theorem entry (v : Fin 4) : run0 (table v) 9 ⟨0,[],[]⟩ = some (phase 0) := by rfl

theorem growth (v : Fin 4) (hv : v≠3) (n : Nat) :
    run0 (table v) (if v=0 then 12*n+19 else 8*n+17) (phase n) = some (phase (n+1)) := by
  have h1 : run0 (table v) 2 (phase n) = some ⟨edge v,rep P (2*n+1),H⟩ := cStart v hv _ []
  have h2 : run0 (table v) (2*(2*n+1)) ⟨edge v,rep P (2*n+1),H⟩ =
      some ⟨edge v,[],rep P (2*n+1)++H⟩ := by
    simpa only [List.append_nil,List.nil_append] using
      sweepL (table v) (edge v) [] [] P P 2 (ePair v hv) (2*n+1) [] H
  have h3 : run0 (table v) 2 ⟨edge v,[],rep P (2*n+1)++H⟩ =
      some ⟨0,[true]++P,rep P (2*n)++H⟩ := by
    simpa only [rep,List.append_assoc] using rightStart v hv (rep P (2*n)++H)
  have h4 : run0 (table v) (packetCost v*(2*n)) ⟨0,[true]++P,rep P (2*n)++H⟩ =
      some ⟨0,[true]++rep P (2*n)++P,H⟩ := by
    simpa only [List.nil_append] using
      sweepR (table v) 0 [true] [] P P (packetCost v) (rightPair v hv) (2*n) P H
  have h5 : run0 (table v) (packetCost v) ⟨0,[true]++rep P (2*n)++P,H⟩ =
      some ⟨0,[false]++P++(rep P (2*n)++P),[]⟩ := by
    simpa only [List.append_assoc] using rightFinish v hv (rep P (2*n)++P)
  have h6 : run0 (table v) 9 ⟨0,[false]++P++(rep P (2*n)++P),[]⟩ =
      some (phase (n+1)) := by
    have hs : [true,true,true,true]++(P++(rep P (2*n)++P)) = rep P (2*(n+1)+2) := by
      rw [rep_snoc P (2*n),show 2*(n+1)+2=2*n+4 by omega]
      simp only [rep,P,List.append_assoc,List.cons_append,List.nil_append]
    simpa only [phase,hs,List.append_assoc] using commonTurn v (P++(rep P (2*n)++P))
  have Hrun := join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6
  have ht : 2+2*(2*n+1)+2+packetCost v*(2*n)+packetCost v+9=
      (if v=0 then 12*n+19 else 8*n+17) := by
    by_cases hv0 : v=0 <;> simp [packetCost,hv0] <;> omega
  simpa only [ht] using Hrun

theorem never (v : Fin 4) (hv : v≠3) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) phase 9 (fun n => if v=0 then 12*n+19 else 8*n+17)
    (entry v) (fun n => by split <;> omega) (growth v hv) m hm

-- Variant 3: the C/E alternating left sweep and F/A alternating right sweep.
def phaseAlt (n : Nat) : Z0 := ⟨2,rep P (3*n+4)++[true],[]⟩
private theorem cPairAlt (L R : List Bool) :
    run0 (table 3) 2 ⟨2,P++L,R⟩ = some ⟨2,L,H++R⟩ := by rfl
private theorem altTurn (R : List Bool) :
    run0 (table 3) 2 ⟨2,[true],R⟩ = some ⟨5,[],H++R⟩ := by rfl
private theorem altStart (R : List Bool) :
    run0 (table 3) 2 ⟨5,[],H++R⟩ = some ⟨5,[false]++P,R⟩ := by rfl
private theorem fPair (L R : List Bool) :
    run0 (table 3) 2 ⟨5,[false]++L,H++R⟩ = some ⟨5,[false]++P++L,R⟩ := by rfl
private theorem fFinish (L : List Bool) :
    run0 (table 3) 1 ⟨5,[false]++L,[]⟩ = some ⟨0,[false,true]++L,[]⟩ := by rfl

theorem entryAlt : run0 (table 3) 34 ⟨0,[],[]⟩ = some (phaseAlt 0) := by rfl

theorem growthAlt (n : Nat) :
    run0 (table 3) (12*n+30) (phaseAlt n) = some (phaseAlt (n+1)) := by
  let k := 3*n+4
  have h1 : run0 (table 3) (2*k) (phaseAlt n) = some ⟨2,[true],rep H k⟩ := by
    simpa only [phaseAlt,k,List.nil_append,List.append_nil] using
      sweepL (table 3) 2 [] [] P H 2 cPairAlt k [true] []
  have h2 : run0 (table 3) 2 ⟨2,[true],rep H k⟩ = some ⟨5,[],H++rep H k⟩ := altTurn _
  have h3 : run0 (table 3) 2 ⟨5,[],H++rep H k⟩ = some ⟨5,[false]++P,rep H k⟩ := altStart _
  have h4 : run0 (table 3) (2*k) ⟨5,[false]++P,rep H k⟩ =
      some ⟨5,[false]++rep P k++P,[]⟩ := by
    simpa only [List.nil_append,List.append_nil] using
      sweepR (table 3) 5 [false] [] H P 2 fPair k P []
  have h5 : run0 (table 3) 1 ⟨5,[false]++rep P k++P,[]⟩ =
      some ⟨0,[false,true]++(rep P k++P),[]⟩ := by
    simpa only [List.append_assoc] using fFinish (rep P k++P)
  have h6 : run0 (table 3) 9 ⟨0,[false,true]++(rep P k++P),[]⟩ =
      some (phaseAlt (n+1)) := by
    have hc : [true]++rep P k = rep P k++[true] := by
      simpa only [P,List.cons_append,List.nil_append] using rotate true [true] k
    have hs : [true,true,true,true]++([true]++(rep P k++P)) =
        rep P (3*(n+1)+4)++[true] := by
      rw [rep_snoc P k,show 3*(n+1)+4=k+3 by omega]
      have hc' : [true]++(P++rep P k) = P++(rep P k++[true]) := by
        simpa only [P,List.append_assoc,List.cons_append,List.nil_append] using
          congrArg (fun l : List Bool => P++l) hc
      rw [hc']
      simp only [rep,P,List.append_assoc,List.cons_append,List.nil_append]
    have ht := commonTurn 3 ([true]++(rep P k++P))
    rw [hs] at ht
    exact ht
  have Hrun := join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6
  have ht : 2*k+2+2+2*k+1+9=12*n+30 := by dsimp [k]; omega
  simpa only [ht] using Hrun

theorem neverAlt (m : Machine) (hm : compatible (table 3) m) : NeverHalts m :=
  never_of_growth (table 3) phaseAlt 34 (fun n => 12*n+30) entryAlt
    (fun n => by omega) growthAlt m hm

#print axioms growth
#print axioms growthAlt
#print axioms never
#print axioms neverAlt
end BB6.Agent24Raw45D2DLGrowth
