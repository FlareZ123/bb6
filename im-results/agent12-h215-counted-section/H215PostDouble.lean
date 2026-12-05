import H215NonrepeatExit
namespace H215
attribute [local irreducible] run
set_option maxHeartbeats 1000000

/-- The nonrepeating double exit followed by its first frame/corridor
normalization. A residual cut is exposed, not silently assumed safe. -/
inductive PostDoubleCut (mass : Nat) : Config → Prop
  | section {c : Config} : MarkedOutcome mass c → PostDoubleCut mass c
  | suffix {c : Config} : SuffixOutcome blank mass c → PostDoubleCut mass c
  | frameCut {c : Config} : GeneralFrameCut mass c → PostDoubleCut mass c
  | corridorCut {c : Config} : CorridorCut mass c → PostDoubleCut mass c

theorem generalFrame_weaken {a b : Nat} {c : Config} (h : a≤b)
    (hc : GeneralFrameCut b c) : GeneralFrameCut a c := by
  cases hc with
  | scan l m z hl hm => exact .scan l m z hl (by omega)
  | defect l m v eps hl he hm => exact .defect l m v eps hl he (by omega)

theorem corridorCut_weaken {a b : Nat} {c : Config} (h : a≤b)
    (hc : CorridorCut b c) : CorridorCut a c := by
  cases hc with
  | closed l m z hl hz hm => exact .closed l m z hl hz (by omega)
  | openCut l m v z hl hz hm => exact .openCut l m v z hl hz (by omega)

theorem double_nonrepeat_discharge {mass : Nat} {c : Config}
    (h : DoubleNonrepeatCut mass c) :
    ∃ n e, run n c=some e ∧ PostDoubleCut (mass-3) e := by
  cases h with
  | «section» ho =>
    exact ⟨0,_,by rw [run],.section (markedOutcome_weaken (by omega) ho)⟩
  | frame b u z marker tag hb hz hmk ht hu hm =>
    have hh : marker=0 ∨ marker=1 := by omega
    rcases hh with h0|h1
    · subst marker
      obtain ⟨n,e,hn,hr,ho⟩ := payload_frame_plain b u z tag hb ht hu
      exact ⟨n,e,hr,.suffix (suffixOutcome_weaken (by omega) ho)⟩
    · subst marker
      obtain ⟨n,e,hn,hr,ho⟩ := payload_frame_marked b u z tag hb hz ht hu
      exact ⟨n,e,hr,.frameCut (generalFrame_weaken (by omega) ho)⟩
  | corridor b u v z tag hb hv hz ht hu hm =>
    obtain ⟨n,e,hn,hr,ho⟩ := corridor_initial_reduce b u v z tag hb (by omega) hz ht hu
    exact ⟨n,e,hr,.corridorCut (corridorCut_weaken (by omega) ho)⟩

theorem critical_balanced_even_postdouble (k q rho t a eps : Nat)
    (hrho : rho≤1) (hkr : k+2*rho=2+2*t)
    (hj : 3*q+1≤k) (hq : q=2*a+1+eps)
    (he : eps≤1) (ha : a%2=0) (ha' : 4≤a) :
    ∃ n c mass, 0<n ∧ 32≤mass ∧ run n (pairSection k (3*q+1) rho 1)=some c ∧
      PostDoubleCut mass c := by
  obtain ⟨n,c,mass,hn,hm,hr,ho⟩ :=
    critical_balanced_even_nonrepeat k q rho t a eps hrho hkr hj hq he ha ha'
  obtain ⟨v,e,hr',he'⟩ := double_nonrepeat_discharge ho
  exact ⟨n+v,e,mass-3,by omega,by omega,chain hr hr',he'⟩

#print axioms double_nonrepeat_discharge
#print axioms critical_balanced_even_postdouble
end H215
