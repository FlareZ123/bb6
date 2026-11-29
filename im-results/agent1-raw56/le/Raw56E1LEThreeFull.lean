import Raw56E1LEFourFull
import Raw56LE0RFFull

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent11Raw56.E1LE
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial
open BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot BB6.Agent31FourHoleRoster
open BB6.Agent1Raw56E1LE

/-- The exact E0=0RF sibling of the E1=0LE parent. -/
def one0RF : PartialMachine := refine p (4,false) (some ⟨false,true,5⟩)
def remaining3 := remaining4.filter (fun e => !sameTable e.2 one0RF)

theorem count3 : remaining3.length = 3 := by decide

theorem eq0RF : BB6.Agent4Raw56.LE0RF.p = one0RF :=
  sameTable_sound (by decide)

/-- The three remaining literal E0 children are exactly 0LA, 1RC, and 1RF. -/
def one0LA : PartialMachine := refine p (4,false) (some ⟨false,false,0⟩)
def one1RC : PartialMachine := refine p (4,false) (some ⟨true,true,2⟩)
def one1RF : PartialMachine := refine p (4,false) (some ⟨true,true,5⟩)

theorem remaining3_tables_perm :
    List.Perm (remaining3.map (fun e => e.2)) [one0LA,one1RC,one1RF] := by
  apply List.Perm.of_eq
  apply List.ext_getElem
  · simp only [List.length_map, count3, List.length_cons, List.length_nil]
  · intro i hi hj
    have hh : i < 3 := by simpa only [List.length_map,count3] using hi
    have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hc with rfl|rfl|rfl
    · apply sameTable_sound
      exact (show sameTable ((remaining3.map (fun e => e.2))[0]'(by simp only [List.length_map,count3]; decide)) one0LA = true by decide)
    · apply sameTable_sound
      exact (show sameTable ((remaining3.map (fun e => e.2))[1]'(by simp only [List.length_map,count3]; decide)) one1RC = true by decide)
    · apply sameTable_sound
      exact (show sameTable ((remaining3.map (fun e => e.2))[2]'(by simp only [List.length_map,count3]; decide)) one1RF = true by decide)

/-- Consume the complete 0RF child Cover, leaving three exact E0 siblings. -/
theorem sound3_closed : ∀ m, TNFQuotientCompatible p m →
    WeightedBound 40000 m ∨ ∃ e ∈ remaining3, TNFQuotientCompatible e.2 m := by
  intro m hm
  rcases sound4_closed m hm with hb | ⟨e,he,hq⟩
  · exact Or.inl hb
  · by_cases hmatch : sameTable e.2 one0RF = true
    · have heq : e.2 = one0RF := sameTable_sound hmatch
      have hq0RF : TNFQuotientCompatible BB6.Agent4Raw56.LE0RF.p m := by
        rw [eq0RF]
        exact heq ▸ hq
      have hb := BB6.Agent4Raw56.LE0RF.all_quotient m hq0RF
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    · exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hmatch]⟩,hq⟩

#print axioms count3
#print axioms remaining3_tables_perm
#print axioms eq0RF
#print axioms BB6.Agent4Raw56.LE0RF.all_quotient
#print axioms BB6.Agent4Raw56.LE0RF.cover
#print axioms sound3_closed
end BB6.Agent11Raw56.E1LE
