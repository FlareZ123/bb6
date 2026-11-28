import Raw131F224
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent46Raw131F224

/-- Finite-state word relation; the Boolean records the reverse-sweep
    mode at the left boundary. The unchanged suffix is shared literally. -/
inductive WordStep : Bool → List Bool → List Bool → Prop
  | oneE {R S} : WordStep false R S →
      WordStep true (true::R) (false::S)
  | oneG {R S} : WordStep true R S →
      WordStep false (true::R) (true::S)
  | block {g R S} : WordStep g R S →
      WordStep false (false::true::false::R) (true::true::true::S)
  | turn1 (R) : WordStep false (false::true::true::R) (true::true::true::false::R)
  | turn2 (R) : WordStep true (false::false::true::R) (false::true::false::true::R)
  | turn3 (R) : WordStep true (false::false::false::false::R) (false::true::true::true::false::R)
  | empty : WordStep true [] [false,true,true,true,false]
  | short1 : WordStep true [false] [false,true,true,true,false]
  | short2 : WordStep true [false,false] [false,true,true,true,false]
  | short3 : WordStep true [false,false,false] [false,true,true,true,false]
  | blockShort : WordStep false [false,true] [true,true,true,false,true,true,true,false]

theorem wordStep_zero {R S} (h : WordStep true R S) :
    ∃ T, S = false::T := by
  cases h <;> exact ⟨_,rfl⟩

/-- Factor the reverse sweep at the old left stack. -/
theorem scan_word_factor {L R a U W} (hs : Scan L R a U W) :
    ∀ b V, Sweep false U (true::W) b V →
      ∃ g S c, WordStep g R S ∧ Sweep g L S c V := by
  induction hs with
  | one _ ih =>
    intro b V hb
    obtain ⟨g,S,c,ht,hc⟩ := ih b V hb
    cases g with
    | false =>
      cases hc with
      | eone h => exact ⟨true,_,_,.oneE ht,h⟩
    | true =>
      cases hc with
      | gone h => exact ⟨false,_,_,.oneG ht,h⟩
  | block _ ih =>
    intro b V hb
    obtain ⟨g,S,c,ht,hc⟩ := ih b V hb
    cases g with
    | false =>
      cases hc with
      | eblock h => exact ⟨false,_,_,.block ht,h⟩
    | true =>
      cases hc with
      | gblock h => exact ⟨false,_,_,.block ht,h⟩
  | blockShort _ ih =>
    intro b V hb
    obtain ⟨g,S,c,ht,hc⟩ := ih b V hb
    cases ht
    cases hc with
    | gblock h => exact ⟨false,_,_,.blockShort,h⟩
  | turn1 L R =>
    intro b V hb
    exact ⟨false,_,b,.turn1 R,hb⟩
  | turn2 L R =>
    intro b V hb
    cases hb with
    | eone h => exact ⟨true,_,_,.turn2 R,h⟩
  | turn3 L R =>
    intro b V hb
    cases hb with
    | eone h => exact ⟨true,_,_,.turn3 R,h⟩
  | empty L =>
    intro b V hb
    cases hb with
    | eone h => exact ⟨true,_,_,.empty,h⟩
  | short1 L =>
    intro b V hb
    cases hb with
    | eone h => exact ⟨true,_,_,.short1,h⟩
  | short2 L =>
    intro b V hb
    cases hb with
    | eone h => exact ⟨true,_,_,.short2,h⟩
  | short3 L =>
    intro b V hb
    cases hb with
    | eone h => exact ⟨true,_,_,.short3,h⟩

theorem macro_word {R V n} (h : Macro R V n) :
    ∃ g, WordStep g R V := by
  obtain ⟨a,b,U,W,hs,hb,_⟩ := h
  obtain ⟨g,S,c,ht,hc⟩ := scan_word_factor hs b V hb
  cases g with
  | false => cases hc; exact ⟨false,ht⟩
  | true => cases hc; exact ⟨true,ht⟩

#print axioms macro_word
end BB6.Agent46Raw131F224
