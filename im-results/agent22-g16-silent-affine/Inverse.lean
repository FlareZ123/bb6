import OrbitInvariant

namespace Agent22.G16
open Agent27.G16

/-- Decode the unique safe top expansion, if its digits have the necessary shape. -/
def decodeTop : List Nat → Option Nat
  | [] => none
  | [_] => none
  | [a,b] => if 1≤b ∧ a=b+3 then some (2*b-1) else none
  | a::b::c::xs =>
    (decodeTop (b::c::xs)).bind fun q =>
      if a=q+2 then some (2*q+2) else none

theorem decode_top_certificate (fuel p : Nat)
    (hf : p≤fuel) (hp : NonhitP p) :
    ∃ a b xs, top fuel p = a::b::xs ∧ decodeTop (a::b::xs)=some p := by
  induction fuel generalizing p with
  | zero =>
    have h := nonhit_positive p hp
    omega
  | succ f ih =>
    have hpos := nonhit_positive p hp
    by_cases he : p%2=0
    · obtain ⟨a,b,xs,ht,hd⟩ := ih (p/2-1) (by omega) (nonhit_half p hp he)
      have h1 : p/2+1 = (p/2-1)+2 := by omega
      have h2 : 2*(p/2-1)+2=p := by omega
      refine ⟨p/2+1,a,b::xs,?_,?_⟩
      · simp [top,he,ht]
      · simp only [decodeTop,hd,Option.bind_some,h1,if_true,h2]
    · have hb : 1≤(p+1)/2 := by omega
      have hp' : 2*((p+1)/2)-1=p := by omega
      refine ⟨(p+1)/2+3,(p+1)/2,[],?_,?_⟩
      · simp [top,he]
      · simp [decodeTop,hb,hp']

/-- Raw predecessors for one carry call. Subtractions are saturated here;
    validity and exact replay filter out spurious candidates. The first
    component is the incoming carry parameter, the second the old tail. -/
def carryCandidates : List Nat → List (Nat × List Nat)
  | [] => []
  | [_] => []
  | b::c::xs =>
    [(2*b-9,(c+3-b)::xs)] ++
      ((decodeTop (c::xs)).toList.map fun p => (2*b-4,[p+2-b])) ++
      ((carryCandidates (c::xs)).map fun (r,tail) => (2*b-4,(r+4-b)::tail))

theorem carry_inverse_complete_certificate (r : Nat) (xs : List Nat)
    (hv : Valid xs) (hs : CarrySafe r xs) :
    (r,xs) ∈ carryCandidates (carrySource r xs) := by
  induction xs generalizing r with
  | nil => exact False.elim hv
  | cons a ys ih =>
    cases ys with
    | nil =>
      by_cases he : r%2=0
      · have hp : NonhitP (a+r/2) := hs _ (by simp [carryPSource,he])
        obtain ⟨b,c,ws,ht,hd⟩ :=
          decode_top_certificate (a+r/2) (a+r/2) (Nat.le_refl _) hp
        have h1 : 2*(r/2+2)-4=r := by omega
        have h2 : a+r/2+2-(r/2+2)=a := by omega
        simp only [carrySource,if_pos he,ht,carryCandidates]
        apply List.mem_append.mpr
        left
        apply List.mem_append.mpr
        right
        simp [hd,h1,h2]
      · have h1 : 2*((r+9)/2)-9=r := by omega
        have h2 : a+(r+3)/2+3-(r+9)/2=a := by omega
        simp [carrySource,he,carryCandidates,h1,h2]
    | cons b ws =>
      by_cases he : r%2=0
      · have ha : 2≤a ∧ Valid (b::ws) := hv
        let r' := a+r/2-2
        have hsafe : CarrySafe r' (b::ws) := by
          intro P hP
          apply hs P
          simpa [carryPSource,he,r'] using hP
        have hrec := ih r' ha.2 hsafe
        have hl := carry_length_ge_two (b::ws) r' ha.2 hsafe
        cases h : carrySource r' (b::ws) with
        | nil => rw [h] at hl; simp at hl
        | cons c zs =>
          cases zs with
          | nil => rw [h] at hl; simp at hl
          | cons d ds =>
            have h1 : 2*(r/2+2)-4=r := by omega
            have h2 : r'+4-(r/2+2)=a := by dsimp [r']; omega
            rw [h] at hrec
            simp only [carrySource,if_pos he,← show r'=a+r/2-2 by rfl,h,carryCandidates]
            apply List.mem_append.mpr
            right
            apply List.mem_map.mpr
            exact ⟨(r',b::ws),hrec,by simp [h1,h2]⟩
      · have h1 : 2*((r+9)/2)-9=r := by omega
        have h2 : a+(r+3)/2+3-(r+9)/2=a := by omega
        simp [carrySource,he,carryCandidates,h1,h2]

def sourceCandidates (s : List Nat) : List (List Nat) :=
  (carryCandidates s).map fun (r,xs) => (r-2)::xs

theorem source_inverse_complete_certificate (a b : Nat) (xs : List Nat)
    (hv : Valid (a::b::xs)) (hs : Safe (a::b::xs)) :
    (a::b::xs) ∈ sourceCandidates (sourceStep (a::b::xs)) := by
  have h : 2≤a ∧ Valid (b::xs) := hv
  have hc : CarrySafe (a+2) (b::xs) := by
    intro P hP
    exact hs P hP
  have hm := carry_inverse_complete_certificate (a+2) (b::xs) h.2 hc
  apply List.mem_map.mpr
  exact ⟨(a+2,b::xs),hm,by simp⟩

theorem source_inverse_mass_certificate (a b : Nat) (xs : List Nat) (out : List Nat)
    (hv : Valid (a::b::xs)) (hs : Safe (a::b::xs))
    (hr : sourceStep (a::b::xs)=out) :
    (a::b::xs) ∈ sourceCandidates out ∧ (a::b::xs).sum+8=out.sum := by
  have hm := (source_valid_mass a b xs hv hs).2
  rw [hr] at hm
  exact ⟨hr ▸ source_inverse_complete_certificate a b xs hv hs,hm.symm⟩

end Agent22.G16

#print axioms Agent22.G16.decode_top_certificate
#print axioms Agent22.G16.carry_inverse_complete_certificate
#print axioms Agent22.G16.source_inverse_complete_certificate
#print axioms Agent22.G16.source_inverse_mass_certificate
