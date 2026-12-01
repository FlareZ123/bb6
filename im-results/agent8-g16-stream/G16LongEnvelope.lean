import G16GateSpectrum
import G16CanonicalSuffix

namespace G16LongEnvelope
open G16Period G16CarryMultiplicity

/-- Pairwise contraction is valid even between different residues. -/
theorem active_pair (s a b d : Nat) (hab : a≤b+d) (hba : b≤a+d) :
    2*active s a≤2*active s b+d+5 ∧
    2*active s b≤2*active s a+d+5 := by
  unfold active
  split <;> split <;> omega

/-- A logarithmic number of carries squeezes an arbitrary bounded set
    of inputs to a window of width five, not ten residue endpoints. -/
theorem word_close (ss : List Nat) (a b : Nat)
    (hab : a≤b+4+2^ss.length) (hba : b≤a+4+2^ss.length) :
    word ss a≤word ss b+5 ∧ word ss b≤word ss a+5 := by
  induction ss generalizing a b with
  | nil => simpa [word] using And.intro hab hba
  | cons s ss ih =>
    simp only [List.length_cons,Nat.pow_succ] at hab hba
    obtain ⟨h1,h2⟩ := active_pair s a b (4+2^ss.length*2) (by omega) (by omega)
    exact ih _ _ (by omega) (by omega)

theorem cap_close (ss : List Nat) (M a b : Nat)
    (ha : a≤M) (hb : b≤M) (hc : M≤2^ss.length) :
    word ss a≤word ss b+5 ∧ word ss b≤word ss a+5 :=
  word_close ss a b (by omega) (by omega)

/-- For every output rank in the new envelope there is an input rank. -/
theorem rank_surj (s l z : Nat) (hz : z<5) :
    ∃ r, r<5 ∧ rankImage s l r=z := by
  unfold rankImage
  have hp : (l+s)%2=0 ∨ (l+s)%2=1 := by omega
  have h : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
  rcases hp with hp|hp <;> rw [hp]
  · rcases h with rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,by decide,by decide⟩
    · exact ⟨2,by decide,by decide⟩
    · exact ⟨4,by decide,by decide⟩
    · exact ⟨1,by decide,by decide⟩
    · exact ⟨3,by decide,by decide⟩
  · rcases h with rfl|rfl|rfl|rfl|rfl
    · exact ⟨1,by decide,by decide⟩
    · exact ⟨3,by decide,by decide⟩
    · exact ⟨0,by decide,by decide⟩
    · exact ⟨2,by decide,by decide⟩
    · exact ⟨4,by decide,by decide⟩

def envelopeWord : List Nat → Nat → Nat
  | [],l => l
  | s::ss,l => envelopeWord ss (minimum s l)

theorem word_window (ss : List Nat) (l z : Nat) (hz : z<5) :
    ∃ r, r<5 ∧ word ss (l+r)=envelopeWord ss l+z := by
  induction ss generalizing l with
  | nil => exact ⟨z,hz,rfl⟩
  | cons s ss ih =>
    obtain ⟨u,hu,he⟩ := ih (minimum s l)
    obtain ⟨r,hr,hru⟩ := rank_surj s l u hu
    exact ⟨r,hr,by simp only [word,envelopeWord,envelope_step s l r hr,hru,he]⟩

/-- After H carries from any bounded initial state, the digit lies at
    most one outside the entire five-state synchronized envelope.
    There is no requirement that the trajectory is already periodic. -/
theorem near_window (ss : List Nat) (M x l : Nat)
    (hx : x≤M) (hl : l+4≤M) (hc : M≤2^ss.length) :
    envelopeWord ss l≤word ss x+1 ∧ word ss x≤envelopeWord ss l+5 := by
  obtain ⟨r,hr,he⟩ := word_window ss l 0 (by decide)
  obtain ⟨u,hu,hf⟩ := word_window ss l 4 (by decide)
  have h1 := cap_close ss M x (l+r) hx (by omega) hc
  have h2 := cap_close ss M x (l+u) hx (by omega) hc
  omega

/-- Carry states in the widened envelope: even base parity incurs
    no widening at all; odd parity may add one endpoint on each side. -/
theorem extended_state_spectrum (s l x : Nat)
    (hlo : l≤x+1) (hhi : x≤l+5) (he : (x+s)%2=0) :
    minimum s l≤active s x+(l+s)%2 ∧
    active s x≤minimum s l+2 := by
  unfold active minimum
  rw [if_pos he]
  omega

theorem extended_gate_spectrum (s l x : Nat) (q : Int)
    (hlo : l≤x+1) (hhi : x≤l+5) (he : (x+s)%2=0) :
    q+(s:Int)+6-(minimum s l:Int)-2≤q+(s:Int)+6-(active s x:Int) ∧
    q+(s:Int)+6-(active s x:Int)≤q+(s:Int)+6-(minimum s l:Int)+((l+s)%2:Nat) := by
  have h := extended_state_spectrum s l x hlo hhi he
  omega

theorem early_three_extended (e n x : Nat)
    (hx : (20≤x ∧ x≤22) ∨ (38≤x ∧ x≤41)) :
    x+32*n ≠ 2^e := by
  intro he
  by_cases h : e<5
  · have hh : e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl <;> omega
  · have heq : e=5+(e-5) := by omega
    rw [heq,Nat.pow_add] at he
    omega

#print axioms active_pair
#print axioms word_close
#print axioms cap_close
#print axioms word_window
#print axioms near_window
#print axioms extended_state_spectrum
#print axioms extended_gate_spectrum
#print axioms early_three_extended
end G16LongEnvelope
