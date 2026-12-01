import G16CarryMultiplicity

namespace G16GateSpectrum
open G16CarryMultiplicity

/-- All five ranks occur in each periodic phase; precisely the even
    incoming parities give outgoing active carries. -/
theorem rank_spectrum (s l z : Nat) :
    (∃ r : Nat, r < 5 ∧ (l+r+s)%2=0 ∧ rankImage s l r=z) ↔
    z ≤ 2-(l+s)%2 := by
  unfold rankImage
  have hp : (l+s)%2=0 ∨ (l+s)%2=1 := by omega
  rcases hp with hp|hp
  · rw [hp]
    constructor
    · rintro ⟨r,hr,he,hz⟩
      have hh : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
      rcases hh with rfl|rfl|rfl|rfl|rfl <;> omega
    · intro hz
      have hh : z=0 ∨ z=1 ∨ z=2 := by omega
      rcases hh with rfl|rfl|rfl
      · exact ⟨0,by decide,by omega,by decide⟩
      · exact ⟨2,by decide,by omega,by decide⟩
      · exact ⟨4,by decide,by omega,by decide⟩
  · rw [hp]
    constructor
    · rintro ⟨r,hr,he,hz⟩
      have hh : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
      rcases hh with rfl|rfl|rfl|rfl|rfl <;> omega
    · intro hz
      have hh : z=0 ∨ z=1 := by omega
      rcases hh with rfl|rfl
      · exact ⟨1,by decide,by omega,by decide⟩
      · exact ⟨3,by decide,by omega,by decide⟩

theorem state_spectrum (s l a : Nat) :
    (∃ r : Nat, r<5 ∧ (l+r+s)%2=0 ∧ G16Period.active s (l+r)=a) ↔
    minimum s l ≤ a ∧ a ≤ minimum s l+2-(l+s)%2 := by
  constructor
  · rintro ⟨r,hr,he,ha⟩
    rw [envelope_step s l r hr] at ha
    have hz := (rank_spectrum s l (rankImage s l r)).mp ⟨r,hr,he,rfl⟩
    omega
  · rintro ⟨hlo,hhi⟩
    let z := a-minimum s l
    have hz : z≤2-(l+s)%2 := by dsimp [z]; omega
    obtain ⟨r,hr,he,hrz⟩ := (rank_spectrum s l z).mpr hz
    refine ⟨r,hr,he,?_⟩
    rw [envelope_step s l r hr,hrz]
    dsimp [z]
    omega

/-- The gate before the next grouped carry is q; after it is q+s+6.
    Signed offsets permit a completely unconditional formula. -/
theorem gate_delta (s l : Nat) (q : Int) :
    (q+(s: Int)+6-(minimum s l : Int))-(q-(l:Int)) =
      (minimum s l : Int)+2-((l+s)%2 : Nat) := by
  unfold minimum
  omega

theorem gate_spectrum (s l : Nat) (q h : Int) :
    (∃ r : Nat, r<5 ∧ (l+r+s)%2=0 ∧
      h=q+(s:Int)+6-(G16Period.active s (l+r):Int)) ↔
    q-(l:Int)+(minimum s l : Int) ≤ h ∧
      h ≤ q+(s:Int)+6-(minimum s l : Int) := by
  have hd := gate_delta s l q
  constructor
  · rintro ⟨r,hr,he,hh⟩
    have ha := (state_spectrum s l (G16Period.active s (l+r))).mp ⟨r,hr,he,rfl⟩
    omega
  · rintro ⟨hlo,hhi⟩
    let a : Nat := (q+(s:Int)+6-h).toNat
    have ha : (a:Int)=q+(s:Int)+6-h := by dsimp [a]; omega
    have hstate : minimum s l ≤ a ∧ a≤minimum s l+2-(l+s)%2 := by omega
    obtain ⟨r,hr,he,hrz⟩ := (state_spectrum s l a).mpr hstate
    exact ⟨r,hr,he,by rw [hrz]; omega⟩

def gateEnd (s l : Nat) (b : Int) : Int :=
  b+(minimum s l : Int)+2-((l+s)%2 : Nat)

theorem gateEnd_inc (s l : Nat) (b : Int) : b < gateEnd s l b := by
  unfold gateEnd minimum
  omega

def intervals : List Nat → Nat → Int → List (Int × Int)
  | [], _, _ => []
  | s::ss, l, b =>
    (b+(minimum s l : Int), gateEnd s l b)::intervals ss (minimum s l) (gateEnd s l b)

def gateLast : List Nat → Nat → Int → Int
  | [], _, b => b
  | s::ss,l,b => gateLast ss (minimum s l) (gateEnd s l b)

theorem interval_bounds (ss : List Nat) (l : Nat) (b h : Int) :
    (∃ i ∈ intervals ss l b, i.1≤h ∧ h≤i.2) →
    b<h ∧ h≤gateLast ss l b := by
  induction ss generalizing l b with
  | nil => simp [intervals]
  | cons s ss ih =>
    rintro ⟨i,hi,hl,hh⟩
    simp only [intervals,List.mem_cons] at hi
    have hinc := gateEnd_inc s l b
    have hlast : ∀ (ws : List Nat) (a : Nat) (x : Int), x≤gateLast ws a x := by
      intro ws
      induction ws with
      | nil => intro a x; simp [gateLast]
      | cons w ws ih2 =>
        intro a x
        simp only [gateLast]
        have h1 := gateEnd_inc w a x
        have h2 := ih2 (minimum w a) (gateEnd w a x)
        omega
    simp only [gateLast]
    rcases hi with rfl|hi
    · simp at hl hh
      have hm : 0 < minimum s l := by unfold minimum; omega
      have ht := hlast ss (minimum s l) (gateEnd s l b)
      exact ⟨by omega,by omega⟩
    · have htail := ih (minimum s l) (gateEnd s l b) ⟨i,hi,hl,hh⟩
      exact ⟨by omega,htail.2⟩

theorem early_two (e n x : Nat) (hx : 17≤x ∧ x≤19) :
    x+8*n ≠ 2^e := by
  intro he
  by_cases h : e<3
  · have hh : e=0 ∨ e=1 ∨ e=2 := by omega
    rcases hh with rfl|rfl|rfl <;> omega
  · have heq : e=3+(e-3) := by omega
    rw [heq,Nat.pow_add] at he
    omega

theorem early_three (e n x : Nat) (hx : (20≤x ∧ x≤22) ∨ (39≤x ∧ x≤40)) :
    x+32*n ≠ 2^e := by
  intro he
  by_cases h : e<5
  · have hh : e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl <;> omega
  · have heq : e=5+(e-5) := by omega
    rw [heq,Nat.pow_add] at he
    omega

theorem early_intervals :
    intervals [2] 6 11=[(17,19)] ∧
    intervals [3,17] 17 8=[(20,22),(39,40)] := by decide +kernel

#print axioms rank_spectrum
#print axioms state_spectrum
#print axioms gate_delta
#print axioms gate_spectrum
#print axioms interval_bounds
#print axioms early_two
#print axioms early_three
#print axioms early_intervals
end G16GateSpectrum
