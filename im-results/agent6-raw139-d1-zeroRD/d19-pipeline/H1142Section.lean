import SweepPumping
import FARCheck
import WeightedTNF

set_option maxHeartbeats 0
namespace BB6.Agent6H1142
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

def p : PartialMachine := FAR.fromCodes [7,21,11,16,14,8,19,13,6,1,11,24]

abbrev cfg (q : Fin 6) (l r : List Bool) : Z0 := ⟨q,l,r⟩

structure Exit where
  cost : Nat
  z : Z0

def tick (n : Nat) (e : Exit) : Exit := ⟨n+e.cost,e.z⟩

def sectionPoint (z : Z0) : Prop := z.q = 2 ∧ z.l.headD false = false
def queryPoint (z : Z0) : Prop := z.q = 5 ∧ z.l.headD false = true

def Certified (s : Z0) (e : Exit) : Prop :=
  run0 p e.cost s = some e.z ∧ (sectionPoint e.z ∨ queryPoint e.z)

theorem extend {s u : Z0} {n : Nat} {e : Exit}
    (h : run0 p n s = some u) (g : Certified u e) : Certified s (tick n e) :=
  ⟨join0 h g.1, g.2⟩

/-- C erases consecutive ones to the left, stopping at the first zero. -/
def cFinish : List Bool → List Bool → Exit
  | true::l,r => tick 1 (cFinish l (false::r))
  | false::l,r => ⟨0,cfg 2 (false::l) r⟩
  | [],r => ⟨0,cfg 2 [] r⟩

theorem cFinish_cert (l r : List Bool) : Certified (cfg 2 l r) (cFinish l r) := by
  induction l generalizing r with
  | nil => exact ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
  | cons b l ih =>
    cases b
    · exact ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
    · exact extend (show run0 p 1 (cfg 2 (true::l) r) = some (cfg 2 l (false::r)) from rfl) (ih (false::r))

/-- At A0, each following one is erased in an A0/B1/E1 triple.
    The first following zero triggers A0/B0, then the C sweep. -/
def aZero (l : List Bool) : List Bool → Exit
  | true::r => tick 3 (aZero (false::l) r)
  | false::r => tick 2 (cFinish (r.headD false::true::true::l) r.tail)
  | [] => tick 2 (cFinish (false::true::true::l) [])

theorem aZero_cert (l r : List Bool) : Certified (cfg 0 (false::l) r) (aZero l r) := by
  induction r generalizing l with
  | nil => exact extend (show run0 p 2 (cfg 0 (false::l) []) = some (cfg 2 (false::true::true::l) []) from rfl) (cFinish_cert _ _)
  | cons b r ih =>
    cases b
    · exact extend (show run0 p 2 (cfg 0 (false::l) (false::r)) = some (cfg 2 (r.headD false::true::true::l) r.tail) from rfl) (cFinish_cert _ _)
    · exact extend (show run0 p 3 (cfg 0 (false::l) (true::r)) = some (cfg 0 (false::false::l) r) from rfl) (ih (false::l))

/-- A1 is the only way to enter F. F1 is the unique unspecified transition. -/
def aScan (b : Bool) (l r : List Bool) : Exit :=
  if b then
    if r.headD false then ⟨1,cfg 5 (true::false::l) r.tail⟩
    else tick 2 (cFinish (r.tail.headD false::true::false::l) r.tail.tail)
  else aZero l r

theorem aScan_cert (b : Bool) (l r : List Bool) : Certified (cfg 0 (b::l) r) (aScan b l r) := by
  cases b
  · exact aZero_cert l r
  · cases r with
    | nil => exact extend (show run0 p 2 (cfg 0 (true::l) []) = some (cfg 2 (false::true::false::l) []) from rfl) (cFinish_cert _ _)
    | cons c r =>
      cases c
      · exact extend (show run0 p 2 (cfg 0 (true::l) (false::r)) = some (cfg 2 (r.headD false::true::false::l) r.tail) from rfl) (cFinish_cert _ _)
      · exact ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩

/-- E0/B1 moves two cells left, converting a 10 pair (physical left-to-right)
    into 01. E1 transfers control to A, and E0/B0 transfers to C. -/
def eScan : List Bool → List Bool → Exit
  | true::l,r => tick 1 (aScan (r.headD false) (false::l) r.tail)
  | false::true::l,r => tick 2 (eScan l (false::true::r))
  | false::false::l,r => tick 2 (cFinish (true::true::l) r)
  | [false],r => tick 2 (cFinish [true,true] r)
  | [],r => tick 2 (cFinish [true,true] r)

theorem eScan_cert (l r : List Bool) : Certified (cfg 4 l r) (eScan l r) := by
  induction l, r using eScan.induct with
  | case1 l r => exact extend (show run0 p 1 (cfg 4 (true::l) r) = some (cfg 0 (r.headD false::false::l) r.tail) from rfl) (aScan_cert _ _ _)
  | case2 l r ih => exact extend (show run0 p 2 (cfg 4 (false::true::l) r) = some (cfg 4 l (false::true::r)) from rfl) ih
  | case3 l r => exact extend (show run0 p 2 (cfg 4 (false::false::l) r) = some (cfg 2 (true::true::l) r) from rfl) (cFinish_cert _ _)
  | case4 r => exact extend (show run0 p 2 (cfg 4 [false] r) = some (cfg 2 [true,true] r) from rfl) (cFinish_cert _ _)
  | case5 r => exact extend (show run0 p 2 (cfg 4 [] r) = some (cfg 2 [true,true] r) from rfl) (cFinish_cert _ _)

/-- D erases ones rightward until D0 writes one and enters E. -/
def dScan (l : List Bool) : List Bool → Exit
  | [] =>
    if l.headD false then tick 2 (eScan (false::true::false::l.tail) [])
    else tick 1 (eScan (false::true::l.tail) [])
  | b::r =>
    if l.headD false then tick 1 (dScan (b::false::l.tail) r)
    else tick 1 (eScan (b::true::l.tail) r)

theorem dScan_cert (l r : List Bool) : Certified (cfg 3 l r) (dScan l r) := by
  induction r generalizing l with
  | nil =>
    cases l with
    | nil => exact extend (show run0 p 1 (cfg 3 [] []) = some (cfg 4 [false,true] []) from rfl) (eScan_cert _ _)
    | cons b l =>
      cases b
      · exact extend (show run0 p 1 (cfg 3 (false::l) []) = some (cfg 4 (false::true::l) []) from rfl) (eScan_cert _ _)
      · exact extend (show run0 p 2 (cfg 3 (true::l) []) = some (cfg 4 (false::true::false::l) []) from rfl) (eScan_cert _ _)
  | cons b r ih =>
    cases l with
    | nil => exact extend (show run0 p 1 (cfg 3 [] (b::r)) = some (cfg 4 [b,true] r) from rfl) (eScan_cert _ _)
    | cons c l =>
      cases c
      · exact extend (show run0 p 1 (cfg 3 (false::l) (b::r)) = some (cfg 4 (b::true::l) r) from rfl) (eScan_cert _ _)
      · exact extend (show run0 p 1 (cfg 3 (true::l) (b::r)) = some (cfg 3 (b::false::l) r) from rfl) (ih (b::false::l))

/-- Exact C0 return or first unspecified query, including all implicit blank cases. -/
def nextSection (z : Z0) : Exit := tick 1 (dScan z.l.tail (true::z.r))

theorem section_cert (z : Z0) (h : sectionPoint z) : Certified z (nextSection z) := by
  rcases z with ⟨q,l,r⟩
  rcases h with ⟨hq,hb⟩
  change q = 2 at hq
  subst q
  cases l with
  | nil => exact extend (show run0 p 1 (cfg 2 [] r) = some (cfg 3 [] (true::r)) from rfl) (dScan_cert _ _)
  | cons b l =>
    have hbf : b = false := hb
    subst b
    exact extend (show run0 p 1 (cfg 2 (false::l) r) = some (cfg 3 l (true::r)) from rfl) (dScan_cert _ _)

theorem section_positive (z : Z0) : 0 < (nextSection z).cost := by simp [nextSection,tick]; omega

def seed : Z0 := cfg 2 [false,true,true] []
theorem seed_entry : run0 p 2 (cfg 0 [] []) = some seed := rfl
theorem seed_section : sectionPoint seed := ⟨rfl,rfl⟩

def orbit : Nat → Z0
  | 0 => seed
  | n+1 => (nextSection (orbit n)).z

theorem never_of_sections (h : ∀ n, sectionPoint (orbit n)) (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p orbit 2 (fun n => (nextSection (orbit n)).cost) seed_entry
    (fun _ => section_positive _) (fun n => (section_cert _ (h n)).1) m hm

/-- Exact local fatal gate. All other exits return to C0. -/
def twoOnes : List Bool → Bool
  | true::true::_ => true
  | _ => false

def threeOnes : List Bool → Bool
  | true::true::true::_ => true
  | _ => false

/-- Delete the leading run of ones and its first zero (implicit blank if absent). -/
def afterOnes : List Bool → List Bool
  | true::r => afterOnes r
  | false::r => r
  | [] => []

theorem section_not_query {z : Z0} (h : sectionPoint z) : ¬ queryPoint z := by
  intro g
  have he := h.1.symm.trans g.1
  exact (by decide : (2 : Fin 6) ≠ 5) he

theorem cFinish_section (l r : List Bool) : sectionPoint (cFinish l r).z := by
  induction l generalizing r with
  | nil => exact ⟨rfl,rfl⟩
  | cons b l ih =>
    cases b
    · exact ⟨rfl,rfl⟩
    · exact ih _

theorem aZero_section (l r : List Bool) : sectionPoint (aZero l r).z := by
  induction r generalizing l with
  | nil => exact cFinish_section _ _
  | cons b r ih =>
    cases b
    · exact cFinish_section _ _
    · exact ih _

theorem aScan_query (b : Bool) (l r : List Bool) :
    queryPoint (aScan b l r).z ↔ b = true ∧ r.headD false = true := by
  cases b
  · exact iff_of_false (section_not_query (aZero_section _ _)) (by simp)
  · cases r with
    | nil => exact iff_of_false (section_not_query (cFinish_section _ _)) (by simp)
    | cons c r =>
      cases c
      · exact iff_of_false (section_not_query (cFinish_section _ _)) (by simp)
      · exact iff_of_true ⟨rfl,rfl⟩ ⟨rfl,rfl⟩

theorem eScan_query (l r : List Bool) :
    queryPoint (eScan l r).z ↔ l.headD false = true ∧ twoOnes r = true := by
  induction l,r using eScan.induct with
  | case1 l r =>
    change queryPoint (aScan (r.headD false) (false::l) r.tail).z ↔ _
    rw [aScan_query]
    cases r with
    | nil => simp [twoOnes]
    | cons b r => cases b <;> cases r with
      | nil => simp [twoOnes]
      | cons c r => cases c <;> simp [twoOnes]
  | case2 l r ih =>
    change queryPoint (eScan l (false::true::r)).z ↔ _
    rw [ih]
    simp [twoOnes]
  | case3 l r =>
    exact iff_of_false (section_not_query (cFinish_section _ _)) (by simp)
  | case4 r =>
    exact iff_of_false (section_not_query (cFinish_section _ _)) (by simp)
  | case5 r =>
    exact iff_of_false (section_not_query (cFinish_section _ _)) (by simp)

theorem threeOnes_cons (b : Bool) (r : List Bool) :
    threeOnes (b::r) = true ↔ b = true ∧ twoOnes r = true := by
  cases b <;> cases r with
  | nil => simp [threeOnes,twoOnes]
  | cons c r => cases c <;> cases r with
    | nil => simp [threeOnes,twoOnes]
    | cons d r => cases d <;> simp [threeOnes,twoOnes]

theorem dScan_query (l r : List Bool) : queryPoint (dScan l r).z ↔
    (if l.headD false then threeOnes (afterOnes r) else threeOnes r) = true := by
  induction r generalizing l with
  | nil =>
    cases l with
    | nil => simp [dScan,tick,eScan_query,threeOnes,twoOnes]
    | cons b l => cases b <;> simp [dScan,tick,eScan_query,threeOnes,twoOnes,afterOnes]
  | cons b r ih =>
    cases l with
    | nil =>
      change queryPoint (eScan (b::true::[]) r).z ↔ threeOnes (b::r) = true
      rw [eScan_query,threeOnes_cons]
      rfl
    | cons c l =>
      cases c
      · change queryPoint (eScan (b::true::l) r).z ↔ threeOnes (b::r) = true
        rw [eScan_query,threeOnes_cons]
        rfl
      · change queryPoint (dScan (b::false::l) r).z ↔ threeOnes (afterOnes (b::r)) = true
        rw [ih]
        cases b <;> rfl

def fatalGate (z : Z0) : Bool :=
  if z.l.tail.headD false then threeOnes (afterOnes z.r) else twoOnes z.r

theorem fatalGate_exact (z : Z0) : queryPoint (nextSection z).z ↔ fatalGate z = true := by
  change queryPoint (dScan z.l.tail (true::z.r)).z ↔ _
  rw [dScan_query]
  by_cases h : z.l.tail.headD false = true
  · simp only [fatalGate,h,ite_true,afterOnes]
  · simp only [fatalGate,h,Bool.false_eq_true,ite_false,threeOnes_cons,true_and]

theorem return_iff_safe (z : Z0) (h : sectionPoint z) :
    sectionPoint (nextSection z).z ↔ fatalGate z = false := by
  constructor
  · intro hs
    have hn := section_not_query hs
    rw [fatalGate_exact] at hn
    cases hf : fatalGate z <;> simp_all
  · intro hf
    rcases (section_cert z h).2 with hs | hq
    · exact hs
    · rw [fatalGate_exact,hf] at hq
      contradiction

theorem never_of_safe_gates (h : ∀ n, fatalGate (orbit n) = false)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply never_of_sections _ m hm
  intro n
  induction n with
  | zero => exact seed_section
  | succ n ih => exact (return_iff_safe _ ih).2 (h n)


/-- The exact C0 return rule on the blank-rooted family.  The right stack
    remains empty and each section inserts one 0111 block beyond the
    fixed 011 head/left-neighbor prefix. -/
def H1142Tail : Nat → List Bool
  | 0 => []
  | n+1 => false :: true :: true :: true :: H1142Tail n

def H1142Stack (n : Nat) : List Bool :=
  false :: true :: true :: H1142Tail n

theorem nextSection_stack_general (W : List Bool) :
    (nextSection (cfg 2 (false :: true :: true :: W) [])).z =
      cfg 2 (false :: true :: true :: false :: true :: true :: true :: W) [] := by
  simp [nextSection, tick, dScan, eScan, aScan, aZero, cFinish]

/-- Exact closed form for every section of the authentic blank orbit. -/
theorem orbit_stack (n : Nat) :
    orbit n = cfg 2 (H1142Stack n) [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (nextSection (orbit n)).z = cfg 2 (H1142Stack (n+1)) []
      rw [ih]
      change (nextSection (cfg 2 (false :: true :: true :: H1142Tail n) [])).z =
        cfg 2 (H1142Stack (n+1)) []
      rw [nextSection_stack_general]
      simp [H1142Stack, H1142Tail]

/-- The fatal F1 gate is false at every authentic section. -/
theorem orbit_safe (n : Nat) : fatalGate (orbit n) = false := by
  rw [orbit_stack]
  simp [fatalGate, H1142Stack, afterOnes, threeOnes, twoOnes]

/-- The exact partial machine has no halting completion. -/
theorem never_halts (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_safe_gates orbit_safe m hm

/-- Consequently the exact H1142 partial table is a Cover at every bound. -/
theorem cover (B : Nat) : Cover (WeightedBound B) p :=
  .leaf p (fun m hm => weighted_never B m (never_halts m hm))

#print axioms nextSection_stack_general
#print axioms orbit_stack
#print axioms orbit_safe
#print axioms never_halts
#print axioms cover
#print axioms fatalGate_exact
#print axioms return_iff_safe
#print axioms never_of_safe_gates
#print axioms section_cert
#print axioms never_of_sections
end BB6.Agent6H1142
