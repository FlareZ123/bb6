import BB429CorrectedRange

namespace BB429.DoubleResonance
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

/-- Upper bound with the negative correction discarded; valid for every
    larger positive R. The lower bound retains the correction at R0. -/
def uniformNegHi (T L t p q : Int) : Int :=
  9*L*T*t*q-18*T*T*(3*p+1)^2

def uniformLeaf (R0 T L U g h t p q : Int) : Prop :=
  9*g*t*t*T*T*R0≤h*correctedLo R0 T U t p q ∨
  9*g*t*t*T*T≤h*uniformNegHi T L t p q

instance (R0 T L U g h t p q : Int) : Decidable (uniformLeaf R0 T L U g h t p q) := by
  unfold uniformLeaf
  infer_instance

def correctedUniformSeparated (R0 T L U g h : Int) : Nat → Int → Int → Int → Bool
  | 0,t,p,q => decide (uniformLeaf R0 T L U g h t p q)
  | n+1,t,p,q =>
    if uniformLeaf R0 T L U g h t p q then true
    else correctedUniformSeparated R0 T L U g h n (4*t) (4*p) (4*q) &&
         correctedUniformSeparated R0 T L U g h n (4*t) (4*p+1) (4*q) &&
         correctedUniformSeparated R0 T L U g h n (4*t) (4*p) (4*q+1) &&
         correctedUniformSeparated R0 T L U g h n (4*t) (4*p+1) (4*q+1)

private theorem uniform_leaf_sound (R0 R T L U g h t p q : Int)
    (hR0 : 0<R0) (hR : R0≤R) (hh : 0<h) (ht : 0<t) (hp : t≤p)
    (hcheck : uniformLeaf R0 T L U g h t p q) :
    9*g*t*t*T*T*R≤h*correctedLo R T U t p q ∨
      9*g*t*t*T*T*R≤h*correctedNegHi R T L t p q := by
  rcases hcheck with hl|hu
  · left
    have hdiff : 0≤(R-R0)*(18*U*U*t*p) := by
      apply Int.mul_nonneg (by omega)
      have hu : 0≤U*U := by
        by_cases h : 0≤U
        · exact Int.mul_nonneg h h
        · have h' := Int.mul_nonneg (show 0≤-U by omega) (show 0≤-U by omega)
          grind +ring
      have htp := Int.mul_nonneg (by omega : 0≤t) (by omega : 0≤p)
      have h := Int.mul_nonneg hu htp
      grind +ring
    have hmono : R*correctedLo R0 T U t p q≤R0*correctedLo R T U t p q := by
      unfold correctedLo
      grind +ring
    have h1 := Int.mul_le_mul_of_nonneg_left hl (show 0≤R by omega)
    have h2 := Int.mul_le_mul_of_nonneg_left hmono (show 0≤h by omega)
    apply (Int.mul_le_mul_left hR0).mp
    grind +ring
  · right
    have hl2 : 0≤L*L := by
      by_cases h : 0≤L
      · exact Int.mul_nonneg h h
      · have h' := Int.mul_nonneg (show 0≤-L by omega) (show 0≤-L by omega)
        grind +ring
    have htp := Int.mul_nonneg (by omega : 0≤t) (by omega : 0≤3*p+1)
    have hp' := Int.mul_nonneg hl2 htp
    have hmono : R*uniformNegHi T L t p q≤correctedNegHi R T L t p q := by
      unfold uniformNegHi correctedNegHi
      grind +ring
    have h1 := Int.mul_le_mul_of_nonneg_left hu (show 0≤R by omega)
    have h2 := Int.mul_le_mul_of_nonneg_left hmono (show 0≤h by omega)
    grind +ring

/-- A single uniform cover is accepted by the exact corrected checker for
    every R≥R0, with the same depth and normalized gap. -/
theorem correctedUniformSeparated_sound (R0 R T L U g h : Int) (n : Nat) (t p q : Int)
    (hR0 : 0<R0) (hR : R0≤R) (hh : 0<h) (ht : 0<t) (hp : t≤p)
    (hc : correctedUniformSeparated R0 T L U g h n t p q=true) :
    correctedSeparated R T L U g h n t p q=true := by
  induction n generalizing t p q with
  | zero =>
    simp only [correctedUniformSeparated,decide_eq_true_eq] at hc
    simp only [correctedSeparated,decide_eq_true_eq]
    exact uniform_leaf_sound R0 R T L U g h t p q hR0 hR hh ht hp hc
  | succ n ih =>
    simp only [correctedUniformSeparated] at hc
    simp only [correctedSeparated]
    split at hc
    next hu =>
      have hgood := uniform_leaf_sound R0 R T L U g h t p q hR0 hR hh ht hp hu
      rw [ite_eq_left hgood]
    next hu =>
      split
      · rfl
      · simp only [Bool.and_eq_true] at hc ⊢
        exact ⟨⟨⟨ih (4*t) (4*p) (4*q) (by omega) (by omega) hc.1.1.1,
          ih (4*t) (4*p+1) (4*q) (by omega) (by omega) hc.1.1.2⟩,
          ih (4*t) (4*p) (4*q+1) (by omega) (by omega) hc.1.2⟩,
          ih (4*t) (4*p+1) (4*q+1) (by omega) (by omega) hc.2⟩

/-- The same numeric budget propagates in the comparable offset as in
    the first exponent. -/
theorem corrected_budget_offset_propagates (b0 b k : Nat) (g h : Int)
    (hh : 0<h) (hb : b0≤b)
    (hr : 100*correctedBudget b0 k≤243*(4:Int)^(k+b0))
    (hg : 8*correctedBudget b0 k*h<81*(4:Int)^(k+b0)*g) :
    100*correctedBudget b k≤243*(4:Int)^(k+b) ∧
      8*correctedBudget b k*h<81*(4:Int)^(k+b)*g := by
  have hstep (d : Nat) : 100*correctedBudget (b0+d) k≤243*(4:Int)^(k+(b0+d)) ∧
      8*correctedBudget (b0+d) k*h<81*(4:Int)^(k+(b0+d))*g := by
    induction d with
    | zero => simpa using And.intro hr hg
    | succ d ih =>
      have hs : correctedBudget (b0+(d+1)) k≤4*correctedBudget (b0+d) k := by unfold correctedBudget; omega
      have hs' := Int.mul_le_mul_of_nonneg_right hs (show 0≤h by omega)
      rw [show k+(b0+(d+1))=k+(b0+d)+1 by omega,Int.pow_succ]
      constructor <;> grind +ring
  have h' := hstep (b-b0)
  rw [show b0+(b-b0)=b by omega] at h'
  exact h'

structure CorrectedUniformCert where
  b0 : Nat
  f : Nat
  p : Int
  depth : Nat
  r : Nat
  cut : Nat
  deriving Repr

def CorrectedUniformCert.valid (z : CorrectedUniformCert) : Bool :=
  decide ((4:Int)^z.f≤z.p ∧ 3*z.p+1≤4*(4:Int)^z.f ∧ 3≤z.b0 ∧
    z.f≤z.cut ∧ z.depth≤2*z.cut+z.b0 ∧ z.depth+2≤3*z.cut+2*z.b0 ∧
    100*correctedBudget z.b0 z.cut≤243*(4:Int)^(z.cut+z.b0) ∧
    8*correctedBudget z.b0 z.cut*4^z.r<81*(4:Int)^(z.cut+z.b0)) &&
  correctedUniformSeparated (4^z.b0) (4^z.f) (12*z.p) (12*z.p+4) 1 (4^z.r) z.depth 1 1 1

def CorrectedUniformCert.instantiate (z : CorrectedUniformCert) (b : Nat) : CorrectedCert :=
  ⟨b,z.f,z.p,z.depth,z.r,z.cut⟩

/-- Every larger offset yields an exact certificate, and the earlier
    arithmetic and physical source theorems can be reused unchanged. -/
theorem uniformCert_instantiate (z : CorrectedUniformCert) (b : Nat)
    (hz : z.valid=true) (hb : z.b0≤b) : (z.instantiate b).valid=true := by
  simp only [CorrectedUniformCert.valid,Bool.and_eq_true,decide_eq_true_eq] at hz
  rcases hz with ⟨⟨hp0,hp1,hb0,hf,hn,hj,hr,hg⟩,hcert⟩
  have hh : 0<(4:Int)^z.r := Int.pow_pos (by decide)
  obtain ⟨hr',hg'⟩ := corrected_budget_offset_propagates z.b0 b z.cut 1 (4^z.r) hh hb hr (by simpa using hg)
  have hR : (4:Int)^z.b0≤4^b := by
    have h := Nat.pow_le_pow_right (by decide : 0<4) hb
    exact_mod_cast h
  have hcert' := correctedUniformSeparated_sound (4^z.b0) (4^b) (4^z.f) (12*z.p) (12*z.p+4) 1 (4^z.r)
    z.depth 1 1 1 (Int.pow_pos (by decide)) hR hh (by decide) (by decide) hcert
  change (decide ((4:Int)^z.f≤z.p ∧ 3*z.p+1≤4*(4:Int)^z.f ∧ 3≤b ∧ z.f≤z.cut ∧ z.depth≤2*z.cut+b ∧ z.depth+2≤3*z.cut+2*b ∧ 100*correctedBudget b z.cut≤243*(4:Int)^(z.cut+b) ∧ 8*correctedBudget b z.cut*4^z.r<81*(4:Int)^(z.cut+b)) && correctedSeparated (4^b) (4^z.f) (12*z.p) (12*z.p+4) 1 (4^z.r) z.depth 1 1 1)=true
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hp0,hp1,by omega,hf,by omega,by omega,hr',by simpa using hg'⟩,hcert'⟩

#print axioms correctedUniformSeparated_sound
#print axioms corrected_budget_offset_propagates
#print axioms uniformCert_instantiate
end BB429.DoubleResonance
