import NeutralPrefix
import Agent8DigitChargeSource

/-! Instantiate the exact prefix theorem with the previously verified
original-source digitCode bridge, not a separate drain implementation. -/
namespace BB6.Agent27NeutralPrefixSource
open BB6.Agent27NeutralPrefix
open BB6.Agent8DigitChargeSource
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

theorem source_laws : Laws digitCode := by
  constructor
  · intro a
    rw [digitCode]; simp
  · intro a b hb
    conv => lhs; rw [digitCode]
    simp [show 3*b≠0 by omega,show (3*b)%3=0 by omega,show (3*b)/3=b by omega]
  · intro b
    conv => lhs; rw [digitCode]
    simp [show 3*b+1≠0 by omega,show (3*b+1)%3=1 by omega]
  · intro a b ha
    conv => lhs; rw [digitCode]
    simp [show 3*b+1≠0 by omega,show (3*b+1)%3=1 by omega,
      show (3*b+1)/3=b by omega,show a≠0 by omega,addCharge]
  · intro b
    conv => lhs; rw [digitCode]
    simp [show 3*b+2≠0 by omega,show (3*b+2)%3=2 by omega,
      show (3*b+2)/3=b by omega,addCharge]
  · intro a b ha
    conv => lhs; rw [digitCode]
    simp [show 3*b+2≠0 by omega,show (3*b+2)%3=2 by omega,
      show (3*b+2)/3=b by omega,show a≠0 by omega,addCharge]

/-- Charge equality and full Option-valued original source equality are
equivalent even when both sides fail. -/
theorem source_iff_code (w : List Digit) (a b d C : Nat) :
    (drainB a (encode w b) d = drainB a b (d+3*(encode w b-b)+C)) ↔
      digitCode a (encode w b)=addCharge C (digitCode a b) := by
  rw [drainB_digitCode,drainB_digitCode]
  have h := encode_ge w b
  cases h1 : digitCode a (encode w b) with
  | none => cases h2 : digitCode a b <;> simp [addCharge,realize]
  | some p =>
    rcases p with ⟨u,q⟩
    cases h2 : digitCode a b with
    | none => simp [addCharge,realize]
    | some p =>
      rcases p with ⟨v,r⟩
      simp [addCharge,realize]
      omega

def SourceNeutral (w : List Digit) (A C : Nat) : Prop :=
  ∀ a b d, A≤a → 0<b →
    drainB a (encode w b) d = drainB a b (d+3*(encode w b-b)+C)

def SourceMatching (w : List Digit) (A C : Nat) : Prop :=
  ∀ a b d, A≤a → 0<b → a%2=b%2 →
    drainB a (encode w b) d = drainB a b (d+3*(encode w b-b)+C)

theorem source_neutral_iff_code (w : List Digit) (A C : Nat) :
    SourceNeutral w A C ↔ NeutralAt digitCode w A C := by
  constructor
  · intro h a b ha hb
    exact (source_iff_code w a b 0 C).1 (h a b 0 ha hb)
  · intro h a b d ha hb
    exact (source_iff_code w a b d C).2 (h a b ha hb)

theorem source_neutral_iff (w : List Digit) (A C : Nat) :
    SourceNeutral w A C ↔ threshold w≤A ∧ endpoint w=⟨0,.zero,C⟩ := by
  rw [source_neutral_iff_code,neutral_iff_threshold digitCode source_laws]

theorem source_matching_iff (w : List Digit) (A C : Nat) :
    SourceMatching w A C ↔ SourceNeutral w A C := by
  constructor
  · intro h
    apply (source_neutral_iff_code w A C).2
    apply (matching_iff_neutral digitCode source_laws w A C).1
    intro a b ha hb hp
    exact (source_iff_code w a b 0 C).1 (h a b 0 ha hb hp)
  · intro h a b d ha hb _
    exact h a b d ha hb

def SourceFourTests (w : List Digit) (A C : Nat) : Prop :=
  let H := max A (w.length+2)
  let test := fun a b => drainB a (encode w b) 0 = drainB a b (3*(encode w b-b)+C)
  test H 1 ∧ test H 2 ∧ test A 3 ∧ test (A+1) 3

theorem source_four_tests (w : List Digit) (A C : Nat) :
    SourceNeutral w A C ↔ SourceFourTests w A C := by
  rw [source_neutral_iff_code,neutral_iff_four_tests digitCode source_laws]
  simp only [FourTests,SourceFourTests]
  have ht (a b : Nat) := source_iff_code w a b 0 C
  simp only [Nat.zero_add] at ht
  rw [ht,ht,ht,ht]

theorem source_neutral_radix (w : List Digit) (A C : Nat) :
    (∀ a b d, A≤a → 0<b →
      drainB a (3^w.length*b+encode w 0) d =
      drainB a b (d+3*((3^w.length-1)*b+encode w 0)+C)) ↔
    threshold w≤A ∧ endpoint w=⟨0,.zero,C⟩ := by
  rw [←source_neutral_iff]
  have he (b : Nat) : encode w b-b = (3^w.length-1)*b+encode w 0 := by
    rw [encode_formula,Nat.sub_mul]
    have hp : 1≤3^w.length := Nat.one_le_pow _ _ (by decide)
    have hm : b≤3^w.length*b := by
      calc
        b = 1*b := by simp
        _ ≤ 3^w.length*b := Nat.mul_le_mul_right _ hp
    simp only [Nat.one_mul]
    omega
  constructor <;> intro h a b d ha hb
  · rw [he b,encode_formula w b]
    exact h a b d ha hb
  · rw [←encode_formula,←he]
    exact h a b d ha hb

#print axioms source_neutral_iff
#print axioms source_matching_iff
#print axioms source_four_tests
#print axioms source_neutral_radix
end BB6.Agent27NeutralPrefixSource
