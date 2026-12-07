import WordAffine
namespace BB6.Agent2F321WordAffine
def bitWeight : Letter → Nat
  | .high => 1
  | .far => 2

def appendCode (n : Nat) : Letter → Nat
  | .high => 2*n
  | .far => 4*n+3

def wordCode (w : List Letter) : Nat := w.foldl appendCode 0
def wordWeight (w : List Letter) : Nat := (w.map bitWeight).sum

theorem fold_code (w : List Letter) (c : Coeff) (n : Nat)
    (h : c.p=(n:Int)+1) : (w.foldl advance c).p=((w.foldl appendCode n : Nat):Int)+1 := by
  induction w generalizing c n with
  | nil => exact h
  | cons l ws ih =>
    rw [List.foldl_cons,List.foldl_cons]
    apply ih
    cases l <;> simp only [advance,appendCode,Int.natCast_add,Int.natCast_mul] <;> omega

theorem coefficient_code (w : List Letter) : (coeffs w).p=(wordCode w:Int)+1 :=
  fold_code w initial 0 rfl

theorem fold_sum (w : List Letter) (c : Coeff) :
    (w.foldl advance c).p+(w.foldl advance c).q =
      (2:Int)^wordWeight w*(c.p+c.q) := by
  induction w generalizing c with
  | nil => simp [wordWeight]
  | cons l ws ih =>
    rw [List.foldl_cons,ih]
    simp only [wordWeight,List.map_cons,List.sum_cons]
    change 2^wordWeight ws*((advance c l).p+(advance c l).q) =
      2^(bitWeight l+wordWeight ws)*(c.p+c.q)
    have he : (advance c l).p+(advance c l).q=2^bitWeight l*(c.p+c.q) := by
      cases l <;> simp [advance,bitWeight] <;> omega
    rw [he,Int.pow_add]
    ac_rfl

theorem coefficient_sum (w : List Letter) :
    (coeffs w).p+(coeffs w).q=2^wordWeight w := by
  unfold coeffs
  rw [fold_sum]
  simp [initial]

private theorem code_bounds_fold (w : List Letter) (n k : Nat)
    (hlo : 2^k≤2*n) (hhi : n<2^k) :
    2^(k+wordWeight w)≤2*(w.foldl appendCode n) ∧
      w.foldl appendCode n<2^(k+wordWeight w) := by
  induction w generalizing n k with
  | nil => simpa [wordWeight] using And.intro hlo hhi
  | cons l ws ih =>
    simp only [List.foldl_cons,wordWeight,List.map_cons,List.sum_cons]
    change 2^(k+(bitWeight l+wordWeight ws))≤2*(ws.foldl appendCode (appendCode n l)) ∧
      ws.foldl appendCode (appendCode n l)<2^(k+(bitWeight l+wordWeight ws))
    rw [←Nat.add_assoc]
    apply ih
    · cases l <;> simp only [appendCode,bitWeight,Nat.pow_add] <;> omega
    · cases l <;> simp only [appendCode,bitWeight,Nat.pow_add] <;> omega

/-- After a first Far, the word code is its literal binary encoding
H=0, F=11; its bit length is exactly the weighted word length. -/
theorem word_code_bounds (w : List Letter) :
    2^wordWeight (.far::w)≤2*wordCode (.far::w) ∧
      wordCode (.far::w)<2^wordWeight (.far::w) := by
  have hh := code_bounds_fold w 3 2 (by decide) (by decide)
  simpa [wordCode,wordWeight,appendCode,bitWeight] using hh

#print axioms coefficient_code
#print axioms coefficient_sum
#print axioms word_code_bounds
end BB6.Agent2F321WordAffine
