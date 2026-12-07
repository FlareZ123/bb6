import WordPrefixRoster
namespace BB6.Agent2F321WordAffine

/-- All words of weighted length at most n (H costs 1, F costs 2). -/
def boundedWords : Nat → List (List Letter)
  | 0 => [[]]
  | 1 => [[],[.high]]
  | n+2 => [[]] ++ (boundedWords (n+1)).map (.high::·) ++ (boundedWords n).map (.far::·)

theorem weight_cons (l : Letter) (w : List Letter) :
    wordWeight (l::w)=bitWeight l+wordWeight w := by simp [wordWeight]

theorem boundedWords_complete (n : Nat) (w : List Letter)
    (hw : wordWeight w≤n) : w∈boundedWords n := by
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    cases w with
    | nil =>
      cases n with
      | zero => simp [boundedWords]
      | succ n => cases n <;> simp [boundedWords]
    | cons l w =>
      rw [weight_cons] at hw
      cases l with
      | high =>
        simp only [bitWeight] at hw
        cases n with
        | zero => omega
        | succ n =>
          have hm := ih n (by omega) w (by omega)
          cases n with
          | zero =>
            simp [boundedWords] at hm
            subst w
            simp [boundedWords]
          | succ n =>
            simp only [boundedWords,List.mem_append,List.mem_cons,List.mem_nil_iff,
              List.mem_map, false_or]
            exact Or.inl (Or.inr ⟨w,hm,rfl⟩)
      | far =>
        simp only [bitWeight] at hw
        cases n with
        | zero => omega
        | succ n =>
          cases n with
          | zero => omega
          | succ n =>
            have hm := ih n (by omega) w (by omega)
            simp only [boundedWords,List.mem_append,List.mem_cons,List.mem_nil_iff,
              List.mem_map, false_or]
            exact Or.inr ⟨w,hm,rfl⟩

/-- A prefix can first cross a weight threshold by at most one bit. -/
theorem first_crossing (n : Nat) (w : List Letter) (hw : n≤wordWeight w) :
    ∃ a b, w=a++b ∧ n≤wordWeight a ∧ wordWeight a≤n+1 := by
  induction w generalizing n with
  | nil =>
    refine ⟨[],[],rfl,?_,?_⟩
    · simpa using hw
    · simp [wordWeight]
  | cons l w ih =>
    by_cases hn : n=0
    · subst n
      exact ⟨[],l::w,rfl,by decide,by decide⟩
    rw [weight_cons] at hw
    by_cases hh : n≤bitWeight l
    · refine ⟨[l],w,rfl,?_,?_⟩
      · simpa [wordWeight] using hh
      · cases l <;> simp [wordWeight,bitWeight] <;> omega
    · obtain ⟨a,b,hab,h1,h2⟩ := ih (n-bitWeight l) (by omega)
      refine ⟨l::a,b,?_,?_,?_⟩
      · rw [hab]; rfl
      · rw [weight_cons]; omega
      · rw [weight_cons]; omega

def exactSumCandidate (w : List Letter) (C P L : Int) : Int :=
  let c := coeffs w
  ((16+7*(c.p+c.q)*C)*P-L-7*c.offset)/(7*c.p)

def prefixSumCandidates (w : List Letter) (C P : Int) : List Int :=
  let p := (coeffs w).p
  let R := (2:Int)^wordWeight w*C*P
  let a := (R+p-1)/p
  [a,a+1,a+2]

/-- A finite list for all arbitrary-length Far-leading words. The short
candidate ignores integrality of the numerator, harmless for coverage.
The prefix roster intentionally includes impossible completions. -/
def feederSums (m : Nat) (C L : Int) : List Int :=
  (boundedWords (m+6)).flatMap fun w =>
    exactSumCandidate w C (2^m) L ::
      if m+5≤wordWeight w then prefixSumCandidates w C (2^m) else []

theorem exact_candidate {w : List Letter} {C P L x U V : Int}
    (hr : run w (x,C*P)=(U,V))
    (ht : 7*U+L=16*P) :
    x+C*P=exactSumCandidate w C P L := by
  have he := target_equation (w:=w) (A:=x+C*P) (H:=0)
    (W:=C*P) (C:=C) (P:=P) (U:=U) (V:=V) (L:=L) rfl
    (by simpa only [Int.add_zero,Int.add_sub_cancel] using hr) ht
  have he' : (16+7*((coeffs w).p+(coeffs w).q)*C)*P-L-7*(coeffs w).offset=
      7*(coeffs w).p*(x+C*P) := by
    simp only [Int.mul_zero,Int.add_zero] at he
    omega
  unfold exactSumCandidate
  dsimp only
  rw [he']
  have hp := (coeff_pos w).1
  rw [Int.mul_comm (7*(coeffs w).p),Int.mul_ediv_cancel _ (by omega)]

theorem arbitrary_feeder_roster {w : List Letter} {m : Nat} {C L x U V : Int}
    (hC : 0≤C ∧ C≤8) (hL : 0<L ∧ L<(2:Int)^m)
    (hr : run (.far::w) (x,C*2^m)=(U,V))
    (ht : 7*U+L=16*2^m) :
    x+C*2^m∈feederSums m C L := by
  unfold feederSums
  rw [List.mem_flatMap]
  by_cases hs : wordWeight (.far::w)≤m+6
  · refine ⟨.far::w,boundedWords_complete _ _ hs,?_⟩
    exact List.mem_cons.mpr (Or.inl (exact_candidate hr ht))
  · obtain ⟨a,b,hab,ha1,ha2⟩ := first_crossing (m+5) (.far::w) (by omega)
    cases a with
    | nil => simp [wordWeight] at ha1
    | cons l a =>
      have hl : l=.far := by
        have hh := congrArg List.head? hab
        simp at hh
        exact hh.symm
      subst l
      rw [hab] at hr
      have hh := long_prefix_interval hC hL ha1 hr ht
      obtain ⟨h1,h2⟩ := hh
      have hc := interval_three (show 0<(coeffs (.far::a)).p from (coeff_pos _).1) h1 h2
      refine ⟨.far::a,boundedWords_complete _ _ (by omega),?_⟩
      apply List.mem_cons.mpr
      right
      rw [if_pos ha1]
      simpa [prefixSumCandidates] using hc

#print axioms boundedWords_complete
#print axioms first_crossing
#print axioms arbitrary_feeder_roster
end BB6.Agent2F321WordAffine
