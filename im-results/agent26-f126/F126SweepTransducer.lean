import F126GapDrain

namespace BB6.Agent26F126SweepTransducer
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent26F126GapDrain

/-- The right buffer is nearest-head first; L and R may contain arbitrary data. -/
def frameA (L R : List Bool) : Z0 := ⟨0,L,[false,true,false]++R⟩
def frameF (L R : List Bool) : Z0 := ⟨5,L,[true,false]++R⟩

theorem sweepA (k : Nat) (L R : List Bool) :
    run0 p (8*k) (frameA (rep pair k++L) R) =
      some (frameA L (rep pair k++R)) := by
  have h (l r : List Bool) : run0 p 8 ⟨0,[]++pair++l,[false,true,false]++r⟩ =
      some ⟨0,[]++l,[false,true,false]++pair++r⟩ := by rfl
  simpa only [frameA,List.nil_append,List.append_assoc] using
    sweepL p 0 [] [false,true,false] pair pair 8 h k L R

theorem sweepF (k : Nat) (L R : List Bool) :
    run0 p (8*k) (frameF (rep pair k++L) R) =
      some (frameF L (rep pair k++R)) := by
  have h (l r : List Bool) : run0 p 8 ⟨5,[]++pair++l,[true,false]++r⟩ =
      some ⟨5,[]++l,[true,false]++pair++r⟩ := by rfl
  simpa only [frameF,List.nil_append,List.append_assoc] using
    sweepL p 5 [] [true,false] pair pair 8 h k L R

theorem singleA (L R : List Bool) :
    run0 p 7 (frameA (true::L) R) = some (frameF L (pair++R)) := by rfl

theorem singleF (L R : List Bool) :
    run0 p 1 (frameF (true::L) R) = some (frameA L R) := by rfl

private theorem commute_three (k : Nat) : rep pair k ++ one3 = one3 ++ rep pair k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep,List.append_assoc,ih]; rfl

theorem start_even (k : Nat) (L : List Bool) :
    run0 p (9+8*k) (rightBlank (one4++rep pair k++L)) =
      some (frameA L (one3++rep pair k)) := by
  have h : run0 p 9 (rightBlank (one4++rep pair k++L)) =
      some (frameA (rep pair k++L) one3) := by rfl
  have hs := sweepA k L one3
  rw [commute_three] at hs
  exact join0 h hs

theorem start_odd (k : Nat) (L : List Bool) :
    run0 p (8+8*k) (rightBlank (one3++rep pair k++L)) =
      some (frameF L (one3++rep pair k)) := by
  have h : run0 p 8 (rightBlank (one3++rep pair k++L)) =
      some (frameF (rep pair k++L) one3) := by rfl
  have hs := sweepF k L one3
  rw [commute_three] at hs
  exact join0 h hs

/-- Short-gap left scan atoms. Their remaining left tape is untouched. -/
theorem A1 (L R : List Bool) :
    run0 p 8 (frameA ([false,true,true,true]++L) R) =
      some (frameF L ([true,true,true,true,false]++R)) := by rfl

theorem A2 (L R : List Bool) :
    run0 p 10 (frameA ([false,false,true,true,true,true]++L) R) =
      some (frameF L ([true,true,true,false,true,true,false]++R)) := by rfl

theorem A3 (L R : List Bool) :
    run0 p 7 (frameA ([false,false,false,true,true]++L) R) =
      some (frameF L ([true,true,false,true,true,false]++R)) := by rfl

theorem F2 (L R : List Bool) :
    run0 p 8 (frameF ([false,false,true,true,true,true]++L) R) =
      some (frameF L ([true,true,true,true,true,false]++R)) := by rfl

theorem F3 (L R : List Bool) :
    run0 p 5 (frameF ([false,false,false,true,true]++L) R) =
      some (frameF L ([true,true,true,true,false]++R)) := by rfl

/-- F at a one-zero gap turns toward the right after consuming one left one. -/
theorem F1_turn (L R : List Bool) :
    run0 p 8 (frameF ([false,true]++L) R) =
      some ⟨0,[true,true,true,false]++L,R⟩ := by rfl

theorem A4_turn (L R : List Bool) :
    run0 p 14 (frameA (zero4++L) R) =
      some ⟨0,one6++L,true::R⟩ := by rfl

theorem F4_turn (L R : List Bool) :
    run0 p 8 (frameF (zero4++L) R) =
      some ⟨0,false::one5++L,R⟩ := by rfl

/-- The implicit infinite blank side is handled directly, without a padding axiom. -/
theorem Ablank_turn (R : List Bool) :
    run0 p 14 (frameA [] R) = some ⟨0,one6,true::R⟩ := by rfl

theorem Fblank_turn (R : List Bool) :
    run0 p 8 (frameF [] R) = some ⟨0,false::one5,R⟩ := by rfl

/-- A preserves the next run of ones; B erases it. -/
theorem A_right (k : Nat) (L R : List Bool) :
    run0 p k ⟨0,true::L,rep [true] k++R⟩ =
      some ⟨0,true::(rep [true] k++L),R⟩ := by
  have h (l r : List Bool) : run0 p 1 ⟨0,[true]++l,[]++[true]++r⟩ =
      some ⟨0,[true]++[true]++l,[]++r⟩ := by rfl
  simpa only [Nat.one_mul,List.nil_append,List.singleton_append,List.cons_append,List.append_assoc] using
    sweepR p 0 [true] [] [true] [true] 1 h k L R

theorem B_right (k : Nat) (L R : List Bool) :
    run0 p k ⟨1,true::L,rep [true] k++R⟩ =
      some ⟨1,true::(rep [false] k++L),R⟩ := by
  have h (l r : List Bool) : run0 p 1 ⟨1,[true]++l,[]++[true]++r⟩ =
      some ⟨1,[true]++[false]++l,[]++r⟩ := by rfl
  simpa only [Nat.one_mul,List.nil_append,List.singleton_append,List.cons_append,List.append_assoc] using
    sweepR p 1 [true] [] [true] [false] 1 h k L R

theorem A_separator (L R : List Bool) :
    run0 p 1 ⟨0,true::L,false::R⟩ = some ⟨0,false::true::L,R⟩ := by rfl

theorem A_end (L : List Bool) :
    run0 p 1 ⟨0,true::L,[]⟩ = some (rightBlank (true::L)) := by rfl

/-- B consumes a run of k+2 ones and converts it to k zeros.
    The original separator becomes a one before the remaining right tape. -/
theorem B_convert (k : Nat) (L R : List Bool) :
    run0 p (k+6) ⟨0,false::L,true::true::(rep [true] k++false::R)⟩ =
      some ⟨0,true::true::(rep [false] k++true::L),true::R⟩ := by
  have h0 : run0 p 1 ⟨0,false::L,true::true::(rep [true] k++false::R)⟩ =
      some ⟨1,true::true::L,true::(rep [true] k++false::R)⟩ := by rfl
  have h1 : run0 p 1 ⟨1,true::true::L,true::(rep [true] k++false::R)⟩ =
      some ⟨1,true::false::true::L,rep [true] k++false::R⟩ := by rfl
  have h2 := B_right k (false::true::L) (false::R)
  have h3 : run0 p 4 ⟨1,true::(rep [false] k++false::true::L),false::R⟩ =
      some ⟨0,true::true::(rep [false] k++true::L),true::R⟩ := by
    have he : rep [false] k ++ [false] = false :: rep [false] k := by
      simp only [rep_snoc,List.singleton_append]
    have he' : rep [false] k ++ false::true::L = false::(rep [false] k++true::L) := by
      simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using congrArg (· ++ true::L) he
    rw [he']; rfl
  have h := join0 (join0 (join0 h0 h1) h2) h3
  simpa only [show 1+1+k+4=k+6 by omega] using h

theorem B_end (k : Nat) (L : List Bool) :
    run0 p (k+6) ⟨0,false::L,true::true::rep [true] k⟩ =
      some ⟨0,true::true::(rep [false] k++true::L),[true]⟩ := by
  have h0 : run0 p 1 ⟨0,false::L,true::true::rep [true] k⟩ =
      some ⟨1,true::true::L,true::rep [true] k⟩ := by rfl
  have h1 : run0 p 1 ⟨1,true::true::L,true::rep [true] k⟩ =
      some ⟨1,true::false::true::L,rep [true] k⟩ := by rfl
  have h2 := B_right k (false::true::L) []
  have h3 : run0 p 4 ⟨1,true::(rep [false] k++false::true::L),[]⟩ =
      some ⟨0,true::true::(rep [false] k++true::L),[true]⟩ := by
    have he : rep [false] k ++ [false] = false :: rep [false] k := by
      simp only [rep_snoc,List.singleton_append]
    have he' : rep [false] k ++ false::true::L = false::(rep [false] k++true::L) := by
      simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using congrArg (· ++ true::L) he
    rw [he']; rfl
  rw [List.append_nil] at h2
  have h := join0 (join0 (join0 h0 h1) h2) h3
  simpa only [show 1+1+k+4=k+6 by omega] using h

#print axioms sweepA
#print axioms sweepF
#print axioms singleA
#print axioms singleF
#print axioms start_even
#print axioms start_odd
#print axioms A1
#print axioms A2
#print axioms A3
#print axioms F2
#print axioms F3
#print axioms F1_turn
#print axioms A4_turn
#print axioms F4_turn
#print axioms Ablank_turn
#print axioms Fblank_turn
#print axioms A_right
#print axioms B_right
#print axioms A_separator
#print axioms A_end
#print axioms B_convert
#print axioms B_end

end BB6.Agent26F126SweepTransducer
