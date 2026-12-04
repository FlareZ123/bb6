import PairedGapProtected
import PairedGapReentry
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

/-- Counted scan of a specified right prefix, uniformly in its exterior tail. -/
def Scan (v : Variant) (q : Q) (U P : List Bool) (p : Q) (Z : List Bool) : Prop :=
  ∃ n : Nat, ∀ R : List Bool, run v n (rc q U (P ++ R)) = some (rc p Z R)

theorem Scan.cell (v : Variant) {q p : Q} {b : Bool} {U Z : List Bool} {n : Nat}
    (h : RightExit v q (b :: U) n p Z) :
    Scan v q U [b] p Z := by
  refine ⟨n, ?_⟩
  intro R
  exact h R

theorem Scan.cat (v : Variant) {q p t : Q} {U P Z S V : List Bool}
    (h₁ : Scan v q U P p Z) (h₂ : Scan v p Z S t V) :
    Scan v q U (P ++ S) t V := by
  obtain ⟨n, hn⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  refine ⟨n+m, ?_⟩
  intro R
  simpa only [List.append_assoc] using chain v (hn (S ++ R)) (hm R)

theorem scan_A0 (v : Variant) (U : List Bool) : Scan v A U [false] B (true::U) :=
  ⟨1, fun _ => rfl⟩
theorem scan_A1 (v : Variant) (U : List Bool) : Scan v A U [true] C (false::U) :=
  ⟨1, fun _ => rfl⟩
theorem scan_C0 (v : Variant) (U : List Bool) : Scan v C U [false] A (true::U) :=
  ⟨1, fun _ => rfl⟩
theorem scan_B1_head1 (v : Variant) (U : List Bool) :
    Scan v B (true::U) [true] B (true::false::U) := by
  exact Scan.cell v (exit_B_11 v U)

theorem scan_wrapX (v : Variant) {W U Z : List Bool} {n : Nat} {p q : Q}
    (h : RightExit v B W n p U) (s : Scan v p U x q Z) :
    ∃ m : Nat, RightExit v B (x ++ W) m q Z := by
  obtain ⟨k, hk⟩ := s
  refine ⟨2+n+k, ?_⟩
  intro R
  have h1 : run v 2 (lc B (x ++ W) R) = some (lc B W (x ++ R)) := by rfl
  exact chain v (chain v h1 (h (x ++ R))) (hk R)

abbrev jCont : List Bool := [false,false,true,true,false]

theorem scan_wrapJ (v : Variant) {W U Z : List Bool} {n : Nat} {p q : Q}
    (h : RightExit v B W n p U) (s : Scan v p U jCont q Z) :
    ∃ m : Nat, RightExit v B (j ++ W) m q Z := by
  obtain ⟨k, hk⟩ := s
  refine ⟨5+n+k, ?_⟩
  intro R
  have h1 : run v 5 (lc B (j ++ W) R) = some (lc B W (jCont ++ R)) := by rfl
  exact chain v (chain v h1 (h (jCont ++ R))) (hk R)

theorem jOut_eq : jOut = xs 2 ++ [true] := rfl
theorem j_eq : j = true :: xs 2 := rfl

/-- One internal residual separator with a nonempty alternating suffix. -/
theorem exit_B_split (v : Variant) (a b : Nat) :
    RightExit v B (xs a ++ true :: xs (b+1)) (4*(a+b)+19)
      C (xs a ++ jOut ++ xs b) := by
  induction a with
  | zero =>
    cases b with
    | zero => exact exit_B_short v
    | succ b =>
      have h := exit_B_jC v (exit_B_alt v b)
      change RightExit v B (j ++ xs b) (4*b+3+20) C (jOut ++ xs (b+1)) at h
      rw [show 4*(0+(b+1))+19=4*b+3+20 by omega]
      simpa only [xs, List.nil_append, j_eq, List.cons_append] using h
  | succ a ih =>
    have h := exit_B_xC v ih
    rw [show 4*(a+1+b)+19=4*(a+b)+19+4 by omega]
    simpa only [xs, List.cons_append, List.append_assoc, List.nil_append] using h

/-- The nonzero-defect normal form 1 X^a 1 X^b, including a leading double. -/
def oneWord (a b : Nat) : List Bool := true :: (xs a ++ true :: xs b)

theorem oneWord_B0 (v : Variant) (a b : Nat) :
    Scan v B (oneWord a (b+1)) [false] C (xs (a+1) ++ jOut ++ xs b) := by
  apply Scan.cell v (n := 4*(a+1+b)+19)
  simpa only [oneWord, xs, List.cons_append] using exit_B_split v (a+1) b

theorem oneWord_C1 (v : Variant) (a b : Nat) :
    Scan v C (xs a ++ jOut ++ xs (b+1)) [true] A (oneWord (a+4) b) := by
  have h := exit_B_split v (a+2) b
  have hin : xs a ++ jOut ++ xs (b+1) = xs (a+2) ++ true :: xs (b+1) := by
    rw [jOut_eq, ← List.append_assoc, xs_add]
    simp
  have hout : true :: (xs (a+2) ++ jOut ++ xs b) = oneWord (a+4) b := by
    rw [jOut_eq, ← List.append_assoc, xs_add]
    simp [oneWord, List.append_assoc, show a+2+2=a+4 by omega]
  have hr := exit_C_from_BC v h
  rw [← hin, hout] at hr
  exact Scan.cell v hr

theorem oneWord_X_B_long (v : Variant) (a b : Nat) :
    Scan v B (oneWord a (b+2)) x A (oneWord (a+5) b) := by
  have h1 := oneWord_B0 v a (b+1)
  have h2 := oneWord_C1 v (a+1) b
  exact Scan.cat v h1 h2

/-- After a terminal carry returning A or B, read a zero. The result is a
    leading double or a wholly alternating C word, respectively. -/
theorem scan_terminal_zero (v : Variant) (k : Nat) :
    ∃ p Z, Scan v (carry v k).state (true :: xs (carry v k).m) [false] p Z ∧
      ((∃ m, p = B ∧ Z = oneWord 0 m) ∨ (∃ m, p = C ∧ Z = xs m)) := by
  cases hc : carry v k with
  | mk isA m cost =>
    cases isA with
    | true =>
      refine ⟨B, oneWord 0 m, ?_, Or.inl ⟨m,rfl,rfl⟩⟩
      exact scan_A0 v (true :: xs m)
    | false =>
      refine ⟨C, xs (m+2), ?_, Or.inr ⟨m+2,rfl,rfl⟩⟩
      exact Scan.cell v (exit_B_alt v (m+1))

/-- The C1 reentry into a terminal code consumes its written zero on return. -/
theorem scan_C1_terminal (v : Variant) (k : Nat) :
    ∃ p Z, Scan v C (xs k ++ [true]) [true] p Z ∧
      ((∃ m, p = B ∧ Z = oneWord 0 m) ∨ (∃ m, p = C ∧ Z = xs m)) := by
  obtain ⟨p,Z,⟨m,hm⟩,hp⟩ := scan_terminal_zero v k
  refine ⟨p,Z,⟨1+(carry v k).cost+m, ?_⟩,hp⟩
  intro R
  have h1 : run v 1 (rc C (xs k ++ [true]) ([true] ++ R)) =
      some (lc B (xs k ++ [true]) (false :: R)) := by rfl
  exact chain v (chain v h1 (carry_right_exit v k (false :: R))) (hm R)

theorem carry_m_pos (v : Variant) (k : Nat) : 0 < (carry v k).m := by
  induction k with
  | zero => cases v <;> decide
  | succ k ih =>
    cases hc : carry v k with
    | mk isA m cost =>
      rw [carry, hc]
      cases isA <;> simp [Carry.next]

/-- Result shapes for one crossing in a terminal carry. The exceptional
    B word is a leading zero defect, not an ordinary one separator. -/
inductive OneResult where
  | a (l r : Nat)
  | b (l r : Nat)
  | z (m : Nat)
  | c (m : Nat)
deriving Repr

def OneResult.state : OneResult → Q
  | .a .. => A
  | .b .. | .z .. => B
  | .c .. => C

def OneResult.word : OneResult → List Bool
  | .a l r | .b l r => oneWord l r
  | .z m => true :: false :: xs (m+1)
  | .c m => xs m

theorem scan_C1_split (v : Variant) (a b : Nat) :
    Scan v C (xs a ++ true :: xs (b+1)) [true] A (oneWord (a+2) b) := by
  have h := exit_C_from_BC v (exit_B_split v a b)
  have he : true :: (xs a ++ jOut ++ xs b) = oneWord (a+2) b := by
    rw [jOut_eq, ← List.append_assoc, xs_add]
    simp [oneWord, List.append_assoc]
  rw [he] at h
  exact Scan.cell v h

theorem oneResult_X (v : Variant) (r : OneResult) :
    ∃ t : OneResult, Scan v r.state r.word x t.state t.word := by
  cases r with
  | a l r =>
    refine ⟨.b (l+1) r, ?_⟩
    exact Scan.cat v (scan_A0 v (oneWord l r))
      (scan_B1_head1 v (oneWord l r))
  | c m =>
    refine ⟨.c (m+1), 2, ?_⟩
    intro R
    rfl
  | b l r =>
    cases r with
    | zero =>
      have h := carry_right_exit v (l+1)
      cases hc : carry v (l+1) with
      | mk isA m cost =>
        rw [hc] at h
        have h1 : Scan v B (oneWord l 0) [false]
            (Carry.state ⟨isA,m,cost⟩) (true :: xs m) := by
          apply Scan.cell v (n := cost)
          simpa only [oneWord, xs, List.cons_append, List.append_nil] using h
        cases isA with
        | true =>
          refine ⟨.c (m+1), ?_⟩
          exact Scan.cat v h1 (scan_A1 v (true :: xs m))
        | false =>
          have hm := carry_m_pos v (l+1)
          rw [hc] at hm
          cases m with
          | zero => simp at hm
          | succ m =>
            refine ⟨.z m, ?_⟩
            exact Scan.cat v h1 (scan_B1_head1 v (xs (m+1)))
    | succ r =>
      cases r with
      | zero =>
        have h1 := oneWord_B0 v l 0
        have he : xs (l+1) ++ jOut ++ xs 0 = xs (l+3) ++ [true] := by
          rw [jOut_eq, ← List.append_assoc, xs_add]
          simp [xs, show l+1+2=l+3 by omega]
        rw [he] at h1
        obtain ⟨q,Z,h2,hh⟩ := scan_C1_terminal v (l+3)
        rcases hh with ⟨m,rfl,rfl⟩ | ⟨m,rfl,rfl⟩
        · exact ⟨.b 0 m, Scan.cat v h1 h2⟩
        · exact ⟨.c m, Scan.cat v h1 h2⟩
      | succ r => exact ⟨.a (l+5) r, oneWord_X_B_long v l r⟩
  | z m =>
    have h := exit_B_xC v (exit_B_00 v (true :: xs m))
    have h1 : Scan v B (OneResult.word (.z m)) [false]
        C (xs 2 ++ true :: xs m) := Scan.cell v h
    cases m with
    | zero =>
      obtain ⟨q,Z,h2,hh⟩ := scan_C1_terminal v 2
      rcases hh with ⟨k,rfl,rfl⟩ | ⟨k,rfl,rfl⟩
      · exact ⟨.b 0 k, Scan.cat v h1 h2⟩
      · exact ⟨.c k, Scan.cat v h1 h2⟩
    | succ m =>
      exact ⟨.a 4 m, Scan.cat v h1 (scan_C1_split v 2 m)⟩

theorem scan_J_alt_B (v : Variant) (m : Nat) :
    Scan v B (true :: xs m) jCont B (oneWord 0 (m+4)) := by
  have h1 : Scan v B (true :: xs m) [false] C (xs (m+2)) :=
    Scan.cell v (exit_B_alt v (m+1))
  have h2 := scan_C0 v (xs (m+2))
  have h3 := scan_A1 v (true :: xs (m+2))
  have h4 : Scan v C (xs (m+3)) [true] A (true :: xs (m+4)) :=
    Scan.cell v (exit_C_alt v (m+3))
  have h5 := scan_A0 v (true :: xs (m+4))
  exact Scan.cat v (Scan.cat v (Scan.cat v (Scan.cat v h1 h2) h3) h4) h5

theorem scan_J_alt_A_long (v : Variant) (m : Nat) :
    Scan v A (true :: xs (m+2)) jCont A (oneWord 6 m) := by
  have h1 := scan_A0 v (true :: xs (m+2))
  have h2 := oneWord_B0 v 0 (m+1)
  have h3 := oneWord_C1 v 1 m
  have h4 := scan_A1 v (oneWord 5 m)
  have h5 := scan_C0 v (false :: oneWord 5 m)
  exact Scan.cat v (Scan.cat v (Scan.cat v (Scan.cat v h1 h2) h3) h4) h5

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem scan_J_alt_A_short (v : Variant) :
    ∃ t : OneResult, Scan v A (true :: xs 1) jCont t.state t.word := by
  cases v with
  | RA => exact ⟨.b 0 9,149,fun _ => rfl⟩
  | LB => exact ⟨.b 0 11,193,fun _ => rfl⟩
  | RD => exact ⟨.c 11,175,fun _ => rfl⟩

theorem oneCross_base (v : Variant) (b : Nat) :
    ∃ (n : Nat) (r : OneResult), RightExit v B (j ++ (xs b ++ [true])) n r.state r.word := by
  have h := carry_right_exit v b
  cases hc : carry v b with
  | mk isA m cost =>
    rw [hc] at h
    cases isA with
    | false =>
      obtain ⟨n,hn⟩ := scan_wrapJ v h (scan_J_alt_B v m)
      exact ⟨n,.b 0 (m+4),hn⟩
    | true =>
      have hm := carry_m_pos v b
      rw [hc] at hm
      cases m with
      | zero => simp at hm
      | succ m =>
        cases m with
        | zero =>
          obtain ⟨r,hr⟩ := scan_J_alt_A_short v
          obtain ⟨n,hn⟩ := scan_wrapJ v h hr
          exact ⟨n,r,hn⟩
        | succ m =>
          obtain ⟨n,hn⟩ := scan_wrapJ v h (scan_J_alt_A_long v m)
          exact ⟨n,.a 6 m,hn⟩

/-- All terminal codes with one crossing, with no bound on either X run.
    The returned shape has at most one defect; all ordinary transitions
    are certified by a counted RightExit uniformly in the opposite tape. -/
theorem oneCross_right_exit (v : Variant) (a b : Nat) :
    ∃ (n : Nat) (r : OneResult),
      RightExit v B (xs a ++ j ++ xs b ++ [true]) n r.state r.word := by
  induction a with
  | zero =>
    simpa only [xs, List.nil_append, List.append_assoc] using oneCross_base v b
  | succ a ih =>
    obtain ⟨n,r,hr⟩ := ih
    obtain ⟨t,ht⟩ := oneResult_X v r
    obtain ⟨m,hm⟩ := scan_wrapX v hr ht
    refine ⟨m,t,?_⟩
    simpa only [xs, List.cons_append, List.nil_append, List.append_assoc] using hm

#print axioms exit_B_split
#print axioms oneResult_X
#print axioms oneCross_right_exit
end BB6.Agent43.PairedGapSweep
