import PairedGapPeriodic
import PairedGapNegativeRepair
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

/-- Counted inner terminal crossing on an A carry with at least two
    alternating blocks. The opaque right exterior is unchanged. -/
theorem nscan_terminalJ_A (v : Variant) (m : Nat) :
    ScanN v A (true :: xs (m+2)) jCont (8*m+63) A (gapWord 6 [] m) := by
  have h1 := nscan_A0 v (true :: xs (m+2))
  change ScanN v A (true :: xs (m+2)) [false] 1 B
    (gapWord 0 [] (m+2)) at h1
  have h2 := nscan_B0 v 0 [] (m+1)
  have h3 := nscan_C1 v 3 [] m
  have h4 := nscan_A1 v (gapWord 5 [] m)
  have h5 := nscan_C0 v (false :: gapWord 5 [] m)
  have h := ScanN.cat v (ScanN.cat v (ScanN.cat v (ScanN.cat v h1 h2) h3) h4) h5
  simp only [sepCost] at h
  rw [show 1+(4*(0+1)+(19+4*(m+1)))+
      (4*3+(19+4*m)+2)+1+1=8*m+63 by omega] at h
  exact h

theorem nscan_terminalJ_B (v : Variant) (m : Nat) :
    ScanN v B (true :: xs m) jCont (8*m+27) B (gapWord 0 [] (m+4)) := by
  have h1 : ScanN v B (true :: xs m) [false] (4*(m+1)+3)
      C (xs (m+2)) := exit_B_alt v (m+1)
  have h2 := nscan_C0 v (xs (m+2))
  have h3 := nscan_A1 v (true :: xs (m+2))
  have h4 : ScanN v C (xs (m+3)) [true] (4*(m+3)+5)
      A (true :: xs (m+4)) := exit_C_alt v (m+3)
  have h5 := nscan_A0 v (true :: xs (m+4))
  have h := ScanN.cat v (ScanN.cat v (ScanN.cat v (ScanN.cat v h1 h2) h3) h4) h5
  rw [show 4*(m+1)+3+1+1+(4*(m+3)+5)+1=8*m+27 by omega] at h
  exact h

/-- Exact outer continuation of the short positive terminal gap.
    A-return: two positive separators of gap six, no negative defect. -/
theorem nscan_shortPair_A (v : Variant) (m : Nat) :
    ScanN v A (gapWord 6 [] (m+2)) [false,false,true,true]
      (134+8*m) C (sepWord 6 [4] m) := by
  have h1 := nscan_A0 v (gapWord 6 [] (m+2))
  change ScanN v A (gapWord 6 [] (m+2)) [false] 1 B
    (gapWord 0 [4] (m+2)) at h1
  have h2 := nscan_B0 v 0 [4] (m+1)
  have h3 := nscan_C1 v 3 [4] m
  have h4 := nscan_A1 v (gapWord 5 [4] m)
  have h := ScanN.cat v (ScanN.cat v (ScanN.cat v h1 h2) h3) h4
  simp only [sepCost] at h
  rw [show 1+(4*(0+1)+(20+4*4+(19+4*(m+1))))+
      (4*3+(20+4*4+(19+4*m))+2)+1=134+8*m by omega] at h
  exact h

/-- B-return: the same outer continuation eliminates the short
    terminal pair in favor of a singleton with one gap of six. -/
theorem nscan_shortPair_B (v : Variant) (m : Nat) :
    ScanN v B (gapWord 0 [] (m+4)) [false,false,true,true]
      (82+8*m) A (gapWord 6 [] (m+2)) := by
  have h1 := nscan_B0 v 0 [] (m+3)
  have h2 := nscan_C0 v (sepWord 3 [] (m+3))
  have h3 := nscan_A1 v (gapWord 3 [] (m+3))
  change ScanN v A (gapWord 3 [] (m+3)) [true] 1 C
    (sepWord 4 [] (m+3)) at h3
  have h4 := nscan_C1 v 4 [] (m+2)
  have h := ScanN.cat v (ScanN.cat v (ScanN.cat v h1 h2) h3) h4
  simp only [sepCost] at h
  rw [show 4*(0+1)+(19+4*(m+3))+1+1+
      (4*4+(19+4*(m+2))+2)=82+8*m by omega] at h
  exact h

def shortPairInput (b : Nat) : List Bool := xs 2 ++ (j ++ (xs b ++ [true]))

/-- D-phase terminal suffix [2,b+2], A-carry branch. This is
    uniform in b and the complete unexamined right exterior. -/
theorem shortPairD_A (v : Variant) (b m c : Nat)
    (hc : carry v b = ⟨true,m+4,c⟩) :
    RightExit v D (shortPairInput b) (c+16*m+222) C (sepWord 6 [4] m) := by
  intro R
  let W := xs b ++ [true]
  let P : List Bool := [false,false,true,true]
  have h0 : run v 4 (lc D (shortPairInput b) R) =
      some (lc B (j++W) (P++R)) := by rfl
  have h1 : run v 5 (lc B (j++W) (P++R)) =
      some (lc B W (jCont++(P++R))) := by rfl
  have h2 := carry_right_exit v b
  rw [hc] at h2
  change RightExit v B W c A (true :: xs (m+4)) at h2
  have h3 := nscan_terminalJ_A v (m+2) (P++R)
  have h4 := nscan_shortPair_A v m R
  have h := chain v (chain v (chain v (chain v h0 h1) (h2 (jCont++(P++R)))) h3) h4
  rw [show 4+5+c+(8*(m+2)+63)+(134+8*m)=c+16*m+222 by omega] at h
  exact h

theorem shortPairD_B (v : Variant) (b m c : Nat)
    (hc : carry v b = ⟨false,m,c⟩) :
    RightExit v D (shortPairInput b) (c+16*m+118) A (gapWord 6 [] (m+2)) := by
  intro R
  let W := xs b ++ [true]
  let P : List Bool := [false,false,true,true]
  have h0 : run v 4 (lc D (shortPairInput b) R) =
      some (lc B (j++W) (P++R)) := by rfl
  have h1 : run v 5 (lc B (j++W) (P++R)) =
      some (lc B W (jCont++(P++R))) := by rfl
  have h2 := carry_right_exit v b
  rw [hc] at h2
  change RightExit v B W c B (true :: xs m) at h2
  have h3 := nscan_terminalJ_B v m (P++R)
  have h4 := nscan_shortPair_B v m R
  have h := chain v (chain v (chain v (chain v h0 h1) (h2 (jCont++(P++R)))) h3) h4
  rw [show 4+5+c+(8*m+27)+(82+8*m)=c+16*m+118 by omega] at h
  exact h

theorem carry_A_succ_ge_four (v : Variant) (b : Nat)
    (h : (carry v (b+1)).isA = true) : 4 ≤ (carry v (b+1)).m := by
  have hm := carry_m_pos v b
  cases hc : carry v b with
  | mk s m c =>
    rw [hc] at hm
    rw [carry,hc] at h ⊢
    cases s with
    | true => simp [Carry.next] at h
    | false =>
      simp only [Carry.next,Bool.false_eq_true,ite_false] at h ⊢
      change 0 < m at hm
      omega

def shortPairCost (v : Variant) (b : Nat) : Nat :=
  let c := carry v b
  c.cost + 16*c.m + if c.isA then 158 else 118

def shortPairState (v : Variant) (b : Nat) : Q := if (carry v b).isA then C else A

def shortPairWord (v : Variant) (b : Nat) : List Bool :=
  let c := carry v b
  if c.isA then sepWord 6 [4] (c.m-4) else gapWord 6 [] (c.m+2)

/-- All terminal pairs [2,b+2] with b positive, all three variants,
    all exterior words, with exact cost and no rank expansion. -/
theorem shortPairD_all_audit (v : Variant) (b : Nat) (hb : 0 < b) :
    RightExit v D (shortPairInput b) (shortPairCost v b)
      (shortPairState v b) (shortPairWord v b) := by
  cases hc : carry v b with
  | mk s m c =>
    cases s with
    | false =>
      simpa only [shortPairCost,shortPairState,shortPairWord,hc,
        Bool.false_eq_true,ite_false] using shortPairD_B v b m c hc
    | true =>
      have hm : 4 ≤ m := by
        cases b with
        | zero => omega
        | succ b =>
          have h := carry_A_succ_ge_four v b (by rw [hc])
          rw [hc] at h
          exact h
      have hh := shortPairD_A v b (m-4) c (by rw [hc]; congr 1; omega)
      simp only [shortPairCost,shortPairState,shortPairWord,hc,ite_true]
      rw [show c+16*m+158=c+16*(m-4)+222 by omega]
      exact hh

theorem shortPairInput_eq (b : Nat) : shortPairInput b = gaps [0,b] := by
  simp only [shortPairInput,gaps,gap_eq,j_eq,List.append_nil,List.append_assoc,
    List.singleton_append]
  rfl

/-- A terminal short pair can now be removed after an arbitrary positive
    prefix. The remaining reverse code is explicit, rather than a
    potentially huge primitive simulation of the terminal pair. -/
theorem shortPair_section_audit (v : Variant) (gs : List Nat) (b : Nat)
    (hb : 0 < b) :
    run v (3+leftCost gs+shortPairCost v b) (sectionCfg (gs++[0,b]) 0) =
      some (rc (shortPairState v b) (shortPairWord v b) (revCodes gs++finish)) := by
  have h0 : run v 3 (sectionCfg (gs++[0,b]) 0) =
      some (lc D (gaps gs++shortPairInput b) finish) := by
    rw [shortPairInput_eq]
    simp only [sectionCfg,xs,List.append_nil,gaps_append,List.append_assoc]
    rfl
  exact chain v (chain v h0 (left_gaps v gs (shortPairInput b) finish))
    (shortPairD_all_audit v b hb (revCodes gs++finish))

#print axioms shortPairD_A
#print axioms shortPairD_B
#print axioms shortPairD_all_audit
#print axioms shortPair_section_audit
end BB6.Agent43.PairedGapSweep
