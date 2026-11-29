import PaddedMacroCounter
import FARCheck
import WeightedTNF
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent43.Raw54RootOneRF.PairedSweep
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay BB6Coverage.Agent50Zipper

def p : PartialMachine := FAR.fromCodes [7,22,11,24,13,17,14,16,7,23,3,20]
-- 1RB1LF_1RC---_0RD0RE_1LD0LE_1RB1RF_1RA0LF

def bits (s : String) : List Bool := s.toList.map (· == '1')
abbrev I : List Bool := [true]
abbrev II : List Bool := [true,true]
abbrev IIII : List Bool := [true,true,true,true]
abbrev VIII : List Bool := List.replicate 8 true
abbrev zeros (n : Nat) : List Bool := List.replicate n false
abbrev P : List Bool := bits "0011000000011"
abbrev U : List Bool := bits "00011"
abbrev UR : List Bool := bits "00110"
abbrev F : List Bool := bits "011"
abbrev M : List Bool := bits "110"
abbrev W : List Bool := bits "11110"
abbrev ZB : List Bool := VIII
abbrev N : List Bool := bits "11111110"
abbrev Y10 : List Bool := bits "11111111110"
abbrev Y13 : List Bool := bits "11111111111110"
abbrev T3 : List Bool := bits "0001111"
abbrev T3tail : List Bool := bits "001111"
abbrev A0 (L R : List Bool) : Z0 := ⟨0,false::L,R⟩
abbrev A1 (L R : List Bool) : Z0 := ⟨0,true::L,R⟩
abbrev E0 (L R : List Bool) : Z0 := ⟨4,false::false::L,R⟩

theorem setup (L R : List Bool) : run0 p 24 (A0 (I++L) (P++R)) = some (A0 (M++ZB++L) (F++R)) := by rfl
theorem fwdOne (L R : List Bool) : run0 p 5 (A0 (M++L) (F++U++R)) = some (A0 (M++W++L) (F++R)) := by rfl
theorem bwdOne (L R : List Bool) : run0 p 17 (A1 (N++W++L) (I++R)) = some (A1 (N++L) (I++U++R)) := by rfl
theorem eOne (L R : List Bool) : run0 p 7 (E0 L (UR++R)) = some (E0 (W++L) R) := by rfl
theorem turn (L R : List Bool) : run0 p 27 (A0 (M++L) (F++zeros 5++R)) = some (A1 (N++L) (I++II++R)) := by rfl
theorem finish (L R : List Bool) : run0 p 43 (A1 (N++ZB++zeros 2++L) (I++R)) = some (A0 (I++L) (P++U++R)) := by rfl
theorem mid7 (L R : List Bool) : run0 p 27 (A0 (M++L) (F++II++zeros 7++II++R)) = some (A0 (M++Y10++L) (F++R)) := by rfl
theorem mid4 (L R : List Bool) : run0 p 32 (A0 (M++L) (F++II++zeros 4++II++false::R)) = some (E0 (Y13++L) R) := by rfl
theorem pop10 (L R : List Bool) : run0 p 40 (A1 (N++Y10++W++L) (I++R)) = some (A1 (N++L) (I++zeros 9++II++U++R)) := by rfl
theorem pop13 (L R : List Bool) : run0 p 43 (A1 (N++Y13++W++L) (I++R)) = some (A1 (N++L) (I++zeros 12++II++U++R)) := by rfl
theorem turn3 (L R : List Bool) : run0 p 77 (A0 (M++L) (F++T3++zeros 9++R)) = some (A1 (N++L) (I++zeros 9++IIII++R)) := by rfl
theorem eTurn (L R : List Bool) : run0 p 19 (E0 L (T3tail++zeros 2++R)) = some (A1 (N++L) (I++R)) := by rfl
theorem eNine (L R : List Bool) : run0 p 59 (E0 (W++W++L) (zeros 8++IIII++R)) = some (A1 (N++L) (I++zeros 6++VIII++R)) := by rfl
theorem eEnd (L R : List Bool) : run0 p 102 (E0 (W++L) (T3tail++zeros 1++VIII++zeros 9++R)) = some (A1 (N++L) (I++zeros 17++IIII++R)) := by rfl

theorem fwd (n : Nat) (L R : List Bool) : run0 p (5*n) (A0 (M++L) (F++rep U n++R)) = some (A0 (M++rep W n++L) (F++R)) := by
  exact sweepR p 0 (false::M) F U W 5 fwdOne n L R
theorem bwd (n : Nat) (L R : List Bool) : run0 p (17*n) (A1 (N++rep W n++L) (I++R)) = some (A1 (N++L) (I++rep U n++R)) := by
  exact sweepL p 0 (true::N) I W U 17 bwdOne n L R
theorem eSweep (n : Nat) (L R : List Bool) : run0 p (7*n) (E0 L (rep UR n++R)) = some (E0 (rep W n++L) R) := by
  exact sweepR p 4 [false,false] [] UR W 7 eOne n L R

theorem rotateU (n : Nat) (R : List Bool) : rep U n++false::R = false::(rep UR n++R) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep,List.append_assoc,ih]
    rfl

theorem startF (a : Nat) (L R : List Bool) :
    run0 p (24+5*a) (A0 (I++L) (P++rep U a++R)) = some (A0 (M++rep W a++ZB++L) (F++R)) := by
  have h := join0 (setup L (rep U a++R)) (fwd a (ZB++L) R)
  simpa only [List.append_assoc] using h

theorem finishB (a : Nat) (L R : List Bool) :
    run0 p (17*a+43) (A1 (N++rep W a++ZB++zeros 2++L) (I++R)) = some (A0 (I++L) (P++rep U (a+1)++R)) := by
  have h := join0 (bwd a (ZB++zeros 2++L) R) (finish L (rep U a++R))
  simpa only [rep,List.append_assoc] using h

theorem gap (a : Nat) (L R : List Bool) :
    run0 p (94+22*a) (A0 (I++zeros 2++L) (P++rep U a++zeros 5++R)) =
      some (A0 (I++L) (P++rep U (a+1)++II++R)) := by
  have h := join0 (startF a (zeros 2++L) (zeros 5++R)) (by simpa only [List.append_assoc] using turn (rep W a++ZB++zeros 2++L) R)
  have g := join0 h (by simpa only [rep,List.append_assoc] using finishB a L (II++R))
  rw [show 94+22*a=(24+5*a)+27+(17*a+43) by omega]
  simpa only [rep,List.append_assoc] using g

-- The inner forward and backward sweeps return through a special left
-- block which records the gap separating the two independent counters.
theorem start7 (a b : Nat) (L R : List Bool) :
    run0 p (51+5*a+5*b) (A0 (I++L) (P++rep U a++II++zeros 7++II++rep U b++R)) =
      some (A0 (M++rep W b++Y10++rep W a++ZB++L) (F++R)) := by
  have h := join0 (startF a L (II++zeros 7++II++rep U b++R)) (mid7 (rep W a++ZB++L) (rep U b++R))
  have g := join0 h (fwd b (Y10++rep W a++ZB++L) R)
  rw [show 51+5*a+5*b=(24+5*a)+27+5*b by omega]
  simpa only [rep,List.append_assoc] using g

theorem start4 (a b : Nat) (L R : List Bool) :
    run0 p (56+5*a+7*b) (A0 (I++L) (P++rep U a++II++zeros 4++II++rep U b++false::R)) =
      some (E0 (rep W b++Y13++rep W a++ZB++L) R) := by
  have h := startF a L (II++zeros 4++II++rep U b++false::R)
  have h' : run0 p (24+5*a) (A0 (I++L) (P++rep U a++II++zeros 4++II++rep U b++false::R)) =
    some (A0 (M++rep W a++ZB++L) (F++II++zeros 4++II++false::(rep UR b++R))) := by
    simpa only [List.append_assoc,rotateU b R] using h
  have g := join0 h' (mid4 (rep W a++ZB++L) (rep UR b++R))
  have j := join0 g (eSweep b (Y13++rep W a++ZB++L) R)
  rw [show 56+5*a+7*b=(24+5*a)+32+7*b by omega]
  simpa only [rep,List.append_assoc] using j

theorem end10 (a b : Nat) (L R : List Bool) :
    run0 p (83+17*b+17*a) (A1 (N++rep W b++Y10++rep W (a+1)++ZB++zeros 2++L) (I++R)) =
      some (A0 (I++L) (P++rep U (a+1)++zeros 9++II++rep U (b+1)++R)) := by
  have h := bwd b (Y10++rep W (a+1)++ZB++zeros 2++L) R
  have g := join0 h (pop10 (rep W a++ZB++zeros 2++L) (rep U b++R))
  have j := join0 g (finishB a L (zeros 9++II++U++rep U b++R))
  rw [show 83+17*b+17*a=17*b+40+(17*a+43) by omega]
  simpa only [rep,List.append_assoc] using j

theorem end13 (a b : Nat) (L R : List Bool) :
    run0 p (86+17*b+17*a) (A1 (N++rep W b++Y13++rep W (a+1)++ZB++zeros 2++L) (I++R)) =
      some (A0 (I++L) (P++rep U (a+1)++zeros 12++II++rep U (b+1)++R)) := by
  have h := bwd b (Y13++rep W (a+1)++ZB++zeros 2++L) R
  have g := join0 h (pop13 (rep W a++ZB++zeros 2++L) (rep U b++R))
  have j := join0 g (finishB a L (zeros 12++II++U++rep U b++R))
  rw [show 86+17*b+17*a=17*b+43+(17*a+43) by omega]
  simpa only [rep,List.append_assoc] using j

theorem long7 (a b : Nat) (L R : List Bool) :
    run0 p (166+22*a+22*b)
      (A0 (I++zeros 2++L) (P++rep U (a+1)++II++zeros 7++II++rep U b++zeros 5++R)) =
      some (A0 (I++L) (P++rep U (a+1)++zeros 9++II++rep U (b+1)++II++R)) := by
  have h := start7 (a+1) b (zeros 2++L) (zeros 5++R)
  have g := join0 h (by simpa only [rep,List.append_assoc] using turn (rep W b++Y10++rep W (a+1)++ZB++zeros 2++L) R)
  have j := join0 g (by simpa only [rep,List.append_assoc] using end10 a b L (II++R))
  rw [show 166+22*a+22*b=(51+5*(a+1)+5*b)+27+(83+17*b+17*a) by omega]
  simpa only [rep,List.append_assoc] using j

theorem short7 (a b : Nat) (L R : List Bool) :
    run0 p (216+22*a+22*b)
      (A0 (I++zeros 2++L) (P++rep U (a+1)++II++zeros 7++II++rep U b++T3++zeros 9++R)) =
      some (A0 (I++L) (P++rep U (a+1)++zeros 9++II++rep U (b+1)++zeros 9++IIII++R)) := by
  have h := start7 (a+1) b (zeros 2++L) (T3++zeros 9++R)
  have g := join0 h (by simpa only [rep,List.append_assoc] using turn3 (rep W b++Y10++rep W (a+1)++ZB++zeros 2++L) R)
  have j := join0 g (by simpa only [rep,List.append_assoc] using end10 a b L (zeros 9++IIII++R))
  rw [show 216+22*a+22*b=(51+5*(a+1)+5*b)+77+(83+17*b+17*a) by omega]
  simpa only [rep,List.append_assoc] using j

theorem ordinary4 (a b : Nat) (L R : List Bool) :
    run0 p (166+22*a+24*b)
      (A0 (I++zeros 2++L) (P++rep U (a+1)++II++zeros 4++II++rep U b++T3++zeros 2++R)) =
      some (A0 (I++L) (P++rep U (a+1)++zeros 12++II++rep U (b+1)++R)) := by
  have h := start4 (a+1) b (zeros 2++L) (T3tail++zeros 2++R)
  have g := join0 h (by simpa only [rep,List.append_assoc] using eTurn (rep W b++Y13++rep W (a+1)++ZB++zeros 2++L) R)
  have j := join0 g (by simpa only [rep,List.append_assoc] using end13 a b L R)
  rw [show 166+22*a+24*b=(56+5*(a+1)+7*b)+19+(86+17*b+17*a) by omega]
  simpa only [rep,List.append_assoc,show T3 = false::T3tail from rfl,show zeros 9 = false::zeros 8 from rfl,List.cons_append] using j

theorem nine4 (a b : Nat) (L R : List Bool) :
    run0 p (172+22*a+24*(b+2))
      (A0 (I++zeros 2++L) (P++rep U (a+1)++II++zeros 4++II++rep U (b+2)++zeros 9++IIII++R)) =
      some (A0 (I++L) (P++rep U (a+1)++zeros 12++II++rep U (b+1)++zeros 6++VIII++R)) := by
  have h := start4 (a+1) (b+2) (zeros 2++L) (zeros 8++IIII++R)
  have g := join0 h (by simpa only [rep,List.append_assoc] using eNine (rep W b++Y13++rep W (a+1)++ZB++zeros 2++L) R)
  have j := join0 g (by simpa only [rep,List.append_assoc] using end13 a b L (zeros 6++VIII++R))
  rw [show 172+22*a+24*(b+2)=(56+5*(a+1)+7*(b+2))+59+(86+17*b+17*a) by omega]
  simpa only [rep,List.append_assoc,show T3 = false::T3tail from rfl,show zeros 9 = false::zeros 8 from rfl,List.cons_append] using j

theorem end4 (a b : Nat) (L R : List Bool) :
    run0 p (232+22*a+24*(b+1))
      (A0 (I++zeros 2++L) (P++rep U (a+1)++II++zeros 4++II++rep U (b+1)++T3++zeros 1++VIII++zeros 9++R)) =
      some (A0 (I++L) (P++rep U (a+1)++zeros 12++II++rep U (b+1)++zeros 17++IIII++R)) := by
  have h := start4 (a+1) (b+1) (zeros 2++L) (T3tail++zeros 1++VIII++zeros 9++R)
  have g := join0 h (by simpa only [rep,List.append_assoc] using eEnd (rep W b++Y13++rep W (a+1)++ZB++zeros 2++L) R)
  have j := join0 g (by simpa only [rep,List.append_assoc] using end13 a b L (zeros 17++IIII++R))
  rw [show 232+22*a+24*(b+1)=(56+5*(a+1)+7*(b+1))+102+(86+17*b+17*a) by omega]
  simpa only [rep,List.append_assoc,show T3 = false::T3tail from rfl,show zeros 9 = false::zeros 8 from rfl,List.cons_append] using j

theorem zeros_add (a b : Nat) : zeros (a+b) = zeros a ++ zeros b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    simp only [List.replicate_succ,List.cons_append,ih]

theorem mergeU0 (b : Nat) (R : List Bool) : rep U (b+1)++II++R = rep U b++T3++R := by
  calc
    rep U (b+1)++II++R = (rep U b++U)++II++R := by rw [rep, rep_snoc]
    _ = rep U b++T3++R := by simp only [List.append_assoc]; rfl

theorem mergeU (b : Nat) (R : List Bool) : rep U (b+1)++(II++R) = rep U b++(T3++R) := by
  simpa only [List.append_assoc] using mergeU0 b R

theorem zeros_join (a b : Nat) (L : List Bool) : zeros a++(zeros b++L) = zeros (a+b)++L := by
  rw [zeros_add,List.append_assoc]

abbrev sect (a : Nat) (L R : List Bool) : Z0 := A0 (I++L) (P++rep U a++R)

theorem pair7long (a b : Nat) (L R : List Bool) :
    run0 p (260+44*a+22*b) (sect a (zeros 4++L) (zeros 12++II++rep U b++zeros 5++R)) =
      some (sect (a+1) L (zeros 9++II++rep U b++T3++R)) := by
  have h := gap a (zeros 2++L) (zeros 7++II++rep U b++zeros 5++R)
  have g := join0 h (by simpa only [List.append_assoc] using long7 a b L R)
  rw [show 260+44*a+22*b=(94+22*a)+(166+22*a+22*b) by omega]
  simpa only [sect,List.append_assoc,zeros_join,mergeU] using g

theorem pair7short (a b : Nat) (L R : List Bool) :
    run0 p (310+44*a+22*b) (sect a (zeros 4++L) (zeros 12++II++rep U b++T3++zeros 9++R)) =
      some (sect (a+1) L (zeros 9++II++rep U (b+1)++zeros 9++IIII++R)) := by
  have h := gap a (zeros 2++L) (zeros 7++II++rep U b++T3++zeros 9++R)
  have g := join0 h (by simpa only [List.append_assoc] using short7 a b L R)
  rw [show 310+44*a+22*b=(94+22*a)+(216+22*a+22*b) by omega]
  simpa only [sect,List.append_assoc,zeros_join,mergeU] using g

theorem pair4ordinary (a b : Nat) (L R : List Bool) :
    run0 p (260+44*a+24*b) (sect a (zeros 4++L) (zeros 9++II++rep U b++T3++zeros 2++R)) =
      some (sect (a+1) L (zeros 12++II++rep U (b+1)++R)) := by
  have h := gap a (zeros 2++L) (zeros 4++II++rep U b++T3++zeros 2++R)
  have g := join0 h (by simpa only [List.append_assoc] using ordinary4 a b L R)
  rw [show 260+44*a+24*b=(94+22*a)+(166+22*a+24*b) by omega]
  simpa only [sect,List.append_assoc,zeros_join,mergeU] using g

theorem pair4nine (a b : Nat) (L R : List Bool) :
    run0 p (266+44*a+24*(b+2)) (sect a (zeros 4++L) (zeros 9++II++rep U (b+2)++zeros 9++IIII++R)) =
      some (sect (a+1) L (zeros 12++II++rep U (b+1)++zeros 6++VIII++R)) := by
  have h := gap a (zeros 2++L) (zeros 4++II++rep U (b+2)++zeros 9++IIII++R)
  have g := join0 h (by simpa only [List.append_assoc] using nine4 a b L R)
  rw [show 266+44*a+24*(b+2)=(94+22*a)+(172+22*a+24*(b+2)) by omega]
  simpa only [sect,List.append_assoc,zeros_join,mergeU] using g

theorem pair4end (a b : Nat) (L R : List Bool) :
    run0 p (326+44*a+24*(b+1)) (sect a (zeros 4++L) (zeros 9++II++rep U (b+1)++T3++zeros 1++VIII++zeros 9++R)) =
      some (sect (a+1) L (zeros 12++II++rep U (b+1)++zeros 17++IIII++R)) := by
  have h := gap a (zeros 2++L) (zeros 4++II++rep U (b+1)++T3++zeros 1++VIII++zeros 9++R)
  have g := join0 h (by simpa only [List.append_assoc] using end4 a b L R)
  rw [show 326+44*a+24*(b+1)=(94+22*a)+(232+22*a+24*(b+1)) by omega]
  simpa only [sect,List.append_assoc,zeros_join,mergeU] using g

abbrev frontier (a b : Nat) (L R : List Bool) : Z0 := sect a L (zeros 12++II++rep U b++zeros 10++IIII++R)

theorem T3_join (R : List Bool) : T3++R = zeros 3++(IIII++R) := by rfl

theorem epoch (a b : Nat) (L R : List Bool) :
    run0 p (3596+352*a+184*b) (frontier a b (zeros 32++L) (zeros 18++R)) =
      some (frontier (a+8) (b+2) L R) := by
  have h1 := pair7long a b (zeros 28++L) (zeros 5++IIII++zeros 18++R)
  have h2 := pair4ordinary (a+1) b (zeros 24++L) (zeros 3++IIII++zeros 18++R)
  have h12 := join0 h1 (by simpa only [sect,List.append_assoc,zeros_join,mergeU] using h2)
  have h3 := pair7short (a+2) (b+1) (zeros 20++L) (zeros 9++R)
  have h123 := join0 h12 (by simpa only [sect,List.append_assoc,zeros_join,mergeU,T3_join] using h3)
  have h4 := pair4nine (a+3) b (zeros 16++L) (zeros 9++R)
  have h1234 := join0 h123 (by simpa only [sect,List.append_assoc,zeros_join,mergeU] using h4)
  have h5 := pair7long (a+4) (b+1) (zeros 12++L) (zeros 1++VIII++zeros 9++R)
  have h12345 := join0 h1234 (by simpa only [sect,List.append_assoc,zeros_join,mergeU] using h5)
  have h6 := pair4end (a+5) b (zeros 8++L) R
  have h123456 := join0 h12345 (by simpa only [sect,List.append_assoc,zeros_join,mergeU] using h6)
  have h7 := pair7long (a+6) (b+1) (zeros 4++L) (zeros 12++IIII++R)
  have h1234567 := join0 h123456 (by simpa only [sect,List.append_assoc,zeros_join,mergeU] using h7)
  have h8 := pair4ordinary (a+7) (b+1) L (zeros 10++IIII++R)
  have h := join0 h1234567 (by simpa only [sect,List.append_assoc,zeros_join,mergeU] using h8)
  rw [show 3596+352*a+184*b=(260+44*a+22*b)+(260+44*(a+1)+24*b)+(310+44*(a+2)+22*(b+1))+(266+44*(a+3)+24*(b+2))+(260+44*(a+4)+22*(b+1))+(326+44*(a+5)+24*(b+1))+(260+44*(a+6)+22*(b+1))+(260+44*(a+7)+24*(b+1)) by omega]
  simpa only [frontier,sect,List.append_assoc,zeros_join,mergeU] using h

theorem seed_0 (L R : List Bool) : run0 p 100 ⟨0,bits "0000000000000000000000000000"++L,bits "00000000000000000000000000000000000"++R⟩ = some ⟨4,bits "111011111111011111000000000000000000000000"++L,bits "011000000000000000000"++R⟩ := by rfl
theorem seed_1 (L R : List Bool) : run0 p 100 ⟨4,bits "111011111111011111000000000000000000000000"++L,bits "011000000000000000000"++R⟩ = some ⟨5,bits "0111111111110000000000000000000000"++L,bits "00110001111000000000000000000"++R⟩ := by rfl
theorem seed_2 (L R : List Bool) : run0 p 100 ⟨5,bits "0111111111110000000000000000000000"++L,bits "00110001111000000000000000000"++R⟩ = some ⟨3,bits "00111000000000000000000000"++L,bits "0000000000000110000000001111000000000"++R⟩ := by rfl
theorem seed_3 (L R : List Bool) : run0 p 100 ⟨3,bits "00111000000000000000000000"++L,bits "0000000000000110000000001111000000000"++R⟩ = some ⟨5,bits "011111000000000000000000"++L,bits "001100011110000110000000001111000000000"++R⟩ := by rfl
theorem seed_4 (L R : List Bool) : run0 p 100 ⟨5,bits "011111000000000000000000"++L,bits "001100011110000110000000001111000000000"++R⟩ = some ⟨2,bits "011111111111000000000000000000"++L,bits "000000000000000011111111000000000"++R⟩ := by rfl
theorem seed_5 (L R : List Bool) : run0 p 100 ⟨2,bits "011111111111000000000000000000"++L,bits "000000000000000011111111000000000"++R⟩ = some ⟨0,bits "1111111111110000000000000000"++L,bits "10001111000000000011111111000000000"++R⟩ := by rfl
theorem seed_6 (L R : List Bool) : run0 p 100 ⟨0,bits "1111111111110000000000000000"++L,bits "10001111000000000011111111000000000"++R⟩ = some ⟨3,bits "011111111111110111101111111100000000000000"++L,bits "111011111111000000000"++R⟩ := by rfl
theorem seed_7 (L R : List Bool) : run0 p 100 ⟨3,bits "011111111111110111101111111100000000000000"++L,bits "111011111111000000000"++R⟩ = some ⟨1,bits "011101111011111111000000000000"++L,bits "110000000001111011111111000000000"++R⟩ := by rfl
theorem seed_8 (L R : List Bool) : run0 p 100 ⟨1,bits "011101111011111111000000000000"++L,bits "110000000001111011111111000000000"++R⟩ = some ⟨5,bits "010111110000000000"++L,bits "110001100011000111100001111011111111000000000"++R⟩ := by rfl
theorem seed_9 (L R : List Bool) : run0 p 100 ⟨5,bits "010111110000000000"++L,bits "110001100011000111100001111011111111000000000"++R⟩ = some ⟨4,bits "111011111111111111111111111111101111011110111111110000000000"++L,bits "011"++R⟩ := by rfl
theorem seed_10 (L R : List Bool) : run0 p 100 ⟨4,bits "111011111111111111111111111111101111011110111111110000000000"++L,bits "011"++R⟩ = some ⟨5,bits "110000000000"++L,bits "000000000110001100011000000000000000000000000001111"++R⟩ := by rfl
theorem seed_11 (L R : List Bool) : run0 p 100 ⟨5,bits "110000000000"++L,bits "000000000110001100011000000000000000000000000001111"++R⟩ = some ⟨5,bits "110111101111111100000000"++L,bits "000001100011110000000000000000000001111"++R⟩ := by rfl
theorem seed_12 (L R : List Bool) : run0 p 100 ⟨5,bits "110111101111111100000000"++L,bits "000001100011110000000000000000000001111"++R⟩ = some ⟨0,bits "011111011110111101111011111111000000"++L,bits "010000000000000000000001111"++R⟩ := by rfl
theorem seed_13 (L R : List Bool) : run0 p 100 ⟨0,bits "011111011110111101111011111111000000"++L,bits "010000000000000000000001111"++R⟩ = some ⟨5,bits "1111111011111111000000"++L,bits "11000110001100000000011110000000000001111"++R⟩ := by rfl
theorem seed_14 (L R : List Bool) : run0 p 100 ⟨5,bits "1111111011111111000000"++L,bits "11000110001100000000011110000000000001111"++R⟩ = some ⟨0,bits "0111110111101111011110111111110000"++L,bits "00011000011110000000000001111"++R⟩ := by rfl
theorem seed_15 (L R : List Bool) : run0 p 100 ⟨0,bits "0111110111101111011110111111110000"++L,bits "00011000011110000000000001111"++R⟩ = some ⟨5,bits "1000"++L,bits "00110000000110001100011000110001111000011110000000000001111"++R⟩ := by rfl
theorem seed_16 (L R : List Bool) : run0 p 100 ⟨5,bits "1000"++L,bits "00110000000110001100011000110001111000011110000000000001111"++R⟩ = some ⟨5,bits "11111110111101111011110111101111111100"++L,bits "0000000001100000000001111"++R⟩ := by rfl
theorem seed_17 (L R : List Bool) : run0 p 100 ⟨5,bits "11111110111101111011110111101111111100"++L,bits "0000000001100000000001111"++R⟩ = some ⟨3,bits "001110"++L,bits "000000011000110001100011000110000000000001100000000001111"++R⟩ := by rfl
theorem seed_18 (L R : List Bool) : run0 p 10 ⟨3,bits "001110"++L,bits "000000011000110001100011000110000000000001100000000001111"++R⟩ = some ⟨0,bits "01"++L,bits "0011000000011000110001100011000110000000000001100000000001111"++R⟩ := by rfl
theorem seed (L R : List Bool) : run0 p 1810 ⟨0,zeros 28++L,zeros 35++R⟩ = some (frontier 4 0 L R) := by
  have h0 := seed_0 L R
  have h1 := join0 h0 (seed_1 L R)
  have h2 := join0 h1 (seed_2 L R)
  have h3 := join0 h2 (seed_3 L R)
  have h4 := join0 h3 (seed_4 L R)
  have h5 := join0 h4 (seed_5 L R)
  have h6 := join0 h5 (seed_6 L R)
  have h7 := join0 h6 (seed_7 L R)
  have h8 := join0 h7 (seed_8 L R)
  have h9 := join0 h8 (seed_9 L R)
  have h10 := join0 h9 (seed_10 L R)
  have h11 := join0 h10 (seed_11 L R)
  have h12 := join0 h11 (seed_12 L R)
  have h13 := join0 h12 (seed_13 L R)
  have h14 := join0 h13 (seed_14 L R)
  have h15 := join0 h14 (seed_15 L R)
  have h16 := join0 h15 (seed_16 L R)
  have h17 := join0 h16 (seed_17 L R)
  have h18 := join0 h17 (seed_18 L R)
  exact h18

theorem grow (n a b : Nat) : ∃ k, n≤k ∧ run0 p k (frontier a b (zeros (32*n)) (zeros (18*n))) = some (frontier (a+8*n) (b+2*n) [] []) := by
  induction n generalizing a b with
  | zero => exact ⟨0,by omega,rfl⟩
  | succ n ih =>
    have h := epoch a b (zeros (32*n)) (zeros (18*n))
    obtain ⟨k,hk,g⟩ := ih (a+8) (b+2)
    refine ⟨3596+352*a+184*b+k,by omega,?_⟩
    have j := join0 h g
    rw [show 32*(n+1)=32+32*n by omega,show 18*(n+1)=18+18*n by omega,zeros_add,zeros_add]
    rw [show a+8*(n+1)=a+8+8*n by omega,show b+2*(n+1)=b+2+2*n by omega]
    exact j

theorem blank_prefix (n : Nat) : ∃ k, n≤k ∧ run0 p k ⟨0,zeros (28+32*n),zeros (35+18*n)⟩ = some (frontier (4+8*n) (0+2*n) [] []) := by
  have a : run0 p 1810 ⟨0,zeros (28+32*n),zeros (35+18*n)⟩ = some (frontier 4 0 (zeros (32*n)) (zeros (18*n))) := by
    simpa only [zeros_add] using seed (zeros (32*n)) (zeros (18*n))
  obtain ⟨k,hk,b⟩ := grow n 4 0
  exact ⟨1810+k,by omega,join0 a b⟩

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨t,ht,hs⟩ := blank_prefix n
  let z : Z := ⟨0,0,zeros (28+32*n),zeros (35+18*n)⟩
  have hz := (run_project p t z).trans hs
  cases h : zrun p t z with
  | none => simp [h] at hz
  | some w =>
    have hrun := zrun_sound p m hm t z w h
    have hb : embed z = blank := BB6.Agent43.PaddedMacroCounter.padded_blank _ _ (by simp) (by simp)
    rw [hb,show t=n+(t-n) by omega,run_append] at hrun
    cases hn : run m n blank with
    | none =>
      change (run m n blank).bind (run m (t-n)) = some (embed w) at hrun
      rw [hn] at hrun
      contradiction
    | some c => rfl

theorem cover (B : Nat) : Cover (WeightedBound B) p := Cover.leaf p (fun m hm => weighted_never B m (never m hm))
#print axioms never
#print axioms cover
end BB6.Agent43.Raw54RootOneRF.PairedSweep
