import E4B2Index8

namespace BB6.Agent48E4B2Index8Compose
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent48E4B2Index8
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def P : List Bool := [false,true]
def U : List Bool := [false,true,true,true]
def ZB : List Bool := [false,false,false,true]
def PP : List Bool := [true,false]
def UU : List Bool := [true,true,true,false]
def S : List Bool := [false,true,true]
def N : List Bool := [false,true,true,false,false,true]
def A (j : Nat) (L : List Bool) : Z0 := ⟨0,[false] ++ rep P j ++ L,[]⟩
def C (L R : List Bool) : Z0 := ⟨2,[true] ++ L,R⟩
def AR (L R : List Bool) : Z0 := ⟨0,[false] ++ L,R⟩
def O (L R : List Bool) : Z0 := ⟨0,[true,false,true] ++ L,[false] ++ R⟩
def M (L : List Bool) : Z0 := ⟨0,[false,false,true,true,false,true] ++ L,[]⟩
def Rm : List Bool := [true,false,true,true,false,true]

theorem prefixLeft (j : Nat) (L : List Bool) :
    run0 table (2+2*j) (A j L) = some (C L (rep PP j ++ [true])) := by
  have h0 : run0 table 2 (A j L) = some (C (rep P j ++ L) [true]) := by
    simpa only [A,C,List.append_assoc] using entry (rep P j ++ L)
  have h1 : run0 table (2*j) (C (rep P j ++ L) [true]) =
      some (C L (rep PP j ++ [true])) := by
    simpa only [C,List.nil_append,List.append_assoc] using
      sweepL table 2 [true] [] P PP 2 (by intro L R; exact leftP L R) j L [true]
  exact join0 h0 h1

theorem onesLeft (k : Nat) (L R : List Bool) :
    run0 table (8*k) (C (rep U k ++ L) R) =
      some (C L (rep UU k ++ R)) := by
  simpa only [C,List.nil_append,List.append_assoc] using
    sweepL table 2 [true] [] U UU 8 (by intro L R; exact leftU L R) k L R

theorem zerosRight (k : Nat) (L R : List Bool) :
    run0 table (4*k) (AR L (rep UU k ++ R)) =
      some (AR (rep ZB k ++ L) R) := by
  simpa only [AR,List.nil_append,List.append_assoc] using
    sweepR table 0 [false] [] UU ZB 4 (by intro L R; exact rightZ L R) k L R

theorem prefixRight (j : Nat) (L : List Bool) :
    run0 table (2*j+2) (AR L (rep PP j ++ [true])) =
      some (A (j+1) L) := by
  have h0 : run0 table (2*j) (AR L (rep PP j ++ [true])) =
      some (AR (rep P j ++ L) [true]) := by
    simpa only [AR,List.nil_append,List.append_assoc] using
      sweepR table 0 [false] [] PP P 2 (by intro L R; exact rightP L R) j L [true]
  have h1 : run0 table 2 (AR (rep P j ++ L) [true]) = some (A (j+1) L) := by
    simpa only [A,AR,rep,P,List.append_assoc,List.cons_append,List.nil_append] using rightEnd (rep P j ++ L)
  exact join0 h0 h1

theorem normalCarry (j k : Nat) (L : List Bool) :
    run0 table (10+4*j+12*k) (A j (rep U k ++ ZB ++ L)) =
      some (A (j+1) (rep ZB k ++ U ++ L)) := by
  have h0 := prefixLeft j (rep U k ++ (ZB ++ L))
  have h1 := onesLeft k (ZB ++ L) (rep PP j ++ [true])
  have h2 : run0 table 6 (C (ZB ++ L) (rep UU k ++ (rep PP j ++ [true]))) =
      some (AR (U ++ L) (rep UU k ++ (rep PP j ++ [true]))) := by
    exact zeroTurn L _
  have h3 := zerosRight k (U ++ L) (rep PP j ++ [true])
  have h4 := prefixRight j (rep ZB k ++ (U ++ L))
  have H := join0 (join0 (join0 (join0 h0 h1) h2) h3) h4
  rw [show 2+2*j+8*k+6+4*k+(2*j+2)=10+4*j+12*k by omega] at H
  simpa only [List.append_assoc] using H

theorem markedCarry (j k : Nat) (L : List Bool) :
    run0 table (26+4*j+12*k) (A j (U ++ P ++ rep U k ++ ZB ++ L)) =
      some (A (j+1) (ZB ++ P ++ rep ZB k ++ U ++ L)) := by
  have h0 := prefixLeft j (U ++ (P ++ (rep U k ++ (ZB ++ L))))
  have h1 : run0 table 8 (C (U ++ (P ++ (rep U k ++ (ZB ++ L)))) (rep PP j ++ [true])) =
      some (C (P ++ (rep U k ++ (ZB ++ L))) (UU ++ (rep PP j ++ [true]))) := by
    exact leftU _ _
  have h2 : run0 table 2 (C (P ++ (rep U k ++ (ZB ++ L))) (UU ++ (rep PP j ++ [true]))) =
      some (C (rep U k ++ (ZB ++ L)) (PP ++ (UU ++ (rep PP j ++ [true])))) := by
    exact leftP _ _
  have h3 := onesLeft k (ZB ++ L) (PP ++ (UU ++ (rep PP j ++ [true])))
  have h4 : run0 table 6 (C (ZB ++ L) (rep UU k ++ (PP ++ (UU ++ (rep PP j ++ [true]))))) =
      some (AR (U ++ L) (rep UU k ++ (PP ++ (UU ++ (rep PP j ++ [true]))))) := by
    exact zeroTurn _ _
  have h5 := zerosRight k (U ++ L) (PP ++ (UU ++ (rep PP j ++ [true])))
  have h6 : run0 table 2 (AR (rep ZB k ++ (U ++ L)) (PP ++ (UU ++ (rep PP j ++ [true])))) =
      some (AR (P ++ (rep ZB k ++ (U ++ L))) (UU ++ (rep PP j ++ [true]))) := by
    exact rightP _ _
  have h7 : run0 table 4 (AR (P ++ (rep ZB k ++ (U ++ L))) (UU ++ (rep PP j ++ [true]))) =
      some (AR (ZB ++ (P ++ (rep ZB k ++ (U ++ L)))) (rep PP j ++ [true])) := by
    exact rightZ _ _
  have h8 := prefixRight j (ZB ++ (P ++ (rep ZB k ++ (U ++ L))))
  have H := join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5) h6) h7) h8
  rw [show 2+2*j+8+2+8*k+6+4*k+2+4+(2*j+2)=26+4*j+12*k by omega] at H
  simpa only [List.append_assoc] using H

theorem overflowZeros (n : Nat) (L R : List Bool) :
    run0 table (4*n) (O L (rep UU n ++ R)) = some (O (rep ZB n ++ L) R) := by
  simpa only [O,List.append_assoc] using
    sweepR table 0 [true,false,true] [false] UU ZB 4 (by intro L R; exact overflowZ L R) n L R

theorem overflowPairs (n : Nat) (L R : List Bool) :
    run0 table (12*n) (O L (rep (PP++PP) n ++ R)) = some (O (rep U n ++ L) R) := by
  simpa only [O,List.append_assoc] using
    sweepR table 0 [true,false,true] [false] (PP++PP) U 12 (by intro L R; exact overflowPair L R) n L R

theorem rep_add (W : List Bool) (a b : Nat) :
    rep W (a+b) = rep W a ++ rep W b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega,rep,ih]
    simp only [rep,List.append_assoc]

theorem rep_double (W : List Bool) (m : Nat) :
    rep W (2*m) = rep (W++W) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)=2*m+2 by omega,rep_add,ih]
    have he : rep W 2 = W++W := by simp [rep]
    rw [he,rep_snoc]
    rfl

theorem overflowBase (j n : Nat) :
    run0 table (15+2*j+12*n) (A j (rep U n ++ S)) =
      some (O (rep ZB n ++ S) (rep PP j ++ [true])) := by
  have h0 := prefixLeft j (rep U n ++ S)
  have h1 := onesLeft n S (rep PP j ++ [true])
  have h2 : run0 table 13 (C S (rep UU n ++ (rep PP j ++ [true]))) =
      some (O S (rep UU n ++ (rep PP j ++ [true]))) := by
    exact overflowStart _
  have h3 := overflowZeros n S (rep PP j ++ [true])
  have H := join0 (join0 (join0 h0 h1) h2) h3
  rwa [show 2+2*j+8*n+13+4*n=15+2*j+12*n by omega] at H

theorem evenOverflow (m n : Nat) :
    run0 table (16*m+12*n+27) (A (2*m) (rep U n ++ S)) =
      some (A 1 (rep U (m+1) ++ rep ZB n ++ S)) := by
  have h0 := overflowBase (2*m) n
  rw [rep_double] at h0
  have h1 := overflowPairs m (rep ZB n ++ S) [true]
  have h2 : run0 table 12 (O (rep U m ++ (rep ZB n ++ S)) [true]) =
      some (A 1 (rep U (m+1) ++ rep ZB n ++ S)) := by
    simpa only [O,A,rep,P,U,List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
      overflowEvenEnd (rep U m ++ (rep ZB n ++ S))
  have H := join0 (join0 h0 h1) h2
  rwa [show 15+2*(2*m)+12*n+12*m+12=16*m+12*n+27 by omega] at H

theorem oddOverflow (m n : Nat) :
    run0 table (16*m+12*n+36) (A (2*m+1) (rep U n ++ S)) =
      some (M (rep U (m+1) ++ rep ZB n ++ S)) := by
  have h0 := overflowBase (2*m+1) n
  rw [rep_add,rep_double] at h0
  have h0' : run0 table (15+2*(2*m+1)+12*n) (A (2*m+1) (rep U n ++ S)) =
      some (O (rep ZB n ++ S) (rep (PP++PP) m ++ (PP ++ [true]))) := by
    simpa only [rep,List.append_nil,List.append_assoc] using h0
  have h1 := overflowPairs m (rep ZB n ++ S) (PP ++ [true])
  have h2 : run0 table 19 (O (rep U m ++ (rep ZB n ++ S)) (PP++[true])) =
      some (M (rep U (m+1) ++ rep ZB n ++ S)) := by
    simpa only [O,M,rep,U,PP,List.append_assoc,List.cons_append,List.nil_append] using
      overflowOddEnd (rep U m ++ (rep ZB n ++ S))
  have H := join0 (join0 h0' h1) h2
  rwa [show 15+2*(2*m+1)+12*n+12*m+19=16*m+12*n+36 by omega] at H

theorem markedInit (n : Nat) (L : List Bool) :
    run0 table (31+12*n) (M (rep U n ++ ZB ++ L)) =
      some (A 1 (U ++ P ++ rep ZB n ++ U ++ L)) := by
  have h0 : run0 table 9 (M (rep U n ++ (ZB ++ L))) =
      some (C (rep U n ++ (ZB ++ L)) Rm) := by
    exact markedStart _
  have h1 := onesLeft n (ZB ++ L) Rm
  have h2 : run0 table 6 (C (ZB ++ L) (rep UU n ++ Rm)) =
      some (AR (U ++ L) (rep UU n ++ Rm)) := by
    exact zeroTurn _ _
  have h3 := zerosRight n (U ++ L) Rm
  have h4 : run0 table 16 (AR (rep ZB n ++ (U ++ L)) Rm) =
      some (A 1 (U ++ P ++ rep ZB n ++ U ++ L)) := by
    simpa only [AR,A,rep,P,U,Rm,List.append_assoc,List.append_nil,List.nil_append,List.cons_append] using
      markedFinish (rep ZB n ++ (U ++ L))
  have H := join0 (join0 (join0 (join0 h0 h1) h2) h3) h4
  rw [show 9+8*n+6+4*n+16=31+12*n by omega] at H
  simpa only [List.append_assoc] using H


/-- Two prefix pairs create the nonbinary marker. Remaining pairs
    are transferred without inspecting the marker's suffix. -/
theorem markedOverflow (m a : Nat) :
    run0 table (16*m+12*a+76) (A (2*m+3) (U ++ P ++ rep U a ++ S)) =
      some (M (rep U (m+1) ++ N ++ U ++ rep ZB a ++ S)) := by
  let j := 2*m+3
  let R := rep PP j ++ [true]
  have h0 := prefixLeft j (U ++ (P ++ (rep U a ++ S)))
  have h1 : run0 table 8 (C (U ++ (P ++ (rep U a ++ S))) R) =
      some (C (P ++ (rep U a ++ S)) (UU ++ R)) := by
    exact leftU _ _
  have h2 : run0 table 2 (C (P ++ (rep U a ++ S)) (UU ++ R)) =
      some (C (rep U a ++ S) (PP ++ (UU ++ R))) := by
    exact leftP _ _
  have h3 := onesLeft a S (PP ++ (UU ++ R))
  have h4 : run0 table 13 (C S (rep UU a ++ (PP ++ (UU ++ R)))) =
      some (O S (rep UU a ++ (PP ++ (UU ++ R)))) := by
    exact overflowStart _
  have h5 := overflowZeros a S (PP ++ (UU ++ R))
  have h6 : run0 table 14 (O (rep ZB a ++ S) (PP ++ (UU ++ R))) =
      some ⟨0,[true,false,false,false,true,false,true,true,true] ++ (rep ZB a ++ S),[false] ++ R⟩ := by
    exact markerCreate _ _
  have hR : R = PP ++ (PP ++ (rep (PP++PP) m ++ (PP ++ [true]))) := by
    dsimp [R,j]
    rw [show 2*m+3=2+(2*m+1) by omega,rep_add,rep_add,rep_double]
    simp only [rep,List.append_nil,List.append_assoc]
  have h7 : run0 table 12
      ⟨0,[true,false,false,false,true,false,true,true,true] ++ (rep ZB a ++ S),[false] ++ R⟩ =
      some (O (N ++ (U ++ (rep ZB a ++ S))) (rep (PP++PP) m ++ (PP ++ [true]))) := by
    rw [hR]
    exact markerPair _ _
  have h8 := overflowPairs m (N ++ (U ++ (rep ZB a ++ S))) (PP ++ [true])
  have h9 : run0 table 19
      (O (rep U m ++ (N ++ (U ++ (rep ZB a ++ S)))) (PP ++ [true])) =
      some (M (rep U (m+1) ++ (N ++ (U ++ (rep ZB a ++ S))))) := by
    simpa only [O,M,rep,U,PP,List.append_assoc,List.cons_append,List.nil_append] using
      overflowOddEnd (rep U m ++ (N ++ (U ++ (rep ZB a ++ S))))
  have H := join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5) h6) h7) h8) h9
  dsimp only [j] at H
  rw [show 2+2*(2*m+3)+8+2+8*a+13+4*a+14+12+12*m+19=16*m+12*a+76 by omega] at H
  simpa only [List.append_assoc] using H

/-- The nonbinary marker forces the sole missing E1 query. -/
theorem markedTerminal (m a : Nat) :
    run0 table (17+8*m) (M (rep U m ++ N ++ U ++ rep ZB a ++ S)) =
      some ⟨4,[true] ++ U ++ rep ZB a ++ S,
        [false,true,false,true,true,false] ++ rep UU m ++ Rm⟩ := by
  let L := U ++ (rep ZB a ++ S)
  have h0 : run0 table 9 (M (rep U m ++ (N ++ L))) =
      some (C (rep U m ++ (N ++ L)) Rm) := by
    exact markedStart _
  have h1 := onesLeft m (N ++ L) Rm
  have h2 : run0 table 8 (C (N ++ L) (rep UU m ++ Rm)) =
      some ⟨4,[true] ++ L,[false,true,false,true,true,false] ++ (rep UU m ++ Rm)⟩ := by
    exact markerHit _ _
  have H := join0 (join0 h0 h1) h2
  rw [show 9+8*m+8=17+8*m by omega] at H
  simpa only [L,List.append_assoc] using H

#print axioms markedOverflow
#print axioms markedTerminal

#print axioms normalCarry
#print axioms markedCarry
#print axioms evenOverflow
#print axioms oddOverflow
#print axioms markedInit
end BB6.Agent48E4B2Index8Compose
