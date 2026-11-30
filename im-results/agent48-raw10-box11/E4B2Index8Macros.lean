import E4B2Index8

namespace BB6.Agent48E4B2Index8
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def P : List Bool := [false,true]
def PR : List Bool := [true,false]
def U : List Bool := [false,true,true,true]
def UR : List Bool := [true,true,true,false]
def ZB : List Bool := [false,false,false,true]
def S : List Bool := [false,true,true]
def N : List Bool := [false,true,true,false,false,true]
def tailR : List Bool := [true,false,true,true,false,true]
def c (L R : List Bool) : Z0 := ⟨2,[true]++L,R⟩
def a0 (L R : List Bool) : Z0 := ⟨0,[false]++L,R⟩
def ov (L R : List Bool) : Z0 := ⟨0,[true,false,true]++L,[false]++R⟩
def a (j : Nat) (W : List Bool) : Z0 := a0 (rep P j++W) []
def special (W : List Bool) : Z0 := ⟨0,[false,false,true,true,false,true]++W,[]⟩
def markFrame (L R : List Bool) : Z0 :=
  ⟨0,[true,false,false,false,true,false,true,true,true]++L,[false]++R⟩

theorem lP (L R : List Bool) :
    run0 table 2 (c (P++L) R) = some (c L (PR++R)) := by
  simpa only [c,P,PR,List.append_assoc,List.cons_append,List.nil_append] using leftP L R
theorem lU (L R : List Bool) :
    run0 table 8 (c (U++L) R) = some (c L (UR++R)) := by
  simpa only [c,U,UR,List.append_assoc,List.cons_append,List.nil_append] using leftU L R
theorem rP (L R : List Bool) :
    run0 table 2 (a0 L (PR++R)) = some (a0 (P++L) R) := by
  simpa only [a0,P,PR,List.append_assoc,List.cons_append,List.nil_append] using rightP L R
theorem rZ (L R : List Bool) :
    run0 table 4 (a0 L (UR++R)) = some (a0 (ZB++L) R) := by
  simpa only [a0,ZB,UR,List.append_assoc,List.cons_append,List.nil_append] using rightZ L R
theorem zero (L R : List Bool) :
    run0 table 6 (c (ZB++L) R) = some (a0 (U++L) R) := by
  simpa only [c,a0,ZB,U,List.append_assoc,List.cons_append,List.nil_append] using zeroTurn L R

theorem leftPSweep (n : Nat) (L R : List Bool) :
    run0 table (2*n) (c (rep P n++L) R) = some (c L (rep PR n++R)) := by
  simpa only [c,List.nil_append,List.append_assoc,List.cons_append] using
    (sweepL table 2 [true] [] P PR 2 (by
      intro L R
      simpa only [c,List.nil_append,List.append_assoc,List.cons_append] using lP L R) n L R)
theorem leftUSweep (n : Nat) (L R : List Bool) :
    run0 table (8*n) (c (rep U n++L) R) = some (c L (rep UR n++R)) := by
  simpa only [c,List.nil_append,List.append_assoc,List.cons_append] using
    (sweepL table 2 [true] [] U UR 8 (by
      intro L R
      simpa only [c,List.nil_append,List.append_assoc,List.cons_append] using lU L R) n L R)
theorem rightPSweep (n : Nat) (L R : List Bool) :
    run0 table (2*n) (a0 L (rep PR n++R)) = some (a0 (rep P n++L) R) := by
  simpa only [a0,List.nil_append,List.append_assoc,List.cons_append] using
    (sweepR table 0 [false] [] PR P 2 (by
      intro L R
      simpa only [a0,List.nil_append,List.append_assoc,List.cons_append] using rP L R) n L R)
theorem rightZSweep (n : Nat) (L R : List Bool) :
    run0 table (4*n) (a0 L (rep UR n++R)) = some (a0 (rep ZB n++L) R) := by
  simpa only [a0,List.nil_append,List.append_assoc,List.cons_append] using
    (sweepR table 0 [false] [] UR ZB 4 (by
      intro L R
      simpa only [a0,List.nil_append,List.append_assoc,List.cons_append] using rZ L R) n L R)

theorem prefixLeft (j : Nat) (W : List Bool) :
    run0 table (2+2*j) (a j W) = some (c W (rep PR j++[true])) := by
  have h0 : run0 table 2 (a j W) = some (c (rep P j++W) [true]) := by rfl
  exact join0 h0 (leftPSweep j W [true])

theorem prefixRight (j : Nat) (W : List Bool) :
    run0 table (2*j+2) (a0 W (rep PR j++[true])) = some (a (j+1) W) := by
  have h0 := rightPSweep j W [true]
  have h1 : run0 table 2 (a0 (rep P j++W) [true]) = some (a (j+1) W) := by
    simpa only [a,a0,P,rep,List.append_assoc,List.cons_append,List.nil_append] using rightEnd (rep P j++W)
  exact join0 h0 h1

theorem normal (j k : Nat) (L : List Bool) :
    run0 table (10+4*j+12*k) (a j (rep U k++(ZB++L))) =
      some (a (j+1) (rep ZB k++(U++L))) := by
  let R := rep PR j++[true]
  have h0 := prefixLeft j (rep U k++(ZB++L))
  have h1 := leftUSweep k (ZB++L) R
  have h2 := zero L (rep UR k++R)
  have h3 := rightZSweep k (U++L) R
  have h4 := prefixRight j (rep ZB k++(U++L))
  have h := join0 (join0 (join0 (join0 h0 h1) h2) h3) h4
  rwa [show (((2+2*j)+8*k)+6+4*k)+(2*j+2)=10+4*j+12*k by omega] at h

theorem normalMarked (j k : Nat) (L : List Bool) :
    run0 table (26+4*j+12*k) (a j (U++(P++(rep U k++(ZB++L))))) =
      some (a (j+1) (ZB++(P++(rep ZB k++(U++L))))) := by
  let R := rep PR j++[true]
  have h0 := prefixLeft j (U++(P++(rep U k++(ZB++L))))
  have h1 := lU (P++(rep U k++(ZB++L))) R
  have h2 := lP (rep U k++(ZB++L)) (UR++R)
  have h3 := leftUSweep k (ZB++L) (PR++(UR++R))
  have h4 := zero L (rep UR k++(PR++(UR++R)))
  have h5 := rightZSweep k (U++L) (PR++(UR++R))
  have h6 := rP (rep ZB k++(U++L)) (UR++R)
  have h7 := rZ (P++(rep ZB k++(U++L))) R
  have h8 := prefixRight j (ZB++(P++(rep ZB k++(U++L))))
  have h := join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5) h6) h7) h8
  rwa [show (2+2*j)+8+2+8*k+6+4*k+2+4+(2*j+2)=26+4*j+12*k by omega] at h

theorem overflowZSweep (n : Nat) (L R : List Bool) :
    run0 table (4*n) (ov L (rep UR n++R)) = some (ov (rep ZB n++L) R) := by
  simpa only [ov,List.append_assoc,List.cons_append,List.nil_append] using
    (sweepR table 0 [true,false,true] [false] UR ZB 4 (by
      intro L R
      simpa only [UR,ZB,List.append_assoc,List.cons_append,List.nil_append] using overflowZ L R) n L R)
theorem overflowPSweep (n : Nat) (L R : List Bool) :
    run0 table (12*n) (ov L (rep (PR++PR) n++R)) = some (ov (rep U n++L) R) := by
  simpa only [ov,List.append_assoc,List.cons_append,List.nil_append] using
    (sweepR table 0 [true,false,true] [false] (PR++PR) U 12 (by
      intro L R
      simpa only [PR,U,List.append_assoc,List.cons_append,List.nil_append] using overflowPair L R) n L R)

theorem rep_double (B : List Bool) (n : Nat) :
    rep B (2*n) = rep (B++B) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega]
    change B ++ (B ++ rep B (2*n)) = (B++B) ++ rep (B++B) n
    rw [ih,List.append_assoc,List.cons_append,List.nil_append]

theorem rep_odd (B : List Bool) (n : Nat) :
    rep B (2*n+1) = rep (B++B) n ++ B := by
  change B ++ rep B (2*n) = rep (B++B) n ++ B
  rw [← rep_snoc B (2*n),rep_double]

theorem overflowPrep (j n : Nat) :
    run0 table (15+2*j+12*n) (a j (rep U n++S)) =
      some (ov (rep ZB n++S) (rep PR j++[true])) := by
  let R := rep PR j++[true]
  have h0 := prefixLeft j (rep U n++S)
  have h1 := leftUSweep n S R
  have h2 : run0 table 13 (c S (rep UR n++R)) =
      some (ov S (rep UR n++R)) := by
    simpa only [c,ov,S,List.append_assoc,List.cons_append,List.nil_append] using overflowStart (rep UR n++R)
  have h3 := overflowZSweep n S R
  have h := join0 (join0 (join0 h0 h1) h2) h3
  rwa [show (2+2*j)+8*n+13+4*n=15+2*j+12*n by omega] at h

theorem evenOverflow (m n : Nat) :
    run0 table (27+16*m+12*n) (a (2*m) (rep U n++S)) =
      some (a 1 (rep U (m+1)++(rep ZB n++S))) := by
  have h0 := overflowPrep (2*m) n
  rw [rep_double PR m] at h0
  have h1 := overflowPSweep m (rep ZB n++S) [true]
  have h2 : run0 table 12 (ov (rep U m++(rep ZB n++S)) [true]) =
      some (a 1 (rep U (m+1)++(rep ZB n++S))) := by
    simpa only [ov,a,a0,P,U,rep,List.append_assoc,List.cons_append,List.nil_append] using
      overflowEvenEnd (rep U m++(rep ZB n++S))
  have h := join0 (join0 h0 h1) h2
  rwa [show (15+2*(2*m)+12*n)+12*m+12=27+16*m+12*n by omega] at h

theorem oddOverflow (m n : Nat) :
    run0 table (36+16*m+12*n) (a (2*m+1) (rep U n++S)) =
      some (special (rep U (m+1)++(rep ZB n++S))) := by
  have h0 := overflowPrep (2*m+1) n
  rw [rep_odd PR m] at h0
  have h0' : run0 table (15+2*(2*m+1)+12*n) (a (2*m+1) (rep U n++S)) =
      some (ov (rep ZB n++S) (rep (PR++PR) m++(PR++[true]))) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h0
  have h1 := overflowPSweep m (rep ZB n++S) (PR++[true])
  have h2 : run0 table 19 (ov (rep U m++(rep ZB n++S)) (PR++[true])) =
      some (special (rep U (m+1)++(rep ZB n++S))) := by
    simpa only [ov,special,PR,U,rep,List.append_assoc,List.cons_append,List.nil_append] using
      overflowOddEnd (rep U m++(rep ZB n++S))
  have h := join0 (join0 h0' h1) h2
  rwa [show (15+2*(2*m+1)+12*n)+12*m+19=36+16*m+12*n by omega] at h

theorem specialInit (k : Nat) (L : List Bool) :
    run0 table (31+12*k) (special (rep U k++(ZB++L))) =
      some (a 1 (U++(P++(rep ZB k++(U++L))))) := by
  have h0 : run0 table 9 (special (rep U k++(ZB++L))) =
      some (c (rep U k++(ZB++L)) tailR) := by
    simpa only [special,c,tailR] using markedStart (rep U k++(ZB++L))
  have h1 := leftUSweep k (ZB++L) tailR
  have h2 := zero L (rep UR k++tailR)
  have h3 := rightZSweep k (U++L) tailR
  have h4 : run0 table 16 (a0 (rep ZB k++(U++L)) tailR) =
      some (a 1 (U++(P++(rep ZB k++(U++L))))) := by
    simpa only [a0,a,P,U,rep,tailR,List.nil_append,List.append_assoc,List.cons_append] using
      markedFinish (rep ZB k++(U++L))
  have h := join0 (join0 (join0 (join0 h0 h1) h2) h3) h4
  rwa [show 9+8*k+6+4*k+16=31+12*k by omega] at h

theorem markedOverflowPrep (j n : Nat) :
    run0 table (25+2*j+12*n) (a j (U++(P++(rep U n++S)))) =
      some (ov (rep ZB n++S) (PR++(UR++(rep PR j++[true])))) := by
  let R := rep PR j++[true]
  have h0 := prefixLeft j (U++(P++(rep U n++S)))
  have h1 := lU (P++(rep U n++S)) R
  have h2 := lP (rep U n++S) (UR++R)
  have h3 := leftUSweep n S (PR++(UR++R))
  have h4 : run0 table 13 (c S (rep UR n++(PR++(UR++R)))) =
      some (ov S (rep UR n++(PR++(UR++R)))) := by
    simpa only [c,ov,S,List.append_assoc,List.cons_append,List.nil_append] using
      overflowStart (rep UR n++(PR++(UR++R)))
  have h5 := overflowZSweep n S (PR++(UR++R))
  have h := join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5
  rwa [show (2+2*j)+8+2+8*n+13+4*n=25+2*j+12*n by omega] at h

/-- The internal P is converted into the fatal marker, without expanding the
    exponentially long prefix. The odd j is 2*(m+1)+1. -/
theorem markedOddOverflow (m n : Nat) :
    run0 table (76+16*m+12*n) (a (2*(m+1)+1) (U++(P++(rep U n++S)))) =
      some (special (rep U (m+1)++(N++(U++(rep ZB n++S))))) := by
  let R := rep PR (2*(m+1)+1)++[true]
  have h0 := markedOverflowPrep (2*(m+1)+1) n
  have h1 : run0 table 14 (ov (rep ZB n++S) (PR++(UR++R))) =
      some (markFrame (rep ZB n++S) R) := by
    simpa only [ov,markFrame,PR,UR,List.append_assoc,List.cons_append,List.nil_append] using
      markerCreate (rep ZB n++S) R
  have hR : R = (PR++PR)++(rep (PR++PR) m++(PR++[true])) := by
    change rep PR (2*(m+1)+1)++[true] = _
    rw [rep_odd PR (m+1)]
    simp only [rep,List.append_assoc]
  have h2 : run0 table 12
      (markFrame (rep ZB n++S) ((PR++PR)++(rep (PR++PR) m++(PR++[true])))) =
      some (ov (N++(U++(rep ZB n++S))) (rep (PR++PR) m++(PR++[true]))) := by
    simpa only [markFrame,ov,PR,N,U,List.append_assoc,List.cons_append,List.nil_append] using
      markerPair (rep ZB n++S) (rep (PR++PR) m++(PR++[true]))
  have h3 := overflowPSweep m (N++(U++(rep ZB n++S))) (PR++[true])
  have h4 : run0 table 19 (ov (rep U m++(N++(U++(rep ZB n++S)))) (PR++[true])) =
      some (special (rep U (m+1)++(N++(U++(rep ZB n++S))))) := by
    simpa only [ov,special,PR,U,rep,List.append_assoc,List.cons_append,List.nil_append] using
      overflowOddEnd (rep U m++(N++(U++(rep ZB n++S))))
  have h0' := h0
  change run0 table (25+2*(2*(m+1)+1)+12*n)
    (a (2*(m+1)+1) (U++(P++(rep U n++S)))) =
      some (ov (rep ZB n++S) (PR++(UR++R))) at h0'
  have h01 := join0 h0' h1
  rw [hR] at h01
  have h := join0 (join0 (join0 h01 h2) h3) h4
  rwa [show (25+2*(2*(m+1)+1)+12*n)+14+12+12*m+19=76+16*m+12*n by omega] at h

theorem terminalMarker (k : Nat) (L : List Bool) :
    run0 table (17+8*k) (special (rep U k++(N++L))) =
      some ⟨4,[true]++L,[false,true,false,true,true,false]++(rep UR k++tailR)⟩ := by
  have h0 : run0 table 9 (special (rep U k++(N++L))) =
      some (c (rep U k++(N++L)) tailR) := by
    simpa only [special,c,tailR] using markedStart (rep U k++(N++L))
  have h1 := leftUSweep k (N++L) tailR
  have h2 : run0 table 8 (c (N++L) (rep UR k++tailR)) =
      some ⟨4,[true]++L,[false,true,false,true,true,false]++(rep UR k++tailR)⟩ := by
    simpa only [c,N,List.append_assoc,List.cons_append,List.nil_append] using markerHit L (rep UR k++tailR)
  have h := join0 (join0 h0 h1) h2
  rwa [show 9+8*k+8=17+8*k by omega] at h

#print axioms normal
#print axioms normalMarked
#print axioms evenOverflow
#print axioms oddOverflow
#print axioms specialInit
#print axioms markedOddOverflow
#print axioms terminalMarker
end BB6.Agent48E4B2Index8
