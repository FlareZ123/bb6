import E4B2Counter
import E4B2Index8Macros

namespace BB6.Agent48E4B2Counter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def P : List Bool := [false,true]
def T : List Bool := [true,false]
def Q : List Bool := [false,true,true]
def ZB : List Bool := [false,false,false,true,true,true]
def U : List Bool := [false,true,true,true,true,true]
def S : List Bool := [false,true,true]
def M : List Bool := [false,true,true,false,true,true,true]
def J2 : List Bool := [true,true]
def J3 : List Bool := [true,true,true]
def c (L R : List Bool) : Z0 := ⟨2,[true]++L,R⟩
def a0 (L R : List Bool) : Z0 := ⟨0,[false]++L,R⟩
def a (j : Nat) (W : List Bool) : Z0 := a0 (rep P j++W) []
def ar (L R : List Bool) : Z0 := a0 L ([true]++R)
def f (L R : List Bool) : Z0 := ⟨5,L,[false,false,true]++R⟩
def e0 (L R : List Bool) : Z0 := ⟨4,[false,true,true,true]++L,[false,true]++R⟩
def e1 (L R : List Bool) : Z0 := ⟨4,[false,false,true,true,true]++L,[false,true]++R⟩
def er (L R : List Bool) : Z0 := ⟨4,[false,true]++L,[false,true,true,true]++R⟩
def el (L R : List Bool) : Z0 := ⟨4,[false,true]++L,Q++R⟩
def big (j : Nat) (W : List Bool) : Z0 := a0 (U++(rep J2 j++W)) []
def eo (R : List Bool) : Z0 := ⟨4,[],[false,true]++R⟩

theorem repAdd (B : List Bool) (n k : Nat) :
    rep B (n+k)=rep B n++rep B k := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem repBlocks (B : List Bool) (n k : Nat) :
    rep (rep B n) k=rep B (n*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,rep,ih,←repAdd]
    rw [Nat.add_comm n (n*k)]

theorem pairSandwich (B : List Bool) (k : Nat) (R : List Bool) :
    B++(rep (B++B) k++(B++R))=(B++B)++(rep (B++B) k++R) := by
  rw [←BB6.Agent48E4B2Index8.rep_double B k]
  rw [←List.append_assoc (rep B (2*k)) B R,rep_snoc B (2*k)]
  simp only [List.append_assoc]

theorem leftSweep (j : Nat) (L R : List Bool) :
    run0 table (2*j) (c (rep P j++L) R)=some (c L (rep T j++R)) := by
  simpa only [c,List.append_assoc,List.nil_append,List.cons_append] using
    (sweepL table 2 [true] [] P T 2 (by
      intro L R
      simpa only [P,T,List.append_assoc,List.cons_append,List.nil_append] using leftpair L R) j L R)

theorem rightSweep (j : Nat) (L R : List Bool) :
    run0 table (2*j) (ar L (rep P j++R))=some (ar (rep P j++L) R) := by
  simpa only [ar,a0,List.append_assoc,List.nil_append,List.cons_append] using
    (sweepR table 0 [false] [true] P P 2 (by
      intro L R
      simpa only [P,List.append_assoc,List.cons_append,List.nil_append] using aR L R) j L R)

theorem prefixLeft (j : Nat) (W : List Bool) :
    run0 table (2+2*j) (a j W)=some (c W ([true]++rep P j)) := by
  have h0 : run0 table 2 (a j W)=some (c (rep P j++W) [true]) := by rfl
  have h := join0 h0 (leftSweep j W [true])
  have he : rep T j++[true]=[true]++rep P j := by
    simpa only [P,T,List.cons_append,List.nil_append] using (rotate true [false] j).symm
  rwa [he] at h

theorem prefixRight (j : Nat) (W : List Bool) :
    run0 table (2*j+2) (ar W (rep P j))=some (a (j+1) W) := by
  have h0 : run0 table (2*j) (ar W (rep P j))=some (ar (rep P j++W) []) := by
    simpa only [List.append_nil] using rightSweep j W []
  have h1 : run0 table 2 (ar (rep P j++W) [])=some (a (j+1) W) := by
    simpa only [ar,a0,a,P,rep,List.append_assoc,List.cons_append,List.nil_append] using aend (rep P j++W)
  exact join0 h0 h1

theorem f3Sweep (k : Nat) (L R : List Bool) :
    run0 table (7*k) (f (rep J3 k++L) R)=some (f L (rep Q k++R)) := by
  simpa only [f,List.append_assoc,List.nil_append,List.cons_append] using
    (sweepL table 5 [] [false,false,true] J3 Q 7 (by
      intro L R
      simpa only [J3,Q,List.append_assoc,List.cons_append,List.nil_append] using f111 L R) k L R)

theorem fUSweep (k : Nat) (L R : List Bool) :
    run0 table (14*k) (f (rep U k++L) R)=some (f L (rep (Q++Q) k++R)) := by
  simpa only [f,List.append_assoc,List.nil_append,List.cons_append] using
    (sweepL table 5 [] [false,false,true] U (Q++Q) 14 (by
      intro L R
      simpa only [U,Q,List.append_assoc,List.cons_append,List.nil_append] using fu L R) k L R)

theorem eZSweep (k : Nat) (L R : List Bool) :
    run0 table (10*k) (er L (rep (Q++Q) k++R))=some (er (rep ZB k++L) R) := by
  simpa only [er,List.append_assoc,List.cons_append,List.nil_append] using
    (sweepR table 4 [false,true] [false,true,true,true] (Q++Q) ZB 10 (by
      intro L R
      simpa only [Q,ZB,List.append_assoc,List.cons_append,List.nil_append] using ereturn L R) k L R)

theorem eOneSweep (k : Nat) (L R : List Bool) :
    run0 table (6*k) (el L (rep P k++R))=some (el (rep J2 k++L) R) := by
  simpa only [el,Q,List.append_assoc,List.cons_append,List.nil_append] using
    (sweepR table 4 [false,true] [false,true,true] P J2 6 (by
      intro L R
      simpa only [P,J2,List.append_assoc,List.cons_append,List.nil_append] using eones L R) k L R)

theorem normal0 (j : Nat) (L : List Bool) :
    run0 table (10+4*j) (a j (ZB++L))=some (a (j+1) (U++L)) := by
  let R := rep P j
  have h0 := prefixLeft j (ZB++L)
  have h1 : run0 table 3 (c (ZB++L) ([true]++R))=some (e0 L (P++R)) := by
    simpa only [c,ZB,e0,P,List.append_assoc,List.cons_append,List.nil_append] using zeroTurn L ([true]++R)
  have h2 : run0 table 3 (e0 L (P++R))=some (ar (U++L) R) := by
    simpa only [e0,ar,a0,P,U,List.append_assoc,List.cons_append,List.nil_append] using eturn0 L R
  have h := join0 (join0 (join0 h0 h1) h2) (prefixRight j (U++L))
  rwa [show (2+2*j)+3+3+(2*j+2)=10+4*j by omega] at h

theorem carryPrep (j k : Nat) (L : List Bool) :
    run0 table (13+2*j+14*k) (a j (U++(rep U k++L)))=
      some (f L (rep (Q++Q) k++(Q++rep P (j+1)))) := by
  let R := rep P (j+1)
  have h0 := prefixLeft j (U++(rep U k++L))
  have h1 : run0 table 4 (c (U++(rep U k++L)) ([true]++rep P j))=
      some (f (J3++(rep U k++L)) R) := by
    simpa only [c,U,J3,f,R,P,rep,List.append_assoc,List.cons_append,List.nil_append] using
      oneTurn (rep U k++L) ([true]++rep P j)
  have h2 : run0 table 7 (f (J3++(rep U k++L)) R)=some (f (rep U k++L) (Q++R)) := by
    simpa only [f,J3,Q,List.append_assoc,List.cons_append,List.nil_append] using f111 (rep U k++L) R
  have h := join0 (join0 (join0 h0 h1) h2) (fUSweep k L (Q++R))
  rwa [show (2+2*j)+4+7+14*k=13+2*j+14*k by omega] at h

theorem normalSucc (j k : Nat) (L : List Bool) :
    run0 table (34+4*j+24*k) (a j (U++(rep U k++(ZB++L))))=
      some (a (j+1) (rep ZB (k+1)++(U++L))) := by
  let R := rep P (j+1)
  have h0 := carryPrep j k (ZB++L)
  have h1 : run0 table 6 (f (ZB++L) (rep (Q++Q) k++(Q++R)))=
      some (e0 L (Q++(rep (Q++Q) k++(Q++R)))) := by
    simpa only [f,ZB,e0,Q,List.append_assoc,List.cons_append,List.nil_append] using
      fzero L (rep (Q++Q) k++(Q++R))
  rw [pairSandwich Q k R] at h1
  have h2 : run0 table 8 (e0 L ((Q++Q)++(rep (Q++Q) k++R)))=
      some (er (U++L) (rep (Q++Q) k++R)) := by
    simpa only [e0,er,Q,U,List.append_assoc,List.cons_append,List.nil_append] using
      eturn1 L (rep (Q++Q) k++R)
  have h3 := eZSweep k (U++L) R
  have h4 : run0 table 5 (er (rep ZB k++(U++L)) R)=
      some (ar (rep ZB (k+1)++(U++L)) (rep P j)) := by
    simpa only [er,ar,a0,ZB,R,P,rep,List.append_assoc,List.cons_append,List.nil_append] using
      efinish (rep ZB k++(U++L)) (rep P j)
  have h := join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4)
    (prefixRight j (rep ZB (k+1)++(U++L)))
  rwa [show (13+2*j+14*k)+6+8+10*k+5+(2*j+2)=34+4*j+24*k by omega] at h

theorem normal (j k : Nat) (L : List Bool) :
    run0 table (10+4*j+24*k) (a j (rep U k++(ZB++L)))=
      some (a (j+1) (rep ZB k++(U++L))) := by
  cases k with
  | zero => simpa only [rep,List.nil_append,Nat.mul_zero,Nat.add_zero] using normal0 j L
  | succ k =>
    rw [show 10+4*j+24*(k+1)=34+4*j+24*k by omega]
    exact normalSucc j k L

theorem firstOverflow (j k : Nat) :
    run0 table (53+8*j+24*k) (a j (rep U (k+1)++S))=
      some (big j (rep ZB (k+1)++S)) := by
  let R := rep P (j+1)
  have h0 : run0 table (13+2*j+14*k) (a j (rep U (k+1)++S))=
      some (f S (rep (Q++Q) k++(Q++R))) := by
    simpa only [rep,R,List.append_assoc] using carryPrep j k S
  have h1 : run0 table 7 (f S (rep (Q++Q) k++(Q++R)))=
      some (f [] (Q++(rep (Q++Q) k++(Q++R)))) := by
    simpa only [f,S,Q,List.append_nil,List.append_assoc,List.cons_append,List.nil_append] using
      f011 [] (rep (Q++Q) k++(Q++R))
  have h2 : run0 table 6 (f [] (Q++(rep (Q++Q) k++(Q++R))))=
      some (eo ((Q++Q)++(rep (Q++Q) k++(Q++R)))) := by
    simpa only [f,eo,Q,List.append_assoc,List.cons_append,List.nil_append] using
      fover (Q++(rep (Q++Q) k++(Q++R)))
  have h3 : run0 table 8 (eo ((Q++Q)++(rep (Q++Q) k++(Q++R))))=
      some (er S (rep (Q++Q) k++(Q++R))) := by
    simpa only [eo,er,Q,S,List.append_assoc,List.cons_append,List.nil_append] using
      eoverstart (rep (Q++Q) k++(Q++R))
  have h4 := eZSweep k S (Q++R)
  have h5 : run0 table 10 (er (rep ZB k++S) (Q++R))=
      some (el (rep ZB (k+1)++S) (rep P j)) := by
    simpa only [er,el,Q,P,ZB,R,rep,List.append_assoc,List.cons_append,List.nil_append] using
      eoverlast (rep ZB k++S) (rep P j)
  have h6 : run0 table (6*j) (el (rep ZB (k+1)++S) (rep P j))=
      some (el (rep J2 j++(rep ZB (k+1)++S)) []) := by
    simpa only [List.append_nil] using eOneSweep j (rep ZB (k+1)++S) []
  have h7 : run0 table 9 (el (rep J2 j++(rep ZB (k+1)++S)) [])=
      some (big j (rep ZB (k+1)++S)) := by
    simpa only [el,big,a0,Q,U,List.append_assoc,List.cons_append,List.nil_append] using
      eoverend (rep J2 j++(rep ZB (k+1)++S))
  have h := join0 (join0 (join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5) h6) h7
  rwa [show (13+2*j+14*k)+7+6+8+10*k+10+6*j+9=53+8*j+24*k by omega] at h

theorem bigStart (j : Nat) (W : List Bool) :
    run0 table 6 (big j W)=some (f (J3++(rep J2 j++W)) P) := by
  simpa only [big,a0,U,J3,f,P,List.append_assoc,List.cons_append,List.nil_append] using
    fstart (J3++(rep J2 j++W))

theorem triple0 (m : Nat) (W : List Bool) :
    J3++(rep J2 (3*m)++W)=rep J3 (2*m+1)++W := by
  have he : J3++rep J2 (3*m)=rep J3 (2*m+1) := by
    change rep [true] 3++rep (rep [true] 2) (3*m)=rep (rep [true] 3) (2*m+1)
    rw [repBlocks,repBlocks,←repAdd]
    congr 1
    omega
  simpa only [List.append_assoc] using congrArg (fun L => L++W) he

theorem triple2 (m : Nat) (W : List Bool) :
    J3++(rep J2 (3*m+2)++W)=rep J3 (2*m+2)++([true]++W) := by
  have he : J3++rep J2 (3*m+2)=rep J3 (2*m+2)++[true] := by
    change rep [true] 3++rep (rep [true] 2) (3*m+2)=rep (rep [true] 3) (2*m+2)++rep [true] 1
    rw [repBlocks,repBlocks,←repAdd,←repAdd]
    congr 1
    omega
  simpa only [List.append_assoc] using congrArg (fun L => L++W) he

theorem second0 (m k : Nat) :
    run0 table (34+24*m) (big (3*m) (rep ZB (k+1)++S))=
      some (a 1 (rep ZB (m+1)++(U++(rep ZB k++S)))) := by
  let L := rep ZB k++S
  have h0 : run0 table 6 (big (3*m) (rep ZB (k+1)++S))=
      some (f (rep J3 (2*m+1)++(ZB++L)) P) := by
    have h := bigStart (3*m) (rep ZB (k+1)++S)
    rw [triple0] at h
    simpa only [rep,L,List.append_assoc] using h
  have h1 := f3Sweep (2*m+1) (ZB++L) P
  have h2 : run0 table 6 (f (ZB++L) (rep Q (2*m+1)++P))=
      some (e0 L ((Q++Q)++(rep (Q++Q) m++P))) := by
    have h : run0 table 6 (f (ZB++L) (rep Q (2*m+1)++P))=
        some (e0 L (rep Q (2*(m+1))++P)) := by
      have he : rep Q (2*(m+1))=Q++rep Q (2*m+1) := by
        rw [show 2*(m+1)=(2*m+1)+1 by omega]
        rfl
      rw [he]
      simpa only [f,ZB,e0,Q,List.append_assoc,List.cons_append,List.nil_append] using
        fzero L (rep Q (2*m+1)++P)
    rw [BB6.Agent48E4B2Index8.rep_double] at h
    simpa only [rep,List.append_assoc] using h
  have h3 : run0 table 8 (e0 L ((Q++Q)++(rep (Q++Q) m++P)))=
      some (er (U++L) (rep (Q++Q) m++P)) := by
    simpa only [e0,er,Q,U,List.append_assoc,List.cons_append,List.nil_append] using
      eturn1 L (rep (Q++Q) m++P)
  have h4 := eZSweep m (U++L) P
  have h5 : run0 table 5 (er (rep ZB m++(U++L)) P)=
      some (ar (rep ZB (m+1)++(U++L)) []) := by
    simpa only [er,ar,a0,ZB,P,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using
      efinish (rep ZB m++(U++L)) []
  have h6 : run0 table 2 (ar (rep ZB (m+1)++(U++L)) [])=
      some (a 1 (rep ZB (m+1)++(U++L))) := by
    simpa only [ar,a,a0,P,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using
      aend (rep ZB (m+1)++(U++L))
  have h := join0 (join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5) h6
  rwa [show 6+7*(2*m+1)+6+8+10*m+5+2=34+24*m by omega] at h

theorem second2 (m k : Nat) :
    run0 table (53+24*m) (big (3*m+2) (rep ZB (k+1)++S))=
      some (a 0 (U++(rep ZB (m+1)++(M++(rep ZB k++S))))) := by
  let L := rep ZB k++S
  have h0 : run0 table 6 (big (3*m+2) (rep ZB (k+1)++S))=
      some (f (rep J3 (2*m+2)++([true]++(ZB++L))) P) := by
    have h := bigStart (3*m+2) (rep ZB (k+1)++S)
    rw [triple2] at h
    simpa only [rep,L,List.append_assoc] using h
  have h1 := f3Sweep (2*m+2) ([true]++(ZB++L)) P
  have h2 : run0 table 6 (f ([true]++(ZB++L)) (rep Q (2*m+2)++P))=
      some (e1 L ((Q++Q)++(rep (Q++Q) m++(Q++P)))) := by
    have h : run0 table 6 (f ([true]++(ZB++L)) (rep Q (2*m+2)++P))=
        some (e1 L (rep Q (2*(m+1)+1)++P)) := by
      have he : rep Q (2*(m+1)+1)=Q++rep Q (2*m+2) := by
        rw [show 2*(m+1)+1=(2*m+2)+1 by omega]
        rfl
      rw [he]
      simpa only [f,ZB,e1,Q,List.append_assoc,List.cons_append,List.nil_append] using
        frem1 L (rep Q (2*m+2)++P)
    rw [BB6.Agent48E4B2Index8.rep_odd] at h
    simpa only [rep,List.append_assoc] using h
  have h3 : run0 table 8 (e1 L ((Q++Q)++(rep (Q++Q) m++(Q++P))))=
      some (er (M++L) (rep (Q++Q) m++(Q++P))) := by
    simpa only [e1,er,Q,M,List.append_assoc,List.cons_append,List.nil_append] using
      emarker L (rep (Q++Q) m++(Q++P))
  have h4 := eZSweep m (M++L) (Q++P)
  have h5 : run0 table 10 (er (rep ZB m++(M++L)) (Q++P))=
      some (el (rep ZB (m+1)++(M++L)) []) := by
    simpa only [er,el,Q,P,ZB,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using
      eoverlast (rep ZB m++(M++L)) []
  have h6 : run0 table 9 (el (rep ZB (m+1)++(M++L)) [])=
      some (a 0 (U++(rep ZB (m+1)++(M++L)))) := by
    simpa only [el,a,a0,Q,U,rep,List.append_assoc,List.cons_append,List.nil_append] using
      eoverend (rep ZB (m+1)++(M++L))
  have h := join0 (join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5) h6
  rwa [show 6+7*(2*m+2)+6+8+10*m+10+9=53+24*m by omega] at h

/-- All marked digits transfer to F; the two short blocks of M are
    consumed, leaving the one-bit malformed suffix for the next turn. -/
theorem markerPrep (j k : Nat) (L : List Bool) :
    run0 table (27+2*j+14*k) (a j (rep U (k+1)++(M++L)))=
      some (f ([true]++L) (Q++(Q++(rep (Q++Q) k++(Q++rep P (j+1)))))) := by
  let R := rep (Q++Q) k++(Q++rep P (j+1))
  have h0 : run0 table (13+2*j+14*k) (a j (rep U (k+1)++(M++L)))=
      some (f (M++L) R) := by
    simpa only [rep,R,List.append_assoc] using carryPrep j k (M++L)
  have h1 : run0 table 7 (f (M++L) R)=some (f (Q++([true]++L)) (Q++R)) := by
    simpa only [f,M,Q,List.append_assoc,List.cons_append,List.nil_append] using
      f011 (Q++([true]++L)) R
  have h2 : run0 table 7 (f (Q++([true]++L)) (Q++R))=some (f ([true]++L) (Q++(Q++R))) := by
    simpa only [f,Q,List.append_assoc,List.cons_append,List.nil_append] using
      f011 ([true]++L) (Q++R)
  have h := join0 (join0 h0 h1) h2
  rwa [show (13+2*j+14*k)+7+7=27+2*j+14*k by omega] at h

theorem markedOverflow (j k : Nat) (L : List Bool) :
    run0 table (58+4*j+24*k) (a j (rep U (k+1)++(M++(ZB++L))))=
      some (a (j+1) (rep ZB (k+2)++(M++L))) := by
  let R := rep P (j+1)
  have h0 := markerPrep j k (ZB++L)
  have h1 : run0 table 6 (f ([true]++(ZB++L)) (Q++(Q++(rep (Q++Q) k++(Q++R)))))=
      some (e1 L (Q++(Q++(Q++(rep (Q++Q) k++(Q++R)))))) := by
    simpa only [f,e1,ZB,Q,List.append_assoc,List.cons_append,List.nil_append] using
      frem1 L (Q++(Q++(rep (Q++Q) k++(Q++R))))
  rw [pairSandwich Q k R] at h1
  have h1' : run0 table 6 (f ([true]++(ZB++L)) (Q++(Q++(rep (Q++Q) k++(Q++R)))))=
      some (e1 L ((Q++Q)++(rep (Q++Q) (k+1)++R))) := by
    -- Rewrite only the output word, retaining the exact input from markerPrep.
    have h : run0 table 6 (f ([true]++(ZB++L)) (Q++(Q++(rep (Q++Q) k++(Q++R)))))=
        some (e1 L (Q++(Q++(Q++(rep (Q++Q) k++(Q++R)))))) := by
      simpa only [f,e1,ZB,Q,List.append_assoc,List.cons_append,List.nil_append] using
        frem1 L (Q++(Q++(rep (Q++Q) k++(Q++R))))
    have he : Q++(Q++(Q++(rep (Q++Q) k++(Q++R))))=
        (Q++Q)++(rep (Q++Q) (k+1)++R) := by
      rw [pairSandwich Q k R]
      simp only [rep,List.append_assoc]
    rwa [he] at h
  have h2 : run0 table 8 (e1 L ((Q++Q)++(rep (Q++Q) (k+1)++R)))=
      some (er (M++L) (rep (Q++Q) (k+1)++R)) := by
    simpa only [e1,er,Q,M,List.append_assoc,List.cons_append,List.nil_append] using
      emarker L (rep (Q++Q) (k+1)++R)
  have h3 := eZSweep (k+1) (M++L) R
  have h4 : run0 table 5 (er (rep ZB (k+1)++(M++L)) R)=
      some (ar (rep ZB (k+2)++(M++L)) (rep P j)) := by
    simpa only [er,ar,a0,ZB,R,P,rep,List.append_assoc,List.cons_append,List.nil_append] using
      efinish (rep ZB (k+1)++(M++L)) (rep P j)
  have h := join0 (join0 (join0 (join0 (join0 h0 h1') h2) h3) h4)
    (prefixRight j (rep ZB (k+2)++(M++L)))
  rwa [show (27+2*j+14*k)+6+8+10*(k+1)+5+(2*j+2)=58+4*j+24*k by omega] at h

def final (j k : Nat) : Z0 :=
  ⟨4,[true,true],[false,true,false,true,true]++
    (Q++(Q++(rep (Q++Q) k++(Q++rep P (j+1)))))⟩

theorem markedFinal (j k : Nat) :
    run0 table (33+2*j+14*k) (a j (rep U (k+1)++(M++S)))=
      some (final j k) := by
  let R := Q++(Q++(rep (Q++Q) k++(Q++rep P (j+1))))
  have h0 := markerPrep j k S
  have h1 : run0 table 6 (f ([true]++S) R)=some (final j k) := by
    simpa only [f,S,final,R,List.append_assoc,List.cons_append,List.nil_append] using finalMarker R
  have h := join0 h0 h1
  rwa [show (27+2*j+14*k)+6=33+2*j+14*k by omega] at h

#print axioms normal
#print axioms firstOverflow
#print axioms second0
#print axioms second2
#print axioms markedOverflow
#print axioms markedFinal
end BB6.Agent48E4B2Counter
