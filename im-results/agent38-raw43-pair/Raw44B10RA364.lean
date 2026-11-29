import SweepPumping
import WeightedTNF

set_option maxHeartbeats 0
namespace BB6.Agent38Raw44B10RA364
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

/- Literal 1RB1LE_1RC0RA_0RD1RC_1LD1LB_0LA0LF_---0RA.
   F0 absent. Exact source candidate for the proof in Raw44-364.md. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,true => some (some ⟨false,true,0⟩)
  | _,_ => none

abbrev X : List Bool := [false,true]
abbrev Y : List Bool := [true,false]
abbrev TT : List Bool := [true,true]
abbrev U : List Bool := [true,true,true]
def o (n : Nat) := rep [true] n

theorem rep_add' (P : List Bool) (a b : Nat) :
    rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem ones_add (a b : Nat) : o a ++ o b = o (a+b) :=
  (rep_add' [true] a b).symm

theorem pair_ones (n : Nat) : rep TT n = o (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      rep TT (n+1) = TT ++ rep TT n := rfl
      _ = o 2 ++ o (2*n) := by rw [ih]
      _ = o (2*(n+1)) := by rw [ones_add]; congr 1; omega

theorem triple_ones (n : Nat) : rep U n = o (3*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      rep U (n+1) = U ++ rep U n := rfl
      _ = o 3 ++ o (3*n) := by rw [ih]
      _ = o (3*(n+1)) := by rw [ones_add]; congr 1; omega

theorem rotY (j : Nat) : [true]++rep X j = rep Y j++[true] :=
  rotate true [false] j

theorem yword (j : Nat) : [true]++(rep X j++[false]) = rep Y (j+1) := by
  rw [← List.append_assoc,rotY,List.append_assoc]
  exact (rep_snoc Y j).trans rfl

def S (L : List Bool) (j d : Nat) : Z0 :=
  ⟨4,[false]++L,[true]++rep X j++o d⟩
def sec (a j d : Nat) : Z0 := S (rep U a) j d

-- All these finite equalities keep the arbitrary tails unchanged.
theorem start2 (R : List Bool) :
    run0 table 2 ⟨4,[false],R⟩ = some ⟨1,[false,true],R⟩ := rfl
theorem pairB (L R : List Bool) :
    run0 table 4 ⟨1,[false]++L,[true]++X++R⟩ =
      some ⟨1,[false]++TT++L,[true]++R⟩ := rfl
theorem endB0 (L : List Bool) :
    run0 table 8 ⟨1,[false]++L,[true]⟩ =
      some ⟨4,[false]++L,[true,true,true]⟩ := rfl
theorem endB1 (L : List Bool) :
    run0 table 9 ⟨1,[false]++L,[true,true]⟩ =
      some ⟨4,[false,true]++L,[true,true,true]⟩ := rfl
theorem pre4 (L R : List Bool) :
    run0 table 4 ⟨4,[false]++U++L,R⟩ =
      some ⟨0,[false,false]++L,Y++R⟩ := rfl
theorem pairA (L R : List Bool) :
    run0 table 2 ⟨0,[false]++L,Y++R⟩ =
      some ⟨0,[false]++X++L,R⟩ := rfl
theorem turn3 (L R : List Bool) :
    run0 table 3 ⟨0,[false]++L,[true,true]++R⟩ =
      some ⟨4,[false,true]++L,[true]++R⟩ := rfl
theorem turn10 (L : List Bool) :
    run0 table 10 ⟨0,[false]++L,[true]⟩ =
      some ⟨4,[false,false,true]++L,[true,true,true]⟩ := rfl
theorem pairE (L R : List Bool) :
    run0 table 2 ⟨4,[false]++Y++L,R⟩ =
      some ⟨4,[false]++L,Y++R⟩ := rfl
theorem convert12 (L : List Bool) :
    run0 table 12 ⟨4,[false]++X++L,[true,true,true]⟩ =
      some ⟨4,[false]++o 4++L,[true,true,true]⟩ := rfl

theorem fill_prefix (j d : Nat) :
    run0 table (2+4*j) (S [] j d) =
      some ⟨1,[false]++o (2*j+1),[true]++o d⟩ := by
  have h1 := start2 ([true]++rep X j++o d)
  have h2 := sweepR table 1 [false] [true] X TT 4 pairB j [true] (o d)
  have h3 : run0 table (4*j) ⟨1,[false,true],[true]++rep X j++o d⟩ =
      some ⟨1,[false]++o (2*j+1),[true]++o d⟩ := by
    rw [pair_ones] at h2
    have h : o (2*j)++[true] = o (2*j+1) := ones_add (2*j) 1
    simpa only [List.append_assoc,h] using h2
  exact join0 h1 h3

theorem fill0 (j : Nat) :
    run0 table (4*j+10) (S [] j 0) = some (S (o (2*j+1)) 0 2) := by
  have H := join0 (fill_prefix j 0) (endB0 (o (2*j+1)))
  rw [show 4*j+10=2+4*j+8 by omega]
  exact H

theorem fill1 (j : Nat) :
    run0 table (4*j+11) (S [] j 1) = some (S (o (2*j+2)) 0 2) := by
  have H := join0 (fill_prefix j 1) (endB1 (o (2*j+1)))
  rw [show 4*j+11=2+4*j+9 by omega]
  have h : [true]++o (2*j+1) = o (2*j+2) := by
    change o 1++o (2*j+1) = _
    rw [ones_add,show 1+(2*j+1)=2*j+2 by omega]
  simpa only [S,List.append_assoc,h] using H

theorem prep (L : List Bool) (j d : Nat) :
    run0 table (4+2*(j+1)) (S (U++L) j d) =
      some ⟨0,[false]++rep X (j+1)++[false]++L,[true]++o d⟩ := by
  have h1 := pre4 L ([true]++rep X j++o d)
  have h1' : run0 table 4 (S (U++L) j d) =
      some ⟨0,[false,false]++L,rep Y (j+1)++([true]++o d)⟩ := by
    have hr : Y++([true]++rep X j++o d) =
        rep Y (j+1)++([true]++o d) := by
      rw [← List.append_assoc [true] (rep X j) (o d),rotY]
      simp only [rep,List.append_assoc]
    simpa only [S,List.append_assoc,hr] using h1
  have h2 := sweepR table 0 [false] [] Y X 2 pairA (j+1)
    ([false]++L) ([true]++o d)
  simp only [List.nil_append,List.append_assoc] at h2
  simpa only [List.append_assoc] using join0 h1' h2

theorem left_sweep (L : List Bool) (a j d : Nat) :
    run0 table (2*a) (S (rep Y a++L) j d) = some (S L (a+j) d) := by
  have h := sweepL table 4 [false] [] Y Y 2 pairE a L ([true]++rep X j++o d)
  have hr : rep Y a++([true]++rep X j++o d) =
      [true]++rep X (a+j)++o d := by
    rw [rep_add']
    simp only [List.append_assoc]
    rw [← List.append_assoc (rep Y a) [true] (rep X j++o d),← rotY]
    simp only [List.append_assoc]
  simpa only [S,List.nil_append,List.append_assoc,hr] using h

theorem pos_transfer (L : List Bool) (j d : Nat) :
    run0 table (4*j+13) (S (U++L) j (d+1)) = some (S L (j+2) d) := by
  have h1 := prep L j (d+1)
  have h2 := turn3 (rep X (j+1)++[false]++L) (o d)
  have h3 : run0 table 3
      ⟨0,[false]++rep X (j+1)++[false]++L,[true]++o (d+1)⟩ =
      some (S (rep Y (j+2)++L) 0 d) := by
    have hl : [false,true]++(rep X (j+1)++[false]++L) =
        [false]++(rep Y (j+2)++L) := by
      change [false]++([true]++(rep X (j+1)++[false]++L)) = _
      rw [← List.append_assoc (rep X (j+1)) [false] L,
        ← List.append_assoc [true] (rep X (j+1)++[false]) L,yword]
    simpa only [S,rep,List.append_assoc,hl] using h2
  have H := join0 (join0 h1 h3) (left_sweep L (j+2) 0 d)
  rw [show 4*j+13=4+2*(j+1)+3+2*(j+2) by omega]
  simpa only [Nat.add_zero] using H

theorem zero_transfer (L : List Bool) (j : Nat) :
    run0 table (4*j+45) (S (U++L) j 0) = some (S L (j+4) 1) := by
  let K := rep X (j+1)++[false]++L
  have h1 := prep L j 0
  have h2 := turn10 K
  have h3 := convert12 K
  have h23 : run0 table (10+12) ⟨0,[false]++K,[true]⟩ =
      some (S (o 4++K) 0 2) := by
    exact join0 h2 h3
  have h4 := pos_transfer ([true]++K) 0 1
  have hl : [true]++K = rep Y (j+2)++L := by
    unfold K
    rw [← List.append_assoc (rep X (j+1)) [false] L,
      ← List.append_assoc [true] (rep X (j+1)++[false]) L,yword]
  have h4' : run0 table 13 (S (o 4++K) 0 2) =
      some (S (rep Y (j+2)++L) 2 1) := by
    rw [← hl]
    exact h4
  have h5 := left_sweep L (j+2) 2 1
  have h1' : run0 table (4+2*(j+1)) (S (U++L) j 0) =
      some ⟨0,[false]++K,[true]⟩ := by
    simpa only [K,List.append_assoc] using h1
  have H := join0 (join0 (join0 h1' h23) h4') h5
  rw [show 4*j+45=4+2*(j+1)+(10+12)+13+2*(j+2) by omega]
  simpa only [show j+2+2=j+4 by omega] using H

theorem sec_pos (a j d : Nat) :
    run0 table (4*j+13) (sec (a+1) j (d+1)) =
      some (sec a (j+2) d) := pos_transfer (rep U a) j d

theorem sec_zero (a j : Nat) :
    run0 table (4*j+45) (sec (a+1) j 0) =
      some (sec a (j+4) 1) := zero_transfer (rep U a) j

theorem pair (a j : Nat) :
    run0 table (8*j+66) (sec (a+2) j 1) = some (sec a (j+6) 1) := by
  have H := join0 (sec_pos (a+1) j 0) (sec_zero a (j+2))
  rw [show 8*j+66=(4*j+13)+(4*(j+2)+45) by omega]
  simpa only [show j+2+4=j+6 by omega] using H

def pairClock (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 8*j+66+pairClock (j+6) k

theorem pairLoop (a j k : Nat) :
    run0 table (pairClock j k) (sec (a+2*k) j 1) =
      some (sec a (j+6*k) 1) := by
  induction k generalizing j with
  | zero => simp [pairClock,run0]
  | succ k ih =>
    have H := join0 (pair (a+2*k) j) (ih (j+6))
    simpa only [pairClock,show a+2*(k+1)=a+2*k+2 by omega,
      show j+6+6*k=j+6*(k+1) by omega] using H

def stage0 (k : Nat) := sec 0 (3*k+1) 0
def stage1 (k : Nat) := sec 0 (3*k+2) 1
def clock0 (k : Nat) := 4*(3*k+1)+10+13+pairClock 2 k
def clock1 (k : Nat) := 4*(3*k+2)+11+13+pairClock 2 k+(4*(2+6*k)+13)

theorem growth0 (k : Nat) :
    run0 table (clock0 k) (stage0 k) = some (stage1 (2*k)) := by
  have h := fill0 (3*k+1)
  have h' : run0 table (4*(3*k+1)+10) (stage0 k) =
      some (sec (2*k+1) 0 2) := by
    unfold stage0 sec
    rw [triple_ones,show 3*(2*k+1)=2*(3*k+1)+1 by omega]
    exact h
  have H := join0 (join0 h' (sec_pos (2*k) 0 1)) (pairLoop 0 2 k)
  simpa only [clock0,stage1,Nat.zero_add,show 2+6*k=3*(2*k)+2 by omega] using H

theorem growth1 (k : Nat) :
    run0 table (clock1 k) (stage1 k) = some (stage0 (2*k+1)) := by
  have h := fill1 (3*k+2)
  have h' : run0 table (4*(3*k+2)+11) (stage1 k) =
      some (sec (2*k+1+1) 0 2) := by
    unfold stage1 sec
    rw [triple_ones,show 3*(2*k+1+1)=2*(3*k+2)+2 by omega]
    exact h
  have h2 := join0 h' (sec_pos (2*k+1) 0 1)
  have h3 : run0 table (pairClock 2 k) (sec (2*k+1) 2 1) =
      some (sec 1 (2+6*k) 1) := by
    simpa only [show 1+2*k=2*k+1 by omega] using pairLoop 1 2 k
  have H := join0 (join0 h2 h3) (sec_pos 0 (2+6*k) 0)
  simpa only [clock1,stage0,show 2+6*k+2=3*(2*k+1)+1 by omega] using H

def parameter : Nat → Nat
  | 0 => 0
  | k+1 => 4*parameter k+2

theorem entry : run0 table 33 ⟨0,[],[]⟩ = some (stage1 0) := by decide

theorem two_returns (k : Nat) :
    run0 table (clock1 k+clock0 (2*k+1)) (stage1 k) =
      some (stage1 (4*k+2)) := by
  have H := join0 (growth1 k) (growth0 (2*k+1))
  simpa only [show 2*(2*k+1)=4*k+2 by omega] using H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun k => stage1 (parameter k)) 33
    (fun k => clock1 (parameter k)+clock0 (2*parameter k+1)) entry
    (by intro k; unfold clock0 clock1; omega)
    (by intro k; exact two_returns (parameter k)) m hm

theorem cover (B : Nat) : Cover (WeightedBound B) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms two_returns
#print axioms never
#print axioms cover
end BB6.Agent38Raw44B10RA364
