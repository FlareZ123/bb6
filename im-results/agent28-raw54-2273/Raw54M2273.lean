import SweepPumping

namespace BB6Coverage.Agent28Raw54M2273
open BB6Coverage Agent31Pump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true  => some (some ⟨false,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true  => some (some ⟨true,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true  => some (some ⟨false,false,4⟩)
  | 4,false => some (some ⟨true,true,1⟩)
  | 4,true  => some (some ⟨false,false,1⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true  => some (some ⟨false,true,1⟩)
  | _,_ => none

abbrev z (n : Nat) := List.replicate n false
abbrev o (n : Nat) := List.replicate n true
abbrev P : List Bool := [true,true,true,true,true,false]
abbrev Q : List Bool := [true,true,false,false,false,false]
abbrev H : List Bool := [false,false,false,false,true,true]
abbrev K : List Bool := [true,true,true,true,true,true,false]

def A (j n : Nat) (R : List Bool) : Z0 := ⟨0,z 2++rep P j++o (6*n),R⟩
def B (L R : List Bool) : Z0 := ⟨1,false::L,z 2++R⟩

theorem rotateQ (j : Nat) : o 2 ++ rep H j = rep Q j ++ o 2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change o 2 ++ H ++ rep H j = (Q ++ rep Q j) ++ o 2
    rw [List.append_assoc Q, ← ih]
    rfl

theorem repReplicate (b : Bool) (d n : Nat) : rep (List.replicate d b) n = List.replicate (d*n) b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep,ih,List.replicate_append_replicate,Nat.mul_succ,Nat.add_comm]

theorem scanPair (L R : List Bool) :
    run0 table 8 ⟨0,z 2++L,[false,false,true,true,false,false]++R⟩ =
      some ⟨0,z 2++P++L,R⟩ := by rfl

theorem scanPairNil (L : List Bool) :
    run0 table 8 ⟨0,z 2++L,[false,false,true,true]⟩ = some ⟨0,z 2++P++L,[]⟩ := by rfl

theorem scan (j n s : Nat) (R : List Bool) :
    run0 table (8*s) (A j n (z 2++rep Q s++R)) = some (A (s+j) n (z 2++R)) := by
  have H := sweepR table 0 (z 2) (z 2) Q P 8 (by intro L R; rfl) s (rep P j++o (6*n)) R
  have hr : rep P s ++ rep P j = rep P (s+j) := by
    clear H
    induction s with
    | zero => simp [rep]
    | succ s ih => rw [Nat.succ_add]; simp [rep,List.append_assoc,ih]
  simpa only [A,List.append_assoc,← List.append_assoc (rep P s) (rep P j),hr] using H

theorem resetEntry (L R : List Bool) :
    run0 table 7 ⟨0,z 2++L,z 3++R⟩ = some (B L (o 2++R)) := by rfl

theorem resetEntryNil (L : List Bool) :
    run0 table 7 ⟨0,z 2++L,[]⟩ = some (B L (o 2)) := by rfl

theorem sweepP (j : Nat) (L R : List Bool) :
    run0 table (10*j) (B (rep P j++L) R) = some (B L (rep H j++R)) := by
  exact sweepL table 1 [false] (z 2) P H 10 (by intro L R; rfl) j L R

theorem sweepK (j : Nat) (L R : List Bool) :
    run0 table (12*j) (B (true::(rep P j++L)) R) = some (B (true::L) (rep H j++R)) := by
  exact sweepL table 1 [false,true] (z 2) P H 12 (by intro L R; rfl) j L R

theorem openErase (k : Nat) (L R : List Bool) :
    run0 table 6 (B (o (k+6)++L) R) = some ⟨1,o (k+5)++L,z 2++o 2++R⟩ := by rfl

theorem eraseEven (k : Nat) (L R : List Bool) :
    run0 table (2*k) ⟨1,o (2*k)++L,R⟩ = some ⟨1,L,z (2*k)++R⟩ := by
  have H := sweepL table 1 [] [] (o 2) (z 2) 2 (by intro L R; rfl) k L R
  simpa only [repReplicate,List.nil_append] using H

theorem eraseOdd (k : Nat) (R : List Bool) :
    run0 table (2*k+1) ⟨1,o (2*k+1),R⟩ = some ⟨4,[],z (2*k+1)++R⟩ := by
  have a := eraseEven k [true] R
  have b : run0 table 1 ⟨1,[true],z (2*k)++R⟩ = some ⟨4,[],false::(z (2*k)++R)⟩ := by rfl
  have H := join0 a b
  simpa only [← List.replicate_succ',List.append_assoc,List.replicate_succ,List.cons_append] using H

theorem resetFinish (R : List Bool) :
    run0 table 21 ⟨4,[],z 7++R⟩ = some (A 0 1 (z 2++R)) := by rfl

theorem rebuildOne (L R : List Bool) :
    run0 table 9 ⟨1,z 2++L,z 3++R⟩ = some ⟨1,z 2++o 3++L,R⟩ := by rfl

theorem rebuildBlank (R : List Bool) :
    run0 table 9 ⟨1,[],z 3++R⟩ = some ⟨1,z 2++o 3,R⟩ := by rfl

theorem rebuild (k : Nat) (R : List Bool) :
    run0 table (9*(k+1)) ⟨1,[],z (3*(k+1))++R⟩ = some ⟨1,z 2++o (3*(k+1)),R⟩ := by
  have a := rebuildBlank (z (3*k)++R)
  have b := sweepR table 1 (z 2) [] (z 3) (o 3) 9 (by intro L R; rfl) k (o 3) R
  simp only [repReplicate,List.nil_append] at b
  have H := join0 a b
  rw [Nat.mul_succ,Nat.add_comm (9*k) 9]
  simp only [List.append_assoc,← List.append_assoc (o (3*k)) (o 3),List.replicate_append_replicate] at H
  simpa only [Nat.mul_succ,List.replicate_append_replicate,Nat.add_comm (3*k) 3,← List.append_assoc] using H

theorem growFinish (L R : List Bool) :
    run0 table 14 ⟨1,z 2++L,[false,false,true,true,false,false,false,false]++R⟩ =
      some ⟨0,z 2++o 6++L,z 2++R⟩ := by rfl

theorem fourEntry (L R : List Bool) :
    run0 table 10 ⟨0,z 2++L,[false,false,true,true,true,true,false,false]++R⟩ = some (B (K++L) R) := by rfl

theorem fourEntryNil (L : List Bool) :
    run0 table 10 ⟨0,z 2++L,[false,false,true,true,true,true]⟩ = some ⟨1,false::(K++L),[]⟩ := by rfl


theorem repAdd (X : List Bool) (a b : Nat) : rep X a ++ rep X b = rep X (a+b) := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [Nat.succ_add]; simp [rep,ih]

theorem resetCore (j m : Nat) (R : List Bool) :
    run0 table (10*j+6*m+32) (B (rep P j++o (6*(m+1))) (o 2++R)) =
      some (A 0 1 (z (6*m+2)++rep Q j++o 4++R)) := by
  let W := rep H j++(o 2++R)
  have a := sweepP j (o (6*(m+1))) (o 2++R)
  have b : run0 table 6 (B (o (6*(m+1))) W) =
      some ⟨1,o (6*m+5),z 2++o 2++W⟩ := by
    simpa only [Nat.mul_succ,List.append_nil] using openErase (6*m) [] W
  have c := eraseOdd (3*m+2) (z 2++o 2++W)
  rw [show 2*(3*m+2)+1 = 6*m+5 by omega] at c
  have d := resetFinish (z (6*m)++(o 2++W))
  have ab := join0 a b
  have abc := join0 ab c
  have er : z (6*m+5)++z 2 = z 7++z (6*m) := by
    rw [List.replicate_append_replicate,List.replicate_append_replicate]; congr 1; omega
  rw [List.append_assoc (z 2) (o 2) W,← List.append_assoc (z (6*m+5)) (z 2),er] at abc
  simp only [List.append_assoc] at abc d
  have h := join0 abc d
  rw [show 10*j+6*m+32 = 10*j+6+(6*m+5)+21 by omega]
  dsimp only [W] at h
  simp only [← List.append_assoc (o 2) (rep H j),rotateQ] at h
  simp only [← List.append_assoc (z 2) (z (6*m)),List.replicate_append_replicate] at h
  simpa only [List.append_assoc,← List.append_assoc (o 2) (o 2),List.replicate_append_replicate,Nat.add_comm 2 (6*m)] using h

theorem reset (j m : Nat) (R : List Bool) :
    run0 table (7+(10*j+6*m+32)) (A j (m+1) (z 3++R)) =
      some (A 0 1 (z (6*m+2)++rep Q j++o 4++R)) := by
  exact join0 (resetEntry (rep P j++o (6*(m+1))) R) (resetCore j m R)

theorem resetNil (j m : Nat) :
    run0 table (7+(10*j+6*m+32)) (A j (m+1) []) =
      some (A 0 1 (z (6*m+2)++rep Q j++o 4)) := by
  have h := join0 (resetEntryNil (rep P j++o (6*(m+1)))) (resetCore j m [])
  simpa only [A,List.append_nil,List.append_assoc] using h

theorem growCore (j m : Nat) (W : List Bool) :
    run0 table (24*(m+1)+20) (B (true::o (6*(m+1))) (rep H (j+1)++W)) =
      some (A 0 (m+2) (z 2++rep Q j++o 2++W)) := by
  have a : run0 table 6 (B (true::o (6*(m+1))) (rep H (j+1)++W)) =
      some ⟨1,o (6*(m+1)),z 2++o 2++(rep H (j+1)++W)⟩ := by
    simpa only [List.append_nil,Nat.mul_succ,List.replicate_succ] using openErase (6*m+1) [] (rep H (j+1)++W)
  have b := eraseEven (3*(m+1)) [] (z 2++o 2++(rep H (j+1)++W))
  rw [List.append_nil,show 2*(3*(m+1))=6*(m+1) by omega] at b
  have c := rebuild (2*m+1) (z 2++o 2++(rep H (j+1)++W))
  rw [show 3*(2*m+1+1)=6*(m+1) by omega] at c
  have d := growFinish (o (6*(m+1))) (o 2++rep H j++W)
  have ab := join0 a b
  have abc := join0 ab c
  have h := join0 abc d
  rw [show 24*(m+1)+20 = 6+6*(m+1)+9*(2*m+1+1)+14 by omega]
  simp only [← List.append_assoc (o 2) (rep H j),rotateQ] at h
  unfold A
  rw [show 6*(m+2)=6*(m+1)+6 by omega]
  simpa only [A,rep,List.nil_append,List.append_assoc,← List.append_assoc (o 6) (o (6*(m+1))),List.replicate_append_replicate,Nat.add_comm 6 (6*(m+1))] using h

theorem sweepKNil (L : List Bool) :
    run0 table 12 ⟨1,false::(K++L),[]⟩ = some (B (true::L) H) := by rfl

theorem four (j m : Nat) (W : List Bool) :
    run0 table (10+12*(j+1)+(24*(m+1)+20)) (A j (m+1) (z 2++o 4++z 2++W)) =
      some (A 0 (m+2) (z 2++rep Q j++o 2++W)) := by
  have a := fourEntry (rep P j++o (6*(m+1))) W
  have b := sweepK (j+1) (o (6*(m+1))) W
  have h := join0 (join0 a b) (growCore j m W)
  simpa only [A,List.append_assoc,List.cons_append,List.nil_append,List.replicate_succ,List.replicate_zero] using h

theorem fourNil (j m : Nat) :
    run0 table (10+12*(j+1)+(24*(m+1)+20)) (A j (m+1) (z 2++o 4)) =
      some (A 0 (m+2) (z 2++rep Q j++o 2)) := by
  have a := fourEntryNil (rep P j++o (6*(m+1)))
  have b := sweepKNil (rep P j++o (6*(m+1)))
  have c := sweepK j (o (6*(m+1))) H
  have h := join0 (join0 a b) c
  rw [rep_snoc H j] at h
  have d := growCore j m []
  simp only [List.append_nil] at d
  have h' := join0 h d
  rw [show 10+12*(j+1)+(24*(m+1)+20)=10+12+12*j+(24*(m+1)+20) by omega]
  simpa only [A,List.append_nil,List.append_assoc,List.cons_append,List.nil_append,List.replicate_succ,List.replicate_zero] using h'

def F (L R : List Bool) : Z0 := ⟨5,true::L,false::R⟩
def special (s j n : Nat) (R : List Bool) : Z0 := ⟨0,z 2++rep P s++K++rep P j++o (6*n),R⟩

theorem combineStart (L R : List Bool) :
    run0 table 12 ⟨0,z 2++L,false::(Q++R)⟩ = some (F (K++L) R) := by rfl

theorem combineScan (s : Nat) (L R : List Bool) :
    run0 table (12*s) (F L (rep Q s++R)) = some (F (rep P s++L) R) := by
  exact sweepR table 5 [true] [false] Q P 12 (by intro L R; rfl) s L R

theorem combineFinish (L R : List Bool) :
    run0 table 9 (F L (o 4++z 5++R)) = some ⟨0,z 2++P++L,z 3++R⟩ := by rfl

theorem combineFinishNil (L : List Bool) :
    run0 table 9 (F L (o 4)) = some ⟨0,z 2++P++L,[]⟩ := by rfl

theorem combineZero (L R : List Bool) :
    run0 table 9 ⟨0,z 2++L,false::(o 4++z 5++R)⟩ = some ⟨0,z 2++K++L,z 3++R⟩ := by rfl

theorem combineZeroNil (L : List Bool) :
    run0 table 9 ⟨0,z 2++L,false::(o 4)⟩ = some ⟨0,z 2++K++L,[]⟩ := by rfl

theorem toSpecial (s j n : Nat) (R : List Bool) :
    run0 table (12*s+9) (A j n (false::(rep Q s++o 4++z 5++R))) =
      some (special s j n (z 3++R)) := by
  cases s with
  | zero => simpa only [A,special,rep,List.nil_append,List.append_assoc] using combineZero (rep P j++o (6*n)) R
  | succ s =>
    let L := K++rep P j++o (6*n)
    have a := combineStart (rep P j++o (6*n)) (rep Q s++(o 4++z 5++R))
    have b := combineScan s L (o 4++z 5++R)
    have c := combineFinish (rep P s++L) R
    have h := join0 (join0 a b) c
    rw [show 12*(s+1)+9=12+12*s+9 by omega]
    simpa only [A,special,L,rep,List.append_assoc] using h

theorem toSpecialNil (s j n : Nat) :
    run0 table (12*s+9) (A j n (false::(rep Q s++o 4))) = some (special s j n []) := by
  cases s with
  | zero => simpa only [A,special,rep,List.nil_append,List.append_assoc] using combineZeroNil (rep P j++o (6*n))
  | succ s =>
    let L := K++rep P j++o (6*n)
    have a := combineStart (rep P j++o (6*n)) (rep Q s++o 4)
    have b := combineScan s L (o 4)
    have c := combineFinishNil (rep P s++L)
    have h := join0 (join0 a b) c
    rw [show 12*(s+1)+9=12+12*s+9 by omega]
    simpa only [A,special,L,rep,List.append_assoc] using h

theorem specialCore (s j m : Nat) (W : List Bool) :
    run0 table (10*s+12*(j+1)+(24*(m+1)+20))
      (B (rep P s++K++rep P j++o (6*(m+1))) W) =
      some (A 0 (m+2) (z 2++rep Q (j+s)++o 2++W)) := by
  have a := sweepP s (K++rep P j++o (6*(m+1))) W
  have b := sweepK (j+1) (o (6*(m+1))) (rep H s++W)
  have ab := join0 a b
  rw [← List.append_assoc (rep H (j+1)) (rep H s),repAdd] at ab
  rw [show j+1+s=j+s+1 by omega] at ab
  simpa only [List.append_assoc] using join0 ab (growCore (j+s) m W)

theorem combine (s j m : Nat) (R : List Bool) :
    run0 table (12*s+9+7+(10*s+12*(j+1)+(24*(m+1)+20)))
      (A j (m+1) (false::(rep Q s++o 4++z 5++R))) =
      some (A 0 (m+2) (z 2++rep Q (j+s)++o 4++R)) := by
  have a := toSpecial s j (m+1) R
  have b := resetEntry (rep P s++K++rep P j++o (6*(m+1))) R
  have c := specialCore s j m (o 2++R)
  have h := join0 (join0 a b) c
  simpa only [List.append_assoc,← List.append_assoc (o 2) (o 2),List.replicate_append_replicate] using h

theorem combineNil (s j m : Nat) :
    run0 table (12*s+9+7+(10*s+12*(j+1)+(24*(m+1)+20)))
      (A j (m+1) (false::(rep Q s++o 4))) =
      some (A 0 (m+2) (z 2++rep Q (j+s)++o 4)) := by
  have a := toSpecialNil s j (m+1)
  have b := resetEntryNil (rep P s++K++rep P j++o (6*(m+1)))
  have c := specialCore s j m (o 2)
  have h := join0 (join0 a b) c
  simpa only [List.append_assoc,← List.append_assoc (o 2) (o 2),List.replicate_append_replicate] using h

-- A complete pass over the leading pair group and its four-one terminator.
theorem scanLast (j n : Nat) (R : List Bool) :
    run0 table (8*j+8) (A 0 n (z 2++rep Q j++o 2++z 2++R)) = some (A (j+1) n R) := by
  have a := scan 0 n j (o 2++z 2++R)
  have b := scanPair (rep P j++o (6*n)) R
  have h := join0 a b
  simpa only [A,rep,List.nil_append,List.append_assoc] using h

theorem scanLastNil (j n : Nat) :
    run0 table (8*j+8) (A 0 n (z 2++rep Q j++o 2)) = some (A (j+1) n []) := by
  have a := scan 0 n j (o 2)
  have b := scanPairNil (rep P j++o (6*n))
  have h := join0 a b
  simpa only [A,rep,List.nil_append,List.append_assoc] using h

def phaseCost (j m : Nat) := 8*j+(10+12*(j+1)+(24*(m+1)+20))+(8*j+8)

theorem phase (j m : Nat) (R : List Bool) :
    run0 table (phaseCost j m) (A 0 (m+1) (z 2++rep Q j++o 4++z 4++R)) = some (A (j+1) (m+2) R) := by
  have a := scan 0 (m+1) j (o 4++z 4++R)
  have b := four j m (z 2++R)
  have c := scanLast j (m+2) R
  simp only [List.append_assoc] at c b
  have h := join0 (join0 a b) c
  simpa only [phaseCost,List.append_assoc] using h

theorem phaseNil (j m : Nat) :
    run0 table (phaseCost j m) (A 0 (m+1) (z 2++rep Q j++o 4)) = some (A (j+1) (m+2) []) := by
  have a := scan 0 (m+1) j (o 4)
  have b := fourNil j m
  have c := scanLastNil j (m+2)
  exact join0 (join0 a b) c

-- Deep gaps are 10 modulo 12. Only the first gap is 5 modulo 12.
inductive Deep : List Bool → Prop
  | nil : Deep []
  | group (g s : Nat) {W : List Bool} : Deep W → Deep (z (12*g+10)++rep Q s++o 4++W)
inductive Tail : List Bool → Prop
  | nil : Tail []
  | group (g s : Nat) {W : List Bool} : Deep W → Tail (z (12*g+5)++rep Q s++o 4++W)

def sectionA (n j : Nat) (W : List Bool) := A 0 (2*n+1) (z 2++rep Q j++o 4++W)

def Live (a b : Z0) : Prop := ∃ t, 0<t ∧ run0 table t a = some b

theorem livePrepend {a b c : Z0} {t : Nat} (h : run0 table t a = some b) (g : Live b c) : Live a c := by
  obtain ⟨s,hs,hr⟩ := g
  exact ⟨t+s,by omega,join0 h hr⟩

theorem resetTwice (j n : Nat) (R : List Bool) :
    Live (A j (2*n+2) (z 3++R)) (sectionA 0 0 (z (12*n+5)++rep Q j++o 4++R)) := by
  have a := reset j (2*n+1) R
  have b := reset 0 0 (z (12*n+5)++rep Q j++o 4++R)
  have eq : z (6*(2*n+1)+2) = z 3++z (12*n+5) := by
    rw [List.replicate_append_replicate]; congr 1; omega
  rw [eq] at a
  simp only [List.append_assoc] at a b
  have h := join0 a b
  refine ⟨7+(10*j+6*(2*n+1)+32)+39,by omega,?_⟩
  · simpa only [sectionA,rep,List.nil_append,List.append_assoc] using h

theorem resetTwiceNil (j n : Nat) :
    Live (A j (2*n+2) []) (sectionA 0 0 (z (12*n+5)++rep Q j++o 4)) := by
  have a := resetNil j (2*n+1)
  have b := reset 0 0 (z (12*n+5)++rep Q j++o 4)
  have eq : z (6*(2*n+1)+2) = z 3++z (12*n+5) := by
    rw [List.replicate_append_replicate]; congr 1; omega
  rw [eq] at a
  simp only [List.append_assoc] at a b
  have h := join0 a b
  refine ⟨7+(10*j+6*(2*n+1)+32)+39,by omega,?_⟩
  · simpa only [sectionA,rep,List.nil_append,List.append_assoc] using h

theorem advance (n j : Nat) (W : List Bool) (hw : Tail W) :
    ∃ n' j' T, Tail T ∧ Live (sectionA n j W) (sectionA n' j' T) := by
  cases hw with
  | nil =>
    have a := phaseNil j (2*n)
    have h := livePrepend a (resetTwiceNil (j+1) n)
    refine ⟨0,0,z (12*n+5)++rep Q (j+1)++o 4,?_,?_⟩
    · simpa only [List.append_nil] using Tail.group n (j+1) Deep.nil
    · simpa only [sectionA,List.append_nil] using h
  | @group g s W hW =>
    let R := rep Q s++o 4++W
    have a := phase j (2*n) (z (12*g+1)++R)
    have eq : z 4++z (12*g+1) = z (12*g+5) := by
      rw [List.replicate_append_replicate]; congr 1; omega
    simp only [List.append_assoc] at a
    rw [← List.append_assoc (z 4) (z (12*g+1)),eq] at a
    have aa : run0 table (phaseCost j (2*n)) (sectionA n j (z (12*g+5)++rep Q s++o 4++W)) =
        some (A (j+1) (2*n+2) (z (12*g+1)++R)) := by
      simpa only [sectionA,R,List.append_assoc] using a
    cases g with
    | zero =>
      cases hW with
      | nil =>
        have b := combineNil s (j+1) (2*n+1)
        refine ⟨n+1,j+1+s,[],.nil,?_⟩
        apply livePrepend aa
        refine ⟨12*s+9+7+(10*s+12*(j+1+1)+(24*(2*n+1+1)+20)),by omega,?_⟩
        simpa only [sectionA,R,List.append_nil,show z (12*0+1)=[false] by rfl,List.cons_append,List.nil_append,show 2*(n+1)+1=2*n+1+2 by omega] using b
      | @group g' s' T hT =>
        have b := combine s (j+1) (2*n+1) (z (12*g'+5)++rep Q s'++o 4++T)
        have eq : z 5++z (12*g'+5) = z (12*g'+10) := by
          rw [List.replicate_append_replicate]; congr 1; omega
        refine ⟨n+1,j+1+s,z (12*g'+5)++rep Q s'++o 4++T,.group g' s' hT,?_⟩
        apply livePrepend aa
        refine ⟨12*s+9+7+(10*s+12*(j+1+1)+(24*(2*n+1+1)+20)),by omega,?_⟩
        simp only [List.append_assoc] at b
        rw [← List.append_assoc (z 5) (z (12*g'+5)),eq] at b
        simpa only [sectionA,R,List.append_assoc,show z (12*0+1)=[false] by rfl,List.cons_append,List.nil_append,show 2*(n+1)+1=2*n+1+2 by omega] using b
    | succ g =>
      have eq : z (12*(g+1)+1) = z 3++z (12*g+10) := by
        rw [List.replicate_append_replicate]; congr 1; omega
      rw [eq] at aa
      let T := z (12*g+10)++rep Q s++o 4++W
      have b := resetTwice (j+1) n T
      refine ⟨0,0,z (12*n+5)++rep Q (j+1)++o 4++T,.group n (j+1) (.group g s hW),?_⟩
      have h := livePrepend aa (by simpa only [T,R,List.append_assoc] using b)
      simpa only [T,List.append_assoc] using h

theorem seed : run0 table 60 ⟨0,[],[]⟩ = some (sectionA 0 0 []) := by decide

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t n j W, k≤t ∧ Tail W ∧ run0 table t ⟨0,[],[]⟩ = some (sectionA n j W) := by
    intro k
    induction k with
    | zero => exact ⟨60,0,0,[],by omega,.nil,seed⟩
    | succ k ih =>
      obtain ⟨t,n,j,W,ht,hW,hr⟩ := ih
      obtain ⟨n',j',T,hT,s,hs,H⟩ := advance n j W hW
      exact ⟨t+s,n',j',T,by omega,hT,join0 hr H⟩
  intro k
  obtain ⟨t,n,j,W,ht,_,hr⟩ := arbitrary k
  have hz : (Agent50Zipper.zrun table t start).map project = some (sectionA n j W) :=
    (run_project table t start).trans hr
  cases h : Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some u =>
    have H := Agent50Zipper.zrun_sound table m hm t start u h
    rw [start_embed] at H
    rw [show t=k+(t-k) by omega,run_append] at H
    cases he : run m k blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms never
end BB6Coverage.Agent28Raw54M2273
