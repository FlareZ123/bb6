import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent7D116EvenGaps
open BB6Coverage BB6Coverage.Agent31Pump Lean
syntax "w" str : term
macro_rules
  | `(w $s:str) => do
    let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else `(false)
    `([$xs.toArray,*])

/-- Exact D116 residual, F1 is the only unspecified instruction. -/
def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => some (some ⟨false,false,0⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨false,true,5⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true => some (some ⟨false,false,4⟩)
  | 3, false => some (some ⟨false,false,3⟩)
  | 3, true => some (some ⟨true,false,4⟩)
  | 4, false => some (some ⟨false,true,0⟩)
  | 4, true => some (some ⟨true,false,2⟩)
  | 5, false => some (some ⟨false,true,1⟩)
  | 5, true => none
  | _, _ => none

abbrev U (n : Nat) := rep (w "11") n
abbrev V (n : Nat) := rep (w "10") n
abbrev Z (n : Nat) := rep (w "00") n
abbrev RZ (n : Nat) := rep [false] n
def D (L R : List Bool) : Z0 := ⟨3,L,R⟩
def C (L R : List Bool) : Z0 := ⟨2,L,R⟩
def E (L R : List Bool) : Z0 := ⟨4,L,R⟩
def F (L R : List Bool) : Z0 := ⟨5,L,R⟩

private theorem leftPad (q : Fin 6) (n : Nat) (R : List Bool) :
    run0 table (n+1) ⟨q,[],R⟩ =
    run0 table (n+1) ⟨q,[false],R⟩ := by rfl

private theorem scan (n : Nat) (L R : List Bool) :
    run0 table (2*n) (C (U n++L) R) = some (C L (V n++R)) := by
  simpa only [C,List.nil_append] using
    sweepL table 2 [] [] (w "11") (w "10") 2
      (by intro L R; rfl) n L R

private theorem load (n : Nat) (L R : List Bool) :
    run0 table (6*n) (C (false::L) (V n++R)) =
      some (C (false::(U n++L)) R) := by
  simpa only [C,List.nil_append,List.cons_append] using
    sweepR table 2 [false] [] (w "10") (w "11") 6
      (by intro L R; rfl) n L R

private theorem enter (n : Nat) (L R : List Bool) :
    run0 table (4+2*n) (D (w "00"++(U (n+1)++L)) R) =
      some (C L (V n++(w "1100"++R))) := by
  have h : run0 table 4 (D (w "00"++(U (n+1)++L)) R) =
      some (C (U n++L) (w "1100"++R)) := by rfl
  exact join0 h (scan n L (w "1100"++R))

private theorem oneRotate (n : Nat) : U n++[true] = true::U n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true::true::(U n++[true]) = true::true::true::U n
    rw [ih]

private theorem reload (n : Nat) (L R : List Bool) :
    run0 table (6*n+6+2*(n+1)+1) (C (false::L) (V n++(w "1100"++R))) =
      some (E L (false::(V (n+1)++(w "00"++R)))) := by
  have h := load n L (w "1100"++R)
  have h2 : run0 table 6 (C (false::(U n++L)) (w "1100"++R)) =
      some (C (U (n+1)++true::L) (w "00"++R)) := by
    have hrot := congrArg (fun x : List Bool => x++L) (oneRotate n)
    simp only [List.append_assoc,List.cons_append,List.nil_append] at hrot
    change some (C (true::true::true::(U n++L)) (w "00"++R)) = _
    rw [show U (n+1)++true::L = true::true::(U n++true::L) by rfl]
    rw [hrot]
  have h3 := scan (n+1) (true::L) (w "00"++R)
  have h4 : run0 table 1 (C (true::L) (V (n+1)++(w "00"++R))) =
      some (E L (false::(V (n+1)++(w "00"++R)))) := by rfl
  exact join0 (join0 (join0 h h2) h3) h4

def prepCost (n : Nat) := (4+2*n)+(6*n+6+2*(n+1)+1)

private theorem prep (n : Nat) (L R : List Bool) :
    run0 table (prepCost n) (D (w "00"++(U (n+1)++false::L)) R) =
      some (E L (false::(V (n+1)++(w "00"++R)))) :=
  join0 (enter n (false::L) R) (reload n L R)

private theorem prepNil (n : Nat) (R : List Bool) :
    run0 table (prepCost n) (D (w "00"++U (n+1)) R) =
      some (E [] (false::(V (n+1)++(w "00"++R)))) := by
  have h := enter n [] R
  rw [List.append_nil] at h
  have h2 := reload n [] R
  change run0 table (6*n+6+2*(n+1)+1) ⟨2,[false],V n++(w "1100"++R)⟩ = _ at h2
  rw [← leftPad 2 (6*n+6+2*(n+1)) (V n++(w "1100"++R))] at h2
  exact join0 h h2

/-- Consume one 010 packet, adding a pair of ones to the unary frame
    and one zero to the right stack. Both suffixes are arbitrary. -/
theorem transfer (n : Nat) (L R : List Bool) :
    run0 table (prepCost n+1+6*(n+2)+1)
      (D (w "00"++(U (n+1)++(w "010"++L))) R) =
      some (D (w "00"++(U (n+2)++L)) (false::R)) := by
  have h := prep n (true::false::L) R
  have h2 : run0 table 1 (E (true::false::L) (false::(V (n+1)++(w "00"++R)))) =
      some (C (false::L) (V (n+2)++(w "00"++R))) := by rfl
  have h3 := load (n+2) L (w "00"++R)
  have h4 : run0 table 1 (C (false::(U (n+2)++L)) (w "00"++R)) =
      some (D (w "00"++(U (n+2)++L)) (false::R)) := by rfl
  exact join0 (join0 (join0 h h2) h3) h4

private theorem fscan (n : Nat) (L R : List Bool) :
    run0 table (2*n) (F (false::L) (V n++R)) =
      some (F (false::(Z n++L)) R) := by
  simpa only [F,List.nil_append,List.cons_append] using
    sweepR table 5 [false] [] (w "10") (w "00") 2
      (by intro L R; rfl) n L R

private theorem zeroRotate (n : Nat) (L : List Bool) :
    false::(Z n++false::L) = Z (n+1)++L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false::false::false::(Z n++false::L) = false::false::(Z (n+1)++L)
    rw [ih]

def finishCost (n : Nat) := 3+2*n+3

private theorem finish (n : Nat) (L R : List Bool) (hz : R.headD false = false) :
    run0 table (finishCost n)
      (E (false::L) (false::(V (n+1)++(w "00"++R)))) =
      some (D (w "001"++(Z (n+1)++(w "10"++L))) R.tail) := by
  have h : run0 table 3 (E (false::L) (false::(V (n+1)++(w "00"++R)))) =
      some (F (w "0010"++L) (V n++(w "00"++R))) := by rfl
  have h2 := fscan n (w "010"++L) (w "00"++R)
  have h3 : run0 table 3 (F (false::(Z n++(w "010"++L))) (w "00"++R)) =
      some (D (w "001"++(Z (n+1)++(w "10"++L))) R.tail) := by
    change some (D (R.headD false::false::true::false::(Z n++(w "010"++L))) R.tail) = _
    rw [hz]
    change some (D (w "001"++(false::(Z n++false::(w "10"++L)))) R.tail) = _
    rw [zeroRotate]
  exact join0 (join0 h h2) h3

/-- Consume a pair of zeros after the unary frame. The right head is
    necessarily zero in the invariant; the remaining suffix is opaque. -/
theorem terminal (n : Nat) (L R : List Bool) (hz : R.headD false = false) :
    run0 table (prepCost n+finishCost n) (D (w "00"++(U (n+1)++(w "00"++L))) R) =
      some (D (w "001"++(Z (n+1)++(w "10"++L))) R.tail) :=
  join0 (prep n (false::L) R) (finish n L R hz)

theorem terminalNil (n : Nat) (R : List Bool) (hz : R.headD false = false) :
    run0 table (prepCost n+finishCost n) (D (w "00"++U (n+1)) R) =
      some (D (w "001"++(Z (n+1)++w "10")) R.tail) := by
  have h := prepNil n R
  have h2 := finish n [] R hz
  rw [List.append_nil] at h2
  change run0 table (3+2*n+2+1) ⟨4,[false],false::(V (n+1)++(w "00"++R))⟩ = _ at h2
  rw [← leftPad 4 (3+2*n+2) (false::(V (n+1)++(w "00"++R)))] at h2
  exact join0 h h2

/-- Each gap index k represents 2(k+1) zeros and a one. A single
    explicit zero terminates the finite left word. -/
def enc : List Nat → List Bool
  | [] => [false]
  | k::ks => Z (k+1)++true::enc ks

def root (gs : List Nat) (r : Nat) : Z0 :=
  D (w "001"++enc gs) (RZ r)

private theorem encHead (gs : List Nat) : enc gs = false::(enc gs).tail := by
  cases gs <;> rfl
private theorem rightHead (r : Nat) : (RZ r).headD false = false := by cases r <;> rfl
private theorem rightTail (r : Nat) : (RZ r).tail = RZ (r-1) := by cases r <;> rfl

/-- Consume all initial smallest gaps (index zero), then split the first
    larger gap or extend the finite word at its terminal zero. -/
theorem advance (gs : List Nat) (n r : Nat) :
    ∃ gs' r' t, 0<t ∧
      run0 table t (D (w "00"++(U (n+1)++(enc gs).tail)) (RZ r)) =
        some (root gs' r') := by
  induction gs generalizing n r with
  | nil =>
    refine ⟨[n],r-1,prepCost n+finishCost n,by unfold prepCost finishCost; omega,?_⟩
    have h := terminalNil n (RZ r) (rightHead r)
    rw [rightTail] at h
    simpa only [enc,List.tail_cons,List.append_nil,root,List.append_assoc,List.cons_append] using h
  | cons k ks ih =>
    cases k with
    | zero =>
      have h := transfer n (enc ks).tail (RZ r)
      have henc := encHead ks
      have hh : (enc (0::ks)).tail = w "010"++(enc ks).tail := by
        change false::true::enc ks = _
        rw [henc]
        rfl
      obtain ⟨gs',r',t,ht,hr⟩ := ih (n+1) (r+1)
      refine ⟨gs',r',prepCost n+1+6*(n+2)+1+t,by omega,?_⟩
      rw [hh]
      exact join0 h hr
    | succ k =>
      have h := terminal n (false::(Z k++true::enc ks)) (RZ r) (rightHead r)
      rw [rightTail] at h
      refine ⟨n::k::ks,r-1,prepCost n+finishCost n,by unfold prepCost finishCost; omega,?_⟩
      change run0 table _ (D (w "00"++(U (n+1)++(w "000"++(Z k++true::enc ks)))) (RZ r)) = _
      exact h

theorem progress (gs : List Nat) (r : Nat) :
    ∃ gs' r' t, 0<t ∧ run0 table t (root gs r) = some (root gs' r') := by
  have h : run0 table 8 (root gs r) =
      some (D (w "00"++(U 1++(enc gs).tail)) (RZ r)) := by
    unfold root
    rw [encHead gs]
    rfl
  obtain ⟨gs',r',t,ht,hr⟩ := advance gs 0 r
  exact ⟨gs',r',8+t,by omega,join0 h hr⟩

private theorem entry : run0 table 22 ⟨0,[],[]⟩ = some (root [0] 0) := by rfl

/-- The authentic blank run has arbitrarily long successful primitive
    prefixes. This statement does not depend on a particular completion. -/
theorem arbitrary (k : Nat) : ∃ t gs r, k≤t ∧
    run0 table t ⟨0,[],[]⟩ = some (root gs r) := by
  induction k with
  | zero => exact ⟨22,[0],0,by omega,entry⟩
  | succ k ih =>
    obtain ⟨t,gs,r,ht,hr⟩ := ih
    obtain ⟨gs',r',j,hj,hg⟩ := progress gs r
    exact ⟨t+j,gs',r',by omega,join0 hr hg⟩

open BB6Coverage.Agent50Zipper in
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,gs,r,ht,hr⟩ := arbitrary n
  have hz : (zrun table t start).map project = some (root gs r) :=
    (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms transfer
#print axioms terminal
#print axioms advance
#print axioms arbitrary
#print axioms never
end BB6.Agent7D116EvenGaps
