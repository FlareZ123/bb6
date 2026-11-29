import F126Section
import F126EvenBatch
import F126OddReset

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace BB6.Agent26F126OddWide
open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent26F126GapDrain BB6.Agent26F126SweepTransducer
open BB6.Agent26F126RightPass BB6.Agent26F126LeftPass
open BB6.Agent26F126Section

private theorem ones_add (a b : Nat) : ones (a+b) = ones a++ones b := by
  induction a with
  | zero => simp [ones,rep]
  | succ a ih => rw [Nat.succ_add]; simp only [ones,rep,List.append_assoc] at ih ⊢; rw [ih]

private theorem pair_ones (k : Nat) : rep pair k = ones (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep,ih,show 2*(k+1)=2*k+2 by omega]; rfl

private theorem ones_comm (k : Nat) (L : List Bool) :
    true::(ones k++L) = ones k++true::L := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [ones,rep,List.cons_append,List.nil_append] at ih ⊢; rw [ih]

private theorem buffer_shift (g : Gap) (k n : Nat) (ns : List Nat) :
    buffer ((2*k+g.base)::(g.extra++n::ns)) =
      ones (2*k+g.base)++g.suffix (buffer (n::ns)) := by
  cases g <;> rfl

private theorem bump_buffer (n : Nat) (ns : List Nat) :
    buffer ((n+1)::ns) = true::buffer (n::ns) := by
  cases ns <;> rfl

private theorem atom (g : Gap) (L R : List Bool) :
    run0 p g.cost (frame g.mode (g.prefix++L) R) =
      some (frameF L (ones g.base++g.suffix R)) := by
  cases g with
  | a1 => exact A1 L R
  | a2 => exact A2 L R
  | a3 => exact A3 L R
  | f2 => exact F2 L R
  | f3 => exact F3 L R

/-- The clocked version of the existing arbitrary-tail short-gap crossing. -/
theorem cross_exact (g : Gap) (k : Nat) (odd : Bool) (L : List Bool)
    (n : Nat) (ns : List Nat) :
    run0 p (g.cost+8*k+(if odd then 1 else 0))
      (leftConf g.mode (g.prefix++rep pair k++(if odd then [true] else [])++L) (n::ns)) =
      some (leftConf (!odd) L ((2*k+g.base)::(g.extra++n::ns))) := by
  have hb := buffer_shift g k n ns
  cases odd with
  | false =>
    have h0 := atom g (rep pair k++L) (buffer (n::ns))
    have h1 := sweepF k L (ones g.base++g.suffix (buffer (n::ns)))
    rw [pair_ones,← List.append_assoc,← ones_add,← hb] at h1
    rw [pair_ones] at h0
    simpa [leftConf,frame,List.append_assoc,pair_ones] using join0 h0 h1
  | true =>
    have h0 := atom g (rep pair k++true::L) (buffer (n::ns))
    have h1 := sweepF k (true::L) (ones g.base++g.suffix (buffer (n::ns)))
    rw [pair_ones,← List.append_assoc,← ones_add,← hb] at h1
    rw [pair_ones] at h0
    have h2 := singleF L (buffer ((2*k+g.base)::(g.extra++n::ns)))
    simpa [leftConf,frame,List.append_assoc,pair_ones] using join0 (join0 h0 h1) h2

def rightClock : Bool → List Nat → Nat
  | false, [] => 1
  | true, [] => 0
  | false, n::ns => n+1+rightClock true ns
  | true, n::ns => n+5+rightClock false ns

/-- Exact primitive clock for the source-accepted arbitrary-length right pass. -/
theorem right_exact {phase : Bool} {ns : List Nat} {L out : List Bool}
    (h : BB6.Agent26F126RightPass.Pass phase ns L out) :
    run0 p (rightClock phase ns) (conf phase ns L) = some (rightBlank out) := by
  induction h with
  | aNil L => exact A_end L
  | bNil L => rfl
  | aCons n ns L out h ih =>
    have H : run0 p (n+1) (conf false (n::ns) (true::L)) =
        some (conf true ns (ones n++true::L)) := by
      cases ns with
      | nil =>
        have h0 := A_right n L []
        rw [List.append_nil] at h0
        rw [← ones_comm n L]
        exact join0 h0 (A_end (ones n++L))
      | cons m ms =>
        have h0 := A_right n L (false::buffer (m::ms))
        rw [← ones_comm n L]
        exact join0 h0 (A_separator (ones n++L) (buffer (m::ms)))
    exact join0 H ih
  | bCons k ns L out h ih =>
    have he : ones (k+2) = true::true::ones k := by rfl
    have H : run0 p (k+6+1) (conf true ((k+2)::ns) L) =
        some (conf false ns (one3++zeros k++true::L)) := by
      cases ns with
      | nil =>
        have h0 := B_end k L
        have h1 := A_right 1 (true::(zeros k++true::L)) []
        simpa [conf,buffer,he,ones,zeros,one3,rep] using join0 h0 h1
      | cons n ns =>
        have h0 := B_convert k L (buffer (n::ns))
        have h1 := A_right 1 (true::(zeros k++true::L)) (buffer (n::ns))
        simpa [conf,buffer,he,ones,zeros,one3,rep,List.append_assoc] using join0 h0 h1
    exact join0 H ih

private theorem one_shift (m : Nat) :
    [true]++rep pair m = rep pair m++[true] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change [true]++(pair++rep pair m) = (pair++rep pair m)++[true]
    calc
      _ = pair++([true]++rep pair m) := by rfl
      _ = _ := by simp only [ih,List.append_assoc]

private theorem a1_prefix (m : Nat) (L : List Bool) :
    Gap.a1.prefix++rep pair m++[true]++L =
      [false]++one4++rep pair m++L := by
  calc
    _ = Gap.a1.prefix++(rep pair m++[true])++L := by simp only [List.append_assoc]
    _ = _ := by
      rw [← one_shift m]
      simp only [List.append_assoc]
      rfl

private theorem a3_prefix (m : Nat) (L : List Bool) :
    Gap.a3.prefix++rep pair (m+1)++[]++L =
      [false,false,false]++one4++rep pair m++L := by
  simp only [List.append_nil,rep,List.append_assoc]
  rfl

/-- The eight-zero reset followed by all q even drains, with arbitrary tail. -/
theorem normalize (q : Nat) (L : List Bool) :
    run0 p (151+BB6.Agent26F126EvenBatch.clock 8 q)
      (rightBlank (one3++zero4++zero4++rep zero4 q++L)) =
      some (rightBlank (one4++rep pair (8+3*q)++L)) := by
  have h0 := BB6.Agent26F126OddReset.odd_reset (rep zero4 q++L)
  have h1 := BB6.Agent26F126EvenBatch.batch 8 q L
  have he : BB6.Agent26F126OddReset.one20 = one4++rep pair 8 := by rfl
  rw [he] at h0
  simp only [List.append_assoc] at h0 h1 ⊢
  exact join0 h0 h1

/-- Endpoint of one-gap short crossing after an even tip, then a four-zero turn. -/
def out1 (k m : Nat) (L : List Bool) : List Bool :=
  one3++zeros (2*k+1)++true::(ones (2*m+5)++(one6++L))

/-- Endpoint of three-gap short crossing after an even tip, then a four-zero turn. -/
def out3 (k m : Nat) (L : List Bool) : List Bool :=
  one3++zeros (2*k+1)++true::(ones 2++(one3++zeros (2*m+2)++true::(one5++L)))

theorem section_one (k m : Nat) (L : List Bool) :
    run0 p (5*(4+2*k)+5*(4+2*m)+7)
      (rightBlank (one4++rep pair k++[false]++one4++rep pair m++zero4++L)) =
      some (rightBlank (out1 k m L)) := by
  have h0 := start_even k ([false]++one4++rep pair m++zero4++L)
  rw [show one3++rep pair k = ones (2*k+3) by rw [pair_ones]; rfl] at h0
  have h1 := cross_exact .a1 m true (zero4++L) (2*k+3) []
  change run0 p (8+8*m+1)
    (leftConf false (Gap.a1.prefix++rep pair m++[true]++(zero4++L)) [2*k+3]) =
      some (leftConf false (zero4++L) [2*m+4,2*k+3]) at h1
  rw [a1_prefix] at h1
  have h2 : run0 p 14 (leftConf false (zero4++L) [2*m+4,2*k+3]) =
      some (conf false [2*m+5,2*k+3] (one6++L)) := by
    simpa [leftConf,frame,conf,bump_buffer] using A4_turn L (buffer [2*m+4,2*k+3])
  have hp : BB6.Agent26F126RightPass.Pass false [2*m+5,2*k+3] (one6++L) (out1 k m L) := by
    unfold out1
    apply BB6.Agent26F126RightPass.Pass.aCons
    apply BB6.Agent26F126RightPass.Pass.bCons (2*k+1)
    exact BB6.Agent26F126RightPass.Pass.aNil _
  have h3 := right_exact hp
  change run0 p ((2*m+5)+1+((2*k+3)+5+1))
      (conf false [2*m+5,2*k+3] (one6++L)) = some (rightBlank (out1 k m L)) at h3
  have h0' : run0 p (9+8*k)
      (rightBlank (one4++rep pair k++[false]++one4++rep pair m++zero4++L)) =
      some (leftConf false ([false]++one4++rep pair m++(zero4++L)) [2*k+3]) := by
    simpa [leftConf,frame,buffer,List.append_assoc] using h0
  have h := join0 (join0 (join0 h0' h1) h2) h3
  simpa only [show 9+8*k+(8+8*m+1)+14+((2*m+5)+1+((2*k+3)+5+1)) =
      5*(4+2*k)+5*(4+2*m)+7 by omega] using h

theorem section_three (k m : Nat) (L : List Bool) :
    run0 p (5*(4+2*k)+5*(4+2*m)+13)
      (rightBlank (one4++rep pair k++[false,false,false]++one4++rep pair m++zero4++L)) =
      some (rightBlank (out3 k m L)) := by
  have h0 := start_even k ([false,false,false]++one4++rep pair m++zero4++L)
  rw [show one3++rep pair k = ones (2*k+3) by rw [pair_ones]; rfl] at h0
  have h1 := cross_exact .a3 (m+1) false (zero4++L) (2*k+3) []
  change run0 p (7+8*(m+1)+0)
    (leftConf false (Gap.a3.prefix++rep pair (m+1)++[]++(zero4++L)) [2*k+3]) =
      some (leftConf true (zero4++L) [2*(m+1)+2,2,2*k+3]) at h1
  rw [a3_prefix,show 2*(m+1)+2=2*m+4 by omega] at h1
  have h2 : run0 p 8 (leftConf true (zero4++L) [2*m+4,2,2*k+3]) =
      some (conf true [2*m+4,2,2*k+3] (one5++L)) := by
    exact F4_turn L (buffer [2*m+4,2,2*k+3])
  have hp : BB6.Agent26F126RightPass.Pass true [2*m+4,2,2*k+3] (one5++L) (out3 k m L) := by
    unfold out3
    apply BB6.Agent26F126RightPass.Pass.bCons (2*m+2)
    apply BB6.Agent26F126RightPass.Pass.aCons
    apply BB6.Agent26F126RightPass.Pass.bCons (2*k+1)
    exact BB6.Agent26F126RightPass.Pass.aNil _
  have h3 := right_exact hp
  change run0 p ((2*m+4)+5+(2+1+((2*k+3)+5+1)))
      (conf true [2*m+4,2,2*k+3] (one5++L)) = some (rightBlank (out3 k m L)) at h3
  have h0' : run0 p (9+8*k)
      (rightBlank (one4++rep pair k++[false,false,false]++one4++rep pair m++zero4++L)) =
      some (leftConf false ([false,false,false]++one4++rep pair m++(zero4++L)) [2*k+3]) := by
    simpa [leftConf,frame,buffer,List.append_assoc] using h0
  have h := join0 (join0 (join0 h0' h1) h2) h3
  simpa only [show 9+8*k+(7+8*(m+1)+0)+8+((2*m+4)+5+(2+1+((2*k+3)+5+1))) =
      5*(4+2*k)+5*(4+2*m)+13 by omega] using h

/-- Wide-gap branch with initial gap 9+4q. -/
theorem wide_one (q m : Nat) (L : List Bool) :
    run0 p (151+BB6.Agent26F126EvenBatch.clock 8 q+5*(4+2*(8+3*q))+5*(4+2*m)+7)
      (rightBlank (one3++zero4++zero4++rep zero4 q++[false]++one4++rep pair m++zero4++L)) =
      some (rightBlank (out1 (8+3*q) m L)) := by
  have h0 := normalize q ([false]++one4++rep pair m++zero4++L)
  have h1 := section_one (8+3*q) m L
  simp only [List.append_assoc] at h0 h1 ⊢
  have h := join0 h0 h1
  simpa only [Nat.add_assoc] using h

/-- Wide-gap branch with initial gap 11+4q. -/
theorem wide_three (q m : Nat) (L : List Bool) :
    run0 p (151+BB6.Agent26F126EvenBatch.clock 8 q+5*(4+2*(8+3*q))+5*(4+2*m)+13)
      (rightBlank (one3++zero4++zero4++rep zero4 q++[false,false,false]++one4++rep pair m++zero4++L)) =
      some (rightBlank (out3 (8+3*q) m L)) := by
  have h0 := normalize q ([false,false,false]++one4++rep pair m++zero4++L)
  have h1 := section_three (8+3*q) m L
  simp only [List.append_assoc] at h0 h1 ⊢
  have h := join0 h0 h1
  simpa only [Nat.add_assoc] using h

#print axioms cross_exact
#print axioms right_exact
#print axioms normalize
#print axioms section_one
#print axioms section_three
#print axioms wide_one
#print axioms wide_three
end BB6.Agent26F126OddWide
