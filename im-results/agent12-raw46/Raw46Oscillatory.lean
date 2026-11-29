import SweepPumping
import WeightedTNF

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6Generated.Raw46Oscillatory
open BB6Coverage BB6.Agent13BlankDelay BB6Coverage.Agent31Pump

/-- Exact source of the A1-hole oscillatory leaf. -/
def sourceX : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,false,2⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none

/-- Exact source of the F1-hole oscillatory leaf. -/
def sourceY : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,false,2⟩)
  | 4,false => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨false,false,4⟩)
  | _,_ => none

def XI : List Bool := [true,false,true,false]
def XO : List Bool := [true,false,true,true]
def U : List Bool := [false,true]
def V : List Bool := [true,true]
def W : List Bool := [true,false]

/-- Left stack includes the scanned cell, and both stacks are nearest-first.
    Repeated cells are never trimmed by the exact zipper semantics. -/
def familyX (n : Nat) : Z0 := ⟨0,[],[false]++rep XI (n+1)⟩
def familyY (n : Nat) : Z0 := ⟨0,[false,false]++rep U (n+1),rep V (n+2)⟩

-- Local finite rewrites with arbitrary untouched tails. These are
-- definitional equalities, not bounded samples of the macro family.
theorem xFirst (R : List Bool) :
    run0 sourceX 6 ⟨0,[],[false]++XI++R⟩ =
      some ⟨0,[false]++XO,[false]++R⟩ := rfl

theorem xRight (L R : List Bool) :
    run0 sourceX 6 ⟨0,[false]++L,[false]++XI++R⟩ =
      some ⟨0,[false]++XO++L,[false]++R⟩ := rfl

theorem xCap (L : List Bool) :
    run0 sourceX 13 ⟨0,[false]++L,[false]⟩ =
      some ⟨4,L,XI⟩ := rfl

theorem xLeft (L R : List Bool) :
    run0 sourceX 4 ⟨4,XO++L,R⟩ =
      some ⟨4,L,XI++R⟩ := rfl

theorem xFinish (R : List Bool) :
    run0 sourceX 1 ⟨4,[],R⟩ =
      some ⟨0,[],[false]++R⟩ := rfl

theorem xGrowth (n : Nat) :
    run0 sourceX (10*n+24) (familyX n) = some (familyX (n+1)) := by
  have h1 : run0 sourceX 6 (familyX n) =
      some ⟨0,[false]++XO,[false]++rep XI n⟩ := by
    simpa only [familyX,rep,List.append_assoc] using xFirst (rep XI n)
  have h2 : run0 sourceX (6*n) ⟨0,[false]++XO,[false]++rep XI n⟩ =
      some ⟨0,[false]++rep XO (n+1),[false]⟩ := by
    have H := sweepR sourceX 0 [false] [false] XI XO 6 xRight n XO []
    simpa only [List.append_nil,List.append_assoc,rep_snoc XO n,rep] using H
  have h3 := xCap (rep XO (n+1))
  have h4 : run0 sourceX (4*(n+1)) ⟨4,rep XO (n+1),XI⟩ =
      some ⟨4,[],rep XI (n+2)⟩ := by
    have H := sweepL sourceX 4 [] [] XO XI 4 xLeft (n+1) [] XI
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append,rep_snoc XI n,rep] using H
  have h5 := xFinish (rep XI (n+2))
  rw [show 10*n+24 = 6+6*n+13+4*(n+1)+1 by omega]
  exact join0 (join0 (join0 (join0 h1 h2) h3) h4) h5

theorem xEntry : run0 sourceX 14 ⟨0,[],[]⟩ = some (familyX 0) := rfl

theorem neverX (m : Machine) (hm : compatible sourceX m) : NeverHalts m :=
  never_of_growth sourceX familyX 14 (fun n => 10*n+24) xEntry
    (by intro n; omega) xGrowth m hm

-- Y's two outward-moving phases and the backward fill.
theorem yBegin (L R : List Bool) :
    run0 sourceY 4 ⟨0,[false,false]++L,V++R⟩ =
      some ⟨4,L,[false,false]++V++R⟩ := rfl

theorem yLeft (L R : List Bool) :
    run0 sourceY 2 ⟨4,U++L,R⟩ =
      some ⟨4,L,V++R⟩ := rfl

theorem yLeftCap (R : List Bool) :
    run0 sourceY 3 ⟨4,[],[true]++R⟩ =
      some ⟨0,[true,false,true],R⟩ := rfl

theorem yRight (L R : List Bool) :
    run0 sourceY 2 ⟨0,[true]++L,V++R⟩ =
      some ⟨0,[true]++U++L,R⟩ := rfl

theorem yRightEnd (L R : List Bool) :
    run0 sourceY 2 ⟨0,[true]++L,[true,false]++R⟩ =
      some ⟨0,[false,false,true]++L,R⟩ := rfl

theorem yRightCap (L R : List Bool) :
    run0 sourceY 3 ⟨0,[false]++L,[false,true,true]++R⟩ =
      some ⟨0,[true,false,true,true]++L,R⟩ := rfl

theorem yBackStart (L : List Bool) :
    run0 sourceY 5 ⟨0,[true]++L,[]⟩ =
      some ⟨2,L,[false]++V⟩ := rfl

theorem yBack (L R : List Bool) :
    run0 sourceY 4 ⟨2,[false]++W++L,[false]++R⟩ =
      some ⟨2,[false]++L,[false]++V++R⟩ := rfl

theorem yBackEnd (L R : List Bool) :
    run0 sourceY 5 ⟨2,[false,true,true]++L,[false]++R⟩ =
      some ⟨0,[false,false]++L,V++R⟩ := rfl

theorem yRotateV (n : Nat) :
    [true]++rep V n = rep V n++[true] :=
  rotate true [true] n

theorem yRotateU (n : Nat) :
    rep U n++[false] = [false]++rep W n :=
  (rotate false [true] n).symm

theorem yGrowth (n : Nat) :
    run0 sourceY (10*n+30) (familyY n) = some (familyY (n+1)) := by
  have h1 : run0 sourceY 4 (familyY n) =
      some ⟨4,rep U (n+1),[false,false]++rep V (n+2)⟩ := by
    simpa only [familyY,rep,List.append_assoc] using
      yBegin (rep U (n+1)) (rep V (n+1))
  have h2 : run0 sourceY (2*(n+1))
      ⟨4,rep U (n+1),[false,false]++rep V (n+2)⟩ =
      some ⟨4,[],rep V (n+1)++[false,false]++rep V (n+2)⟩ := by
    have H := sweepL sourceY 4 [] [] U V 2 yLeft (n+1) []
      ([false,false]++rep V (n+2))
    simpa only [List.nil_append,List.append_nil,List.append_assoc] using H
  have h3 : run0 sourceY 3
      ⟨4,[],rep V (n+1)++[false,false]++rep V (n+2)⟩ =
      some ⟨0,[true,false,true],rep V n++[true,false,false]++rep V (n+2)⟩ := by
    have H := yLeftCap ([true] ++ rep V n ++ [false,false] ++ rep V (n+2))
    have hc :
        (⟨4,[],[true] ++ ([true] ++ rep V n ++ [false,false] ++ rep V (n+2))⟩ : Z0) =
        ⟨4,[],rep V (n+1) ++ [false,false] ++ rep V (n+2)⟩ := by
      simp [rep,V,List.append_assoc]
    have hd :
        (⟨0,[true,false,true],[true] ++ rep V n ++ [false,false] ++ rep V (n+2)⟩ : Z0) =
        ⟨0,[true,false,true],rep V n ++ [true,false,false] ++ rep V (n+2)⟩ := by
      apply congrArg (fun r => (⟨0,[true,false,true],r⟩ : Z0))
      simpa [List.append_assoc] using
        congrArg (fun r => r ++ [false,false] ++ rep V (n+2)) (yRotateV n)
    rw [← hc, ← hd]
    exact H
  have h4 : run0 sourceY (2*n)
      ⟨0,[true,false,true],rep V n++[true,false,false]++rep V (n+2)⟩ =
      some ⟨0,[true]++rep U (n+1),[true,false,false]++rep V (n+2)⟩ := by
    have H := sweepR sourceY 0 [true] [] V U 2 yRight n U
      ([true,false,false]++rep V (n+2))
    have hl : [true] ++ rep U n ++ U = [true] ++ rep U (n+1) := by
      calc
        [true] ++ rep U n ++ U = [true] ++ (rep U n ++ U) := by
          simp only [List.append_assoc]
        _ = [true] ++ (U ++ rep U n) := by rw [rep_snoc U n]
        _ = [true] ++ rep U (n+1) := by rfl
    rw [← hl]
    simpa only [List.nil_append,List.append_assoc,List.cons_append,U] using H
  have h5 : run0 sourceY 2
      ⟨0,[true]++rep U (n+1),[true,false,false]++rep V (n+2)⟩ =
      some ⟨0,[false]++rep U (n+2),[false]++rep V (n+2)⟩ := by
    have H := yRightEnd (rep U (n+1)) ([false] ++ rep V (n+2))
    have hl : [false,false,true] ++ rep U (n+1) = [false] ++ rep U (n+2) := by
      simp [rep,U]
    rw [← hl]
    exact H
  have h6 : run0 sourceY 3
      ⟨0,[false]++rep U (n+2),[false]++rep V (n+2)⟩ =
      some ⟨0,[true,false,true,true]++rep U (n+2),rep V (n+1)⟩ := by
    have hr : [false] ++ rep V (n+2) = [false,true,true] ++ rep V (n+1) := by
      rfl
    rw [hr]
    exact yRightCap (rep U (n+2)) (rep V (n+1))
  have h7 : run0 sourceY (2*(n+1))
      ⟨0,[true,false,true,true]++rep U (n+2),rep V (n+1)⟩ =
      some ⟨0,[true]++(rep U (n+1)++[false])++[true,true]++rep U (n+2),[]⟩ := by
    have H := sweepR sourceY 0 [true] [] V U 2 yRight (n+1)
      ([false,true,true]++rep U (n+2)) []
    simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using H
  have h8 : run0 sourceY 5
      ⟨0,[true]++(rep U (n+1)++[false])++[true,true]++rep U (n+2),[]⟩ =
      some ⟨2,[false]++rep W (n+1)++[true,true]++rep U (n+2),[false]++V⟩ := by
    rw [yRotateU (n+1)]
    simpa only [List.append_assoc] using
      yBackStart ([false]++rep W (n+1)++[true,true]++rep U (n+2))
  have h9 : run0 sourceY (4*(n+1))
      ⟨2,[false]++rep W (n+1)++[true,true]++rep U (n+2),[false]++V⟩ =
      some ⟨2,[false,true,true]++rep U (n+2),[false]++rep V (n+2)⟩ := by
    have H := sweepL sourceY 2 [false] [false] W V 4 yBack (n+1)
      ([true,true]++rep U (n+2)) V
    simpa only [List.nil_append,List.append_assoc,List.cons_append,rep_snoc V n,rep] using H
  have h10 : run0 sourceY 5
      ⟨2,[false,true,true]++rep U (n+2),[false]++rep V (n+2)⟩ =
      some (familyY (n+1)) := by
    simpa only [familyY,rep] using
      yBackEnd (rep U (n+2)) (rep V (n+2))
  rw [show 10*n+30 =
    4+2*(n+1)+3+2*n+2+3+2*(n+1)+5+4*(n+1)+5 by omega]
  exact join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6) h7) h8) h9) h10

theorem yEntry : run0 sourceY 27 ⟨0,[],[]⟩ = some (familyY 0) := rfl

theorem neverY (m : Machine) (hm : compatible sourceY m) : NeverHalts m :=
  never_of_growth sourceY familyY 27 (fun n => 10*n+30) yEntry
    (by intro n; omega) yGrowth m hm

theorem safeX (m : Machine) (hm : compatible sourceX m) : WeightedBound 7014 m :=
  weighted_never 7014 m (neverX m hm)

theorem safeY (m : Machine) (hm : compatible sourceY m) : WeightedBound 7014 m :=
  weighted_never 7014 m (neverY m hm)

theorem both_safe :
    (∀ m, compatible sourceX m → WeightedBound 7014 m) ∧
    (∀ m, compatible sourceY m → WeightedBound 7014 m) := ⟨safeX,safeY⟩

/-- Canonical E representative of the eight-slot growing-block cylinder.
    F relabeling is handled by the canonical TNF split, not a new assumption. -/
def sourceG : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,false,2⟩)
  | 4,true => some (some ⟨false,true,1⟩)
  | _,_ => none

def familyG (n : Nat) : Z0 :=
  ⟨0,[false,false]++rep [false] n,rep V (n+1)⟩

theorem gBegin (L R : List Bool) :
    run0 sourceG 1 ⟨0,[false]++L,[true]++R⟩ =
      some ⟨1,[true,true]++L,R⟩ := rfl

theorem gRight (L R : List Bool) :
    run0 sourceG 2 ⟨1,[true]++L,V++R⟩ =
      some ⟨1,[true]++U++L,R⟩ := rfl

theorem gRightCap (L : List Bool) :
    run0 sourceG 3 ⟨1,[true]++L,[true]⟩ =
      some ⟨2,[false,true,false,true]++L,[]⟩ := rfl

theorem gBackStart (L : List Bool) :
    run0 sourceG 4 ⟨2,[false]++W++L,[]⟩ =
      some ⟨2,[false]++L,[false]++V⟩ := rfl

theorem gBack (L R : List Bool) :
    run0 sourceG 4 ⟨2,[false]++W++L,[false]++R⟩ =
      some ⟨2,[false]++L,[false]++V++R⟩ := rfl

theorem gBackEnd (L R : List Bool) :
    run0 sourceG 5 ⟨2,[false,true,true]++L,[false]++R⟩ =
      some ⟨0,[false,false]++L,V++R⟩ := rfl

theorem gGrowth (n : Nat) :
    run0 sourceG (6*n+13) (familyG n) = some (familyG (n+1)) := by
  let L := [false]++rep [false] n
  have h1 : run0 sourceG 1 (familyG n) =
      some ⟨1,[true,true]++L,rep V n++[true]⟩ := by
    rw [← yRotateV n]
    simpa only [familyG,L,rep,V,List.nil_append,List.append_assoc,List.cons_append] using
      gBegin ([false]++rep [false] n) ([true]++rep V n)
  have h2 : run0 sourceG (2*n)
      ⟨1,[true,true]++L,rep V n++[true]⟩ =
      some ⟨1,[true]++rep U n++[true]++L,[true]⟩ := by
    have H := sweepR sourceG 1 [true] [] V U 2 gRight n ([true]++L) [true]
    simpa only [List.nil_append,List.append_assoc,List.cons_append] using H
  have h3 : run0 sourceG 3
      ⟨1,[true]++rep U n++[true]++L,[true]⟩ =
      some ⟨2,[false]++W++rep W n++[true,true]++L,[]⟩ := by
    have H := gRightCap (rep U n++[true]++L)
    -- [0,1,0,1] ++ (01)^n ++ [1] = [0] ++ 10 ++ (10)^n ++ 11.
    -- Rotate [1] across (01)^n, producing (10)^n ++ [1].
    have ht : [true]++rep U n = rep W n++[true] := rotate true [false] n
    have he : [false,true,false,true]++(rep U n++[true]++L) =
        [false]++W++rep W n++[true,true]++L := by
      calc
        _ = [false]++W++([true]++rep U n)++[true]++L := by
          simp only [W,List.nil_append,List.append_assoc,List.cons_append]
        _ = _ := by rw [ht]; simp only [List.nil_append,List.append_assoc,List.cons_append]
    rw [he] at H
    simpa only [List.nil_append,List.append_assoc,List.cons_append] using H
  have h4 := gBackStart (rep W n++[true,true]++L)
  have h5 : run0 sourceG (4*n)
      ⟨2,[false]++rep W n++[true,true]++L,[false]++V⟩ =
      some ⟨2,[false,true,true]++L,[false]++rep V (n+1)⟩ := by
    have H := sweepL sourceG 2 [false] [false] W V 4 gBack n ([true,true]++L) V
    simpa only [List.nil_append,List.append_assoc,List.cons_append,rep_snoc V n,rep] using H
  have h6 : run0 sourceG 5
      ⟨2,[false,true,true]++L,[false]++rep V (n+1)⟩ =
      some (familyG (n+1)) := by
    simpa only [familyG,L,rep,List.append_assoc] using
      gBackEnd L (rep V (n+1))
  have h4' : run0 sourceG 4
      ⟨2,[false]++W++rep W n++[true,true]++L,[]⟩ =
      some ⟨2,[false]++rep W n++[true,true]++L,[false]++V⟩ := by
    simpa only [List.append_assoc] using h4
  rw [show 6*n+13 = 1+2*n+3+4+4*n+5 by omega]
  exact join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4') h5) h6

theorem gEntry : run0 sourceG 7 ⟨0,[],[]⟩ = some (familyG 0) := rfl

theorem neverG (m : Machine) (hm : compatible sourceG m) : NeverHalts m :=
  never_of_growth sourceG familyG 7 (fun n => 6*n+13) gEntry
    (by intro n; omega) gGrowth m hm

theorem safeG (m : Machine) (hm : compatible sourceG m) : WeightedBound 7014 m :=
  weighted_never 7014 m (neverG m hm)

/-- Exact source tables; all three are original-machine compatible Covers. -/
theorem all_safe :
    (∀ m, compatible sourceX m → WeightedBound 7014 m) ∧
    (∀ m, compatible sourceY m → WeightedBound 7014 m) ∧
    (∀ m, compatible sourceG m → WeightedBound 7014 m) :=
  ⟨safeX,safeY,safeG⟩
#print axioms all_safe
#print axioms gGrowth
#print axioms safeG

#print axioms both_safe
#print axioms xGrowth
#print axioms yGrowth
#print axioms safeX
#print axioms safeY
end BB6Generated.Raw46Oscillatory
