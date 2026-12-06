import BinaryGrowthCore
import F02CorrelatedProof

namespace BB6.Agent10F22P110Macro
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0
set_option maxRecDepth 10000

abbrev W := List Bool

def parent : PartialMachine := forgetHaltRows (literal [
    some ⟨true,true,1⟩, some ⟨false,false,5⟩,
    some ⟨true,true,2⟩, some ⟨false,true,1⟩,
    some ⟨false,true,3⟩, some ⟨false,true,5⟩,
    some ⟨true,false,4⟩, some ⟨false,true,3⟩,
    some ⟨false,false,0⟩, none,
    some ⟨true,false,0⟩, some ⟨true,true,4⟩])

def raw (q : Fin 6) (L R : W) : Z0 := ⟨q,R.headD false::L,R.tail⟩
def B (L R : W) : Z0 := raw 1 (true::L) R
def A (L R : W) : Z0 := ⟨0,true::L,R⟩

theorem scan (q : Fin 6) (hq : parent (q,true) = some (some ⟨false,true,q⟩))
    (k : Nat) (L R : W) :
    run0 parent k (raw q L (ones k++R)) = some (raw q (zeros k++L) R) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h1 : run0 parent 1 (raw q L (ones (k+1)++R)) =
        some (raw q (false::L) (ones k++R)) := by
      simp [raw,ones,rep,run0,step0,hq,move0]
    have h := join0 h1 (ih (false::L))
    rw [show 1+k=k+1 by omega,zeros_snoc] at h
    exact h

theorem scanB (k : Nat) (L R : W) :
    run0 parent k (B L (ones k++R)) =
      some (raw 1 (zeros k++true::L) R) :=
  scan 1 rfl k (true::L) R

theorem call00positive (k j : Nat) (L R : W) :
    run0 parent (k+j+6) (B L (ones k++false::false::(ones (j+1)++false::R))) =
      some (B (zeros j++true::(zeros k++true::L)) (false::true::R)) := by
  have h1 := scanB k L (false::false::(ones (j+1)++false::R))
  have h2 : run0 parent 2 (raw 1 (zeros k++true::L)
      (false::false::(ones (j+1)++false::R))) =
      some (raw 3 (false::true::(zeros k++true::L)) (ones (j+1)++false::R)) := by rfl
  have h3 := scan 3 rfl (j+1) (false::true::(zeros k++true::L)) (false::R)
  have h4 : run0 parent 3 (raw 3 (zeros (j+1)++false::true::(zeros k++true::L)) (false::R)) =
      some (B (zeros j++true::(zeros k++true::L)) (false::true::R)) := by
    rw [zeros_snoc]
    rfl
  have h := join0 (join0 (join0 h1 h2) h3) h4
  rw [show k+2+(j+1)+3=k+j+6 by omega] at h
  exact h

theorem call010 (k : Nat) (L R : W) :
    run0 parent (k+4) (B L (ones k++false::true::false::R)) =
      some (B (true::(zeros k++true::L)) (true::R)) := by
  have h1 := scanB k L (false::true::false::R)
  have h2 : run0 parent 4 (raw 1 (zeros k++true::L) (false::true::false::R)) =
      some (B (true::(zeros k++true::L)) (true::R)) := by rfl
  exact join0 h1 h2

theorem call000zero (L R : W) :
    run0 parent 7 (B L (false::false::false::R)) =
      some (A L (false::false::true::R)) := by rfl
theorem call000one (L R : W) :
    run0 parent 7 (B L (true::false::false::false::R)) =
      some (A L (true::false::false::true::R)) := by rfl
theorem call000many (k : Nat) (L R : W) :
    run0 parent (k+9) (B L (ones (k+2)++false::false::false::R)) =
      some (B (zeros k++true::L) (true::false::false::true::R)) := by
  have h1 := scanB (k+2) L (false::false::false::R)
  have h2 : run0 parent 7 (raw 1 (zeros (k+2)++true::L) (false::false::false::R)) =
      some (B (zeros k++true::L) (true::false::false::true::R)) := by rfl
  have h := join0 h1 h2
  rw [show k+2+7=k+9 by omega] at h
  exact h

theorem call0110zero (L R : W) :
    run0 parent 9 (B L (false::true::true::false::R)) =
      some (A L (false::true::false::false::R)) := by rfl
theorem call0110one (L R : W) :
    run0 parent 9 (B L (true::false::true::true::false::R)) =
      some (A L (true::false::true::false::false::R)) := by rfl
theorem call0110many (k : Nat) (L R : W) :
    run0 parent (k+11) (B L (ones (k+2)++false::true::true::false::R)) =
      some (B (zeros k++true::L) (true::false::true::false::false::R)) := by
  have h1 := scanB (k+2) L (false::true::true::false::R)
  have h2 : run0 parent 9 (raw 1 (zeros (k+2)++true::L) (false::true::true::false::R)) =
      some (B (zeros k++true::L) (true::false::true::false::false::R)) := by rfl
  have h := join0 h1 h2
  rw [show k+2+9=k+11 by omega] at h
  exact h

theorem ret1 (L R : W) :
    run0 parent 3 (A (true::L) R) = some (A L (false::R)) := by rfl
theorem ret01 (L R : W) :
    run0 parent 2 (A (false::true::L) R) = some (A L (true::false::R)) := by rfl
theorem ret00 (L R : W) :
    run0 parent 3 (A (false::false::L) R) = some (B L (true::false::R)) := by rfl
theorem retEnd (R : W) :
    run0 parent 3 (A [] R) = some (B [] (true::false::R)) := by rfl

theorem entry : run0 parent 11 ⟨0,[],[]⟩ =
    some (B [] [true,false,false,false,true]) := by rfl

def P : W := [true,false,true]
def Q : W := [true,false,false]

theorem pushBlock (L R : W) :
    run0 parent 5 (B L (true::false::true::false::R)) =
      some (B (P++L) (true::R)) := by rfl
theorem popBlock (L R : W) :
    run0 parent 5 (A (P++L) R) = some (A L (Q++R)) := by rfl

theorem pushN (n : Nat) (L R : W) :
    run0 parent (5*n) (B L (true::false::(rep Q n++R))) =
      some (B (rep P n++L) (true::false::R)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 := pushBlock L (false::(rep Q n++R))
    have h2 := ih (P++L)
    have h := join0 h1 h2
    rw [show 5+5*n=5*(n+1) by omega] at h
    change run0 parent (5*(n+1)) (B L (true::false::(rep Q (n+1)++R))) =
      some (B (rep P n++(P++L)) (true::false::R)) at h
    rw [← List.append_assoc,rep_snoc] at h
    exact h

theorem popN (n : Nat) (L R : W) :
    run0 parent (5*n) (A (rep P n++L) R) =
      some (A L (rep Q n++R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := popBlock (rep P n++L) R
    have h2 := ih (Q++R)
    have h := join0 h1 h2
    rw [show 5+5*n=5*(n+1) by omega] at h
    change run0 parent (5*(n+1)) (A (rep P (n+1)++L) R) =
      some (A L (rep Q n++(Q++R))) at h
    rw [← List.append_assoc,rep_snoc] at h
    exact h

theorem outerTransport (n : Nat) (R : W) :
    run0 parent (5*n+3+5*n) (A (rep P n) R) =
      some (B (rep P n) (true::false::R)) := by
  have h1 := popN n [] R
  have h2 := retEnd (rep Q n++R)
  have h3 := pushN n [] R
  simp only [List.append_nil] at h1 h3
  exact join0 (join0 h1 h2) h3

#print axioms call00positive
#print axioms call010
#print axioms call000many
#print axioms call0110many
#print axioms outerTransport

-- Exact bad branch: the only hole E1 is queried after the three fixed moves.
theorem badQuery (k : Nat) (L R : W) :
    run0 parent (k+3) (B L (ones k++false::true::true::true::R)) =
      some (raw 4 (true::false::true::(zeros k++true::L)) (true::R)) := by
  have h1 := scanB k L (false::true::true::true::R)
  have h2 : run0 parent 3 (raw 1 (zeros k++true::L) (false::true::true::true::R)) =
      some (raw 4 (true::false::true::(zeros k++true::L)) (true::R)) := by rfl
  exact join0 h1 h2

theorem badQueryHole (k : Nat) (L R : W) :
    step0 parent (raw 4 (true::false::true::(zeros k++true::L)) (true::R)) = none := by rfl

#print axioms badQuery
#print axioms badQueryHole

theorem splitOnesPad (w R : W) :
    ∃ k v, w ++ false::R = ones k ++ false::(v++R) := by
  induction w with
  | nil => exact ⟨0,[],rfl⟩
  | cons b w ih =>
    cases b
    · exact ⟨0,w++[false],by simp [ones,rep,List.append_assoc]⟩
    · obtain ⟨k,v,h⟩ := ih
      exact ⟨k+1,v,by simpa [ones,rep] using congrArg (List.cons true) h⟩

-- Every finite call word, with four implicit blank cells materialized,
-- admits one of the four live prefix classes or the unique bad class.
theorem classifyCall (w : W) :
    ∃ k,
      (∃ R, w++[false,false,false,false] = ones k++false::false::false::R) ∨
      (∃ j R, w++[false,false,false,false] = ones k++false::false::(ones (j+1)++false::R)) ∨
      (∃ R, w++[false,false,false,false] = ones k++false::true::false::R) ∨
      (∃ R, w++[false,false,false,false] = ones k++false::true::true::false::R) ∨
      (∃ R, w++[false,false,false,false] = ones k++false::true::true::true::R) := by
  obtain ⟨k,v,h⟩ := splitOnesPad w [false,false,false]
  refine ⟨k,?_⟩
  rw [h]
  cases v with
  | nil => exact Or.inl ⟨[false],rfl⟩
  | cons b v =>
    cases b
    · obtain ⟨j,u,hu⟩ := splitOnesPad v [false,false]
      cases j with
      | zero =>
        exact Or.inl ⟨u++[false,false],by
          change ones k++false::false::(v++[false,false,false]) = _
          rw [hu]
          rfl⟩
      | succ j =>
        exact Or.inr (Or.inl ⟨j,u++[false,false],by
          change ones k++false::false::(v++[false,false,false]) = _
          rw [hu]⟩)
    · cases v with
      | nil => exact Or.inr (Or.inr (Or.inl ⟨[false,false],rfl⟩))
      | cons c v =>
        cases c
        · exact Or.inr (Or.inr (Or.inl ⟨v++[false,false,false],rfl⟩))
        · cases v with
          | nil => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨[false,false],rfl⟩)))
          | cons d v =>
            cases d
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v++[false,false,false],rfl⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v++[false,false,false],rfl⟩)))
#print axioms classifyCall


-- Every A-return has an exact positive-time successor in A or B.
-- The singleton zero case uses the implicit left blank.
theorem returnProgress (L R : W) :
    ∃ t c, 0<t ∧ run0 parent t (A L R)=some c ∧
      ((∃ L' R', c=A L' R') ∨ (∃ L' R', c=B L' R')) := by
  cases L with
  | nil => exact ⟨3,_,by decide,retEnd R,Or.inr ⟨[],_,rfl⟩⟩
  | cons b L =>
    cases b
    · cases L with
      | nil =>
        exact ⟨3,B [] (true::false::R),by decide,by rfl,Or.inr ⟨[],_,rfl⟩⟩
      | cons c L =>
        cases c
        · exact ⟨3,_,by decide,ret00 L R,Or.inr ⟨L,_,rfl⟩⟩
        · exact ⟨2,_,by decide,ret01 L R,Or.inl ⟨L,_,rfl⟩⟩
    · exact ⟨3,_,by decide,ret1 L R,Or.inl ⟨L,_,rfl⟩⟩
#print axioms returnProgress

end BB6.Agent10F22P110Macro
