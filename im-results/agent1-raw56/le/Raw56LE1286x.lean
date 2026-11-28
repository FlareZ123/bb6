import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent11Raw56.LE1286x
open BB6Coverage BB6Coverage.Agent31Pump

inductive Variant where
  | zeroLC | zeroRD | oneLD
  deriving DecidableEq, Repr

def p (v : Variant) : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true  => some (some ⟨true,true,0⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true  => some (some ⟨false,true,1⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 3, false => some (some ⟨true,false,3⟩)
  | 3, true  => some (some ⟨true,false,4⟩)
  | 4, false => some (some ⟨false,true,5⟩)
  | 4, true  => some (some ⟨false,false,4⟩)
  | 5, false => some (some ⟨true,true,0⟩)
  | 5, true => some (some (match v with
    | .zeroLC => ⟨false,false,2⟩
    | .zeroRD => ⟨false,true,3⟩
    | .oneLD => ⟨true,false,3⟩))
  | _, _ => none

abbrev T := rep [true]
abbrev Z := rep [false]
abbrev anchor : List Bool := [true,false]
def point (q : Fin 6) (L w : List Bool) : Z0 := ⟨q,w.headD false :: L,w.tail⟩
abbrev A (w : List Bool) := point 0 anchor w

theorem rep_add (P : List Bool) (a b : Nat) : rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [show a+1+b=a+b+1 by omega]; simp only [rep,ih,List.append_assoc]

theorem aOne (v : Variant) (L w : List Bool) :
    run0 (p v) 1 (point 0 L (true::w)) = some (point 0 (true::L) w) := by cases w <;> rfl

theorem bOne (v : Variant) (L w : List Bool) :
    run0 (p v) 1 (point 1 L (true::w)) = some (point 1 (false::L) w) := by cases w <;> rfl

theorem scanA (v : Variant) (n : Nat) (L w : List Bool) :
    run0 (p v) n (point 0 L (T n ++ w)) = some (point 0 (T n ++ L) w) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (aOne v L (T n ++ w)) (ih (true::L))
    rw [show 1+n=n+1 by omega] at h
    have he : T n ++ true :: L = T (n+1) ++ L := by
      change rep [true] n ++ ([true] ++ L) = rep [true] (n+1) ++ L
      rw [← List.append_assoc,rep_snoc [true] n]; rfl
    rw [he] at h
    exact h

theorem scanB (v : Variant) (n : Nat) (L w : List Bool) :
    run0 (p v) n (point 1 L (T n ++ w)) = some (point 1 (Z n ++ L) w) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (bOne v L (T n ++ w)) (ih (false::L))
    rw [show 1+n=n+1 by omega] at h
    have he : Z n ++ false :: L = Z (n+1) ++ L := by
      change rep [false] n ++ ([false] ++ L) = rep [false] (n+1) ++ L
      rw [← List.append_assoc,rep_snoc [false] n]; rfl
    rw [he] at h
    exact h

theorem eOne (v : Variant) (L R : List Bool) :
    run0 (p v) 1 ⟨4,true::L,R⟩ = some ⟨4,L,false::R⟩ := rfl

theorem dZero (v : Variant) (L R : List Bool) :
    run0 (p v) 1 ⟨3,false::L,R⟩ = some ⟨3,L,true::R⟩ := rfl

theorem eraseE (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (p v) n ⟨4,T n ++ L,R⟩ = some ⟨4,L,Z n ++ R⟩ := by
  simpa using sweepL (p v) 4 [] [] [true] [false] 1 (eOne v) n L R

theorem fillD (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (p v) n ⟨3,Z n ++ L,R⟩ = some ⟨3,L,T n ++ R⟩ := by
  simpa using sweepL (p v) 3 [] [] [false] [true] 1 (dZero v) n L R

theorem reset (v : Variant) (R : List Bool) :
    run0 (p v) 2 ⟨4,[false],false::R⟩ = some (A R) := by cases R <;> rfl

theorem normal6 (v : Variant) (L R : List Bool) :
    run0 (p v) 6 (point 0 L (Z 4 ++ R)) = some ⟨4,true::L,T 3 ++ R⟩ := rfl

theorem normalBlank6 (v : Variant) (L : List Bool) :
    run0 (p v) 6 (point 0 L []) = some ⟨4,true::L,T 3⟩ := rfl

theorem cleanup (v : Variant) (a : Nat) (R : List Bool) :
    run0 (p v) (a+4) ⟨4,true :: T a ++ anchor,R⟩ = some (A (Z (a+1) ++ R)) := by
  have e := eraseE v (a+2) [false] R
  simp only [T,Z] at e
  rw [show a+2=1+a+1 by omega,rep_add [true] (1+a) 1,rep_add [true] 1 a,
      rep_add [false] (1+a) 1,rep_add [false] 1 a] at e
  simp only [rep,List.nil_append,List.cons_append,List.append_assoc] at e
  have z := reset v (Z a ++ false::R)
  have h := join0 e z
  rw [show 1+a+1+2=a+4 by omega] at h
  simp only [Z]
  rw [rep_add [false] a 1]
  simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using h

theorem normal (v : Variant) (a : Nat) (R : List Bool) :
    run0 (p v) (2*a+10) (A (T a ++ Z 4 ++ R)) = some (A (Z (a+1) ++ T 3 ++ R)) := by
  have h := join0 (scanA v a anchor (Z 4 ++ R)) (join0 (normal6 v (T a ++ anchor) R) (cleanup v a (T 3 ++ R)))
  rw [show a+(6+(a+4))=2*a+10 by omega] at h
  simpa only [List.append_assoc] using h

theorem normalBlank (v : Variant) (a : Nat) :
    run0 (p v) (2*a+10) (A (T a)) = some (A (Z (a+1) ++ T 3)) := by
  have h := join0 (scanA v a anchor []) (join0 (normalBlank6 v (T a ++ anchor)) (cleanup v a (T 3)))
  rw [show a+(6+(a+4))=2*a+10 by omega] at h
  simpa only [List.append_nil] using h


def gap (v : Variant) : Nat := match v with | .zeroRD => 4 | _ => 3
def extra (v : Variant) : Nat := gap v + 1
def stemCost (v : Variant) : Nat := match v with | .zeroLC => 8 | .zeroRD => 13 | .oneLD => 7
def fillCount (v : Variant) (b : Nat) : Nat := match v with | .zeroLC => b+1 | .zeroRD => b+4 | .oneLD => b
def kept (v : Variant) : Nat := match v with | .zeroRD => 0 | .zeroLC => 2 | .oneLD => 3
def turnCost (v : Variant) : Nat := match v with | .zeroLC => 10 | .zeroRD => 18 | .oneLD => 8

theorem turnStem (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (p v) (stemCost v) (point 1 (Z (n+1) ++ true::L) (Z (gap v) ++ R)) =
    some ⟨3,Z (fillCount v (n+1)) ++ true::L,T (kept v) ++ R⟩ := by cases v <;> cases n <;> rfl

theorem turnStemBlank (v : Variant) (n : Nat) (L : List Bool) :
    run0 (p v) (stemCost v) (point 1 (Z (n+1) ++ true::L) []) =
    some ⟨3,Z (fillCount v (n+1)) ++ true::L,T (kept v)⟩ := by cases v <;> cases n <;> rfl

theorem dOne (v : Variant) (L R : List Bool) :
    run0 (p v) 1 ⟨3,true::L,R⟩ = some ⟨4,L,true::R⟩ := rfl

theorem turnEnd (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (p v) (fillCount v (n+1)+1)
      ⟨3,Z (fillCount v (n+1)) ++ true::L,T (kept v) ++ R⟩ =
    some ⟨4,L,T (n+1+extra v) ++ R⟩ := by
  have h := join0 (fillD v (fillCount v (n+1)) (true::L) (T (kept v) ++ R))
    (dOne v L (T (fillCount v (n+1)) ++ (T (kept v) ++ R)))
  have e : true :: (T (fillCount v (n+1)) ++ (T (kept v) ++ R)) = T (n+1+extra v) ++ R := by
    have hn : 1+fillCount v (n+1)+kept v=n+1+extra v := by cases v <;> simp [fillCount,kept,extra,gap] <;> try omega
    simp only [T]
    rw [← hn,rep_add [true] (1+fillCount v (n+1)),rep_add [true] 1]
    simp only [List.append_assoc,rep,List.nil_append,List.cons_append]
  rw [e] at h
  exact h

theorem turn (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (p v) (n+1+turnCost v) (point 1 (Z (n+1) ++ true::L) (Z (gap v) ++ R)) =
    some ⟨4,L,T (n+1+extra v) ++ R⟩ := by
  have h := join0 (turnStem v n L R) (turnEnd v n L R)
  have e : stemCost v + (fillCount v (n+1)+1) = n+1+turnCost v := by cases v <;> simp [stemCost,fillCount,turnCost] <;> omega
  rw [e] at h
  exact h

theorem turnBlank (v : Variant) (n : Nat) (L : List Bool) :
    run0 (p v) (n+1+turnCost v) (point 1 (Z (n+1) ++ true::L) []) =
    some ⟨4,L,T (n+1+extra v)⟩ := by
  have e : stemCost v + (fillCount v (n+1)+1) = n+1+turnCost v := by cases v <;> simp [stemCost,fillCount,turnCost] <;> omega
  have h := join0 (turnStemBlank v n L) (by simpa only [List.append_nil] using turnEnd v n L [])
  rw [e] at h
  exact h

theorem aZero (v : Variant) (L w : List Bool) :
    run0 (p v) 1 (point 0 L (false::w)) = some (point 1 (true::L) w) := by cases w <;> rfl

theorem cleanupShort (v : Variant) (a : Nat) (R : List Bool) :
    run0 (p v) (a+3) ⟨4,T a ++ anchor,R⟩ = some (A (Z a ++ R)) := by
  have e := eraseE v (a+1) [false] R
  simp only [T,Z] at e
  rw [rep_add [true] a 1]
    at e
  rw [show a+1=1+a by omega,rep_add [false] 1 a] at e
  simp only [rep,List.nil_append,List.cons_append,List.append_assoc] at e
  have h := join0 e (reset v (Z a ++ R))
  rw [show 1+a+2=a+3 by omega] at h
  exact h

theorem positive (v : Variant) (a n : Nat) (R : List Bool) :
    run0 (p v) (2*a+2*(n+1)+turnCost v+4)
      (A (T a ++ false :: (T (n+1) ++ Z (gap v) ++ R))) =
    some (A (Z a ++ T (n+1+extra v) ++ R)) := by
  let L := T a ++ anchor
  let w := Z (gap v) ++ R
  have h := join0 (scanA v a anchor (false::(T (n+1) ++ w)))
    (join0 (aZero v L (T (n+1) ++ w))
      (join0 (scanB v (n+1) (true::L) w)
        (join0 (turn v n L R) (cleanupShort v a (T (n+1+extra v) ++ R)))))
  rw [show a+(1+(n+1+(n+1+turnCost v+(a+3))))=2*a+2*(n+1)+turnCost v+4 by omega] at h
  simpa only [L,w,List.append_assoc] using h

theorem positiveBlank (v : Variant) (a n : Nat) :
    run0 (p v) (2*a+2*(n+1)+turnCost v+4)
      (A (T a ++ false :: T (n+1))) = some (A (Z a ++ T (n+1+extra v))) := by
  let L := T a ++ anchor
  have h := join0 (scanA v a anchor (false::T (n+1)))
    (join0 (aZero v L (T (n+1)))
      (join0 (by simpa only [List.append_nil] using scanB v (n+1) (true::L) [])
        (join0 (turnBlank v n L) (cleanupShort v a (T (n+1+extra v))))))
  rw [show a+(1+(n+1+(n+1+turnCost v+(a+3))))=2*a+2*(n+1)+turnCost v+4 by omega] at h
  simpa only [L,List.append_assoc] using h


/-- One recursive conversion quantum: seven cells for LC/LD, eight for RD. -/
def block (v : Variant) : Nat := 4+gap v

def convCost (v : Variant) : Nat → Nat
  | 0 => 0
  | k+1 => 3*convCost v k + 4*(block v*k)+20+turnCost v

theorem convert (v : Variant) (k : Nat) (R : List Bool) :
    run0 (p v) (convCost v k) (A (Z (block v*k) ++ R)) =
    some (A (T (block v*k) ++ R)) := by
  induction k generalizing R with
  | zero => simp [convCost,rep,run0]
  | succ k ih =>
    let a := block v*k
    let g := gap v
    let d := block v
    let c := convCost v k
    have h1 := ih (Z d ++ R)
    have h2 : run0 (p v) (2*a+10) (A (T a ++ (Z d ++ R))) =
        some (A (Z a ++ false :: (T 3 ++ (Z g ++ R)))) := by
      have h := normal v a (Z g ++ R)
      simp only [Z] at h
      rw [rep_add [false] a 1] at h
      simpa only [d,block,g,T,Z,rep_add,List.append_assoc,rep,List.nil_append,List.cons_append] using h
    have h3 := ih (false :: (T 3 ++ (Z g ++ R)))
    have h4 : run0 (p v) (2*a+10+turnCost v)
        (A (T a ++ false :: (T 3 ++ (Z g ++ R)))) = some (A (Z a ++ (T d ++ R))) := by
      have h := positive v a 2 R
      have he : 2+1+extra v = d := by simp [d,block,extra]; omega
      rw [he] at h
      simpa only [g,List.append_assoc,show 2*a+2*(2+1)+turnCost v+4=2*a+10+turnCost v by omega] using h
    have h5 := ih (T d ++ R)
    have H := join0 h1 (join0 h2 (join0 h3 (join0 h4 h5)))
    rw [show convCost v k+(2*a+10+(convCost v k+(2*a+10+turnCost v+convCost v k))) = convCost v (k+1) by
      simp only [convCost,a]; omega] at H
    simpa only [Nat.mul_succ,d,T,Z,rep_add,List.append_assoc] using H

def family (v : Variant) (k : Nat) : Z0 := A (T (block v*k+3))

def epochCost (v : Variant) (k : Nat) : Nat :=
  3*convCost v k + 6*(block v*k)+42+turnCost v

theorem entry (v : Variant) : run0 (p v) 9 ⟨0,[],[]⟩ = some (family v 0) := by cases v <;> rfl

theorem growth (v : Variant) (k : Nat) :
    run0 (p v) (epochCost v k) (family v k) = some (family v (k+1)) := by
  let a := block v*k
  let c := convCost v k
  have h1 : run0 (p v) (2*(a+3)+10) (family v k) = some (A (Z a ++ (Z 4 ++ T 3))) := by
    simpa only [family,a,T,Z,show a+3+1=a+4 by omega,rep_add,List.append_assoc] using normalBlank v (a+3)
  have h2 := convert v k (Z 4 ++ T 3)
  have h3 : run0 (p v) (2*a+10) (A (T a ++ (Z 4 ++ T 3))) =
      some (A (Z a ++ false :: T 6)) := by
    have h := normal v a (T 3)
    simp only [Z] at h
    rw [rep_add [false] a 1] at h
    simpa only [T,Z,rep_add,List.append_assoc,rep,List.cons_append,List.nil_append] using h
  have h4 := convert v k (false::T 6)
  have h5 : run0 (p v) (2*a+12+turnCost v+4) (A (T a ++ false::T 6)) =
      some (A (Z a ++ T (block v+3))) := by
    have h := positiveBlank v a 5
    have he : 5+1+extra v=block v+3 := by simp [extra,block]; omega
    rw [he] at h
    exact h
  have h6 := convert v k (T (block v+3))
  have H := join0 h1 (join0 h2 (join0 h3 (join0 h4 (join0 h5 h6))))
  rw [show 2*(a+3)+10+(convCost v k+(2*a+10+(convCost v k+(2*a+12+turnCost v+4+convCost v k)))) = epochCost v k by
    unfold epochCost; dsimp only [a]; omega] at H
  simpa only [family,Nat.mul_succ,Nat.add_assoc,T,rep_add,List.append_assoc] using H

theorem never (v : Variant) (m : Machine) (hm : compatible (p v) m) : NeverHalts m :=
  never_of_growth (p v) (family v) 9 (epochCost v) (entry v)
    (by intro k; unfold epochCost; omega) (growth v) m hm

namespace M12861
abbrev table := p Variant.zeroLC
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := LE1286x.never .zeroLC m hm
end M12861
namespace M12862
abbrev table := p Variant.zeroRD
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := LE1286x.never .zeroRD m hm
end M12862
namespace M12863
abbrev table := p Variant.oneLD
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := LE1286x.never .oneLD m hm
end M12863

#print axioms convert
#print axioms growth
#print axioms never
#print axioms M12861.never
#print axioms M12862.never
#print axioms M12863.never
end BB6.Agent11Raw56.LE1286x
