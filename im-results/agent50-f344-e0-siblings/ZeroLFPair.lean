import SweepPumping
set_option maxHeartbeats 0
namespace BB6.Agent50ZeroLFPair
open BB6Coverage BB6Coverage.Agent31Pump
def table (variant : Bool) : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,false,5⟩)
  | 4,true => some (some ⟨true,true,if variant then 2 else 0⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,false,2⟩)
  | _,_ => none
def Good (z : Z0) : Prop := z.q = 4 → z.r.headD false = true
def Related (u v : Z0) : Prop :=
  u.l = v.l ∧ u.r = v.r ∧
  (u.q = v.q ∨ (u.q = 0 ∧ v.q = 2 ∧ u.l.headD false = true)) ∧ Good u
theorem stepRelated (u v : Z0) (h : Related u v) :
    (step0 (table false) u = none ∧ step0 (table true) v = none) ∨
    ∃ a b, step0 (table false) u = some a ∧ step0 (table true) v = some b ∧ Related a b := by
  rcases u with ⟨qu,l,r⟩
  rcases v with ⟨qv,lv,rv⟩
  rcases h with ⟨hl,hr,hq,hg⟩
  dsimp at hl hr hq
  subst lv
  subst rv
  rcases hq with hq | ⟨hq,hq',hbit⟩
  · subst qv
    have qcases : qu = 0 ∨ qu = 1 ∨ qu = 2 ∨ qu = 3 ∨ qu = 4 ∨ qu = 5 := by
      omega
    rcases qcases with rfl|rfl|rfl|rfl|rfl|rfl <;>
      cases l with
      | nil =>
        first
        | exact Or.inl ⟨rfl,rfl⟩
        | refine Or.inr ⟨_,_,rfl,rfl,?_⟩
          simp [Related,Good,move0] at hg ⊢
      | cons x l =>
        cases x <;>
          first
          | exact Or.inl ⟨rfl,rfl⟩
          | refine Or.inr ⟨_,_,rfl,rfl,?_⟩
            simp [Related,Good,move0] at hg ⊢
            try exact hg
  · subst qu
    subst qv
    cases l with
    | nil => contradiction
    | cons x l =>
      cases x
      · contradiction
      · refine Or.inr ⟨_,_,rfl,rfl,?_⟩
        simp [Related,Good,move0]
theorem relatedRun (n : Nat) (u v : Z0) (h : Related u v) :
    (run0 (table false) n u = none ∧ run0 (table true) n v = none) ∨
    ∃ a b, run0 (table false) n u = some a ∧ run0 (table true) n v = some b ∧ Related a b := by
  induction n generalizing u v with
  | zero => exact Or.inr ⟨u,v,rfl,rfl,h⟩
  | succ n ih =>
    rcases stepRelated u v h with ⟨h0,h1⟩ | ⟨a,b,h0,h1,hab⟩
    · exact Or.inl ⟨by simp [run0,h0],by simp [run0,h1]⟩
    · simpa only [run0,h0,h1,Option.bind_some] using ih a b hab
theorem blankAgreement (n : Nat) :
    (run0 (table false) n ⟨0,[],[]⟩).isSome =
    (run0 (table true) n ⟨0,[],[]⟩).isSome := by
  have h : Related ⟨0,[],[]⟩ ⟨0,[],[]⟩ := by simp [Related,Good]
  rcases relatedRun n _ _ h with ⟨a,b⟩ | ⟨u,v,a,b,h'⟩ <;> simp [a,b]
#print axioms blankAgreement
abbrev A (l r : List Bool) : Z0 := ⟨0,l,r⟩
abbrev C (l r : List Bool) : Z0 := ⟨2,l,r⟩
abbrev H : List Bool := [true,false,true,true]
abbrev I : List Bool := [true,true,true,true]
abbrev O (n : Nat) : List Bool := rep [true] n
abbrev Z (n : Nat) : List Bool := rep [false] n
theorem beginSweep (v : Bool) (L R : List Bool) :
    run0 (table v) 5 (A (false::L) (H++true::R)) =
      some (C ([true,false]++I++L) R) := by cases v <;> rfl
theorem skipZero (v : Bool) (L R : List Bool) :
    run0 (table v) 9 (A (false::L) (H++false::R)) =
      some (C ([true,false]++I++L) R) := by cases v <;> rfl
theorem scanOne (v : Bool) (L R : List Bool) :
    run0 (table v) 1 (C (true::L) (true::R)) =
      some (C (true::false::L) R) := by cases v <;> rfl
theorem endSweep (v : Bool) (L R : List Bool) :
    run0 (table v) 7 (C (true::L) ([true,true,false]++R)) =
      some (A L (H++R)) := by cases v <;> rfl
theorem endBlank (v : Bool) (L : List Bool) :
    run0 (table v) 7 (C (true::L) [true,true]) =
      some (A L H) := by cases v <;> rfl
theorem scan (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) n (C (true::L) (O n++R)) =
      some (C (true::(Z n++L)) R) := by
  have H := sweepR (table v) 2 [true] [] [true] [false] 1
    (by intro l r; exact scanOne v l r) n L R
  simpa only [List.nil_append,List.cons_append,List.singleton_append,Nat.one_mul] using H
theorem repAdd (B : List Bool) (n k : Nat) : rep B (n+k) = rep B n++rep B k := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [rep,ih,List.append_assoc]
theorem push (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) (n+12) (A (false::L) (H++O (n+3)++false::R)) =
      some (A (Z (n+1)++I++L) (H++R)) := by
  have h0 := beginSweep v L (O n++([true,true,false]++R))
  have h1 := scan v n (false::(I++L)) ([true,true,false]++R)
  have h2 := endSweep v (Z n++false::(I++L)) R
  have h := join0 (join0 h0 h1) h2
  have ho : O (n+3) = true::(O n++[true,true]) := by
    rw [show n+3=(n+2)+1 by omega]
    change [true]++O (n+2) = true::(O n++[true,true])
    unfold O
    rw [repAdd [true] n 2]
    rfl
  have hz : Z n++false::(I++L) = Z (n+1)++I++L := by
    unfold Z
    rw [repAdd [false] n 1]
    simp only [rep,List.append_assoc,List.singleton_append]
    rfl
  rw [ho]
  rw [hz] at h
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.singleton_append,
    show 5+n+7=n+12 by omega] using h
theorem pushAfterZero (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) (n+18) (A (false::L) (H++false::(O (n+4)++false::R))) =
      some (A (Z (n+3)++I++L) (H++R)) := by
  have h0 := skipZero v L (O (n+2)++([true,true,false]++R))
  have h1 := scan v (n+2) (false::(I++L)) ([true,true,false]++R)
  have h2 := endSweep v (Z (n+2)++false::(I++L)) R
  have h := join0 (join0 h0 h1) h2
  have ho : O (n+4) = O (n+2)++[true,true] := by
    unfold O
    rw [show n+4=(n+2)+2 by omega,repAdd]
    rfl
  have hz : Z (n+2)++false::(I++L) = Z (n+3)++I++L := by
    unfold Z
    rw [show n+3=(n+2)+1 by omega,repAdd [false] (n+2) 1]
    simp only [rep,List.append_assoc,List.singleton_append]
    rfl
  rw [ho]
  rw [hz] at h
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.singleton_append,
    show 9+(n+2)+7=n+18 by omega] using h
theorem largeBlankPop (v : Bool) (L : List Bool) :
    run0 (table v) 29 (A ([false,false,false,false]++L) H) =
      some (A (false::L) (H++[false,true,true,true,true])) := by cases v <;> rfl
#print axioms push
#print axioms pushAfterZero
#print axioms largeBlankPop
theorem pushEnd (v : Bool) (n : Nat) (L : List Bool) :
    run0 (table v) (n+12) (A (false::L) (H++O (n+3))) =
      some (A (Z (n+1)++I++L) H) := by
  have h0 := beginSweep v L (O n++[true,true])
  have h1 := scan v n (false::(I++L)) [true,true]
  have h2 := endBlank v (Z n++false::(I++L))
  have h := join0 (join0 h0 h1) h2
  have ho : O (n+3) = true::(O n++[true,true]) := by
    rw [show n+3=(n+2)+1 by omega]
    change [true]++O (n+2) = true::(O n++[true,true])
    unfold O
    rw [repAdd [true] n 2]
    rfl
  have hz : Z n++false::(I++L) = Z (n+1)++I++L := by
    unfold Z
    rw [repAdd [false] n 1]
    simp only [rep,List.append_assoc,List.singleton_append]
    rfl
  rw [ho]
  rw [hz] at h
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.singleton_append,
    show 5+n+7=n+12 by omega] using h

def runs : List Nat → List Bool
  | [] => []
  | [n] => O (n+3)
  | n::k::ns => O (n+3)++false::runs (k::ns)
def stack : List Nat → List Bool → List Bool
  | [], L => false::L
  | n::ns,L => stack ns (Z n++I++L)
def passCost : List Nat → Nat
  | [] => 0
  | n::ns => n+12+passCost ns

theorem rightPass (v : Bool) (ns : List Nat) (L : List Bool) :
    run0 (table v) (passCost ns) (A (false::L) (H++runs ns)) =
      some (A (stack ns L) H) := by
  induction ns generalizing L with
  | nil => simp [passCost,runs,stack,run0]
  | cons n ns ih =>
    cases ns with
    | nil =>
      simpa only [passCost,runs,stack,Nat.add_zero,rep,List.singleton_append,List.cons_append,List.append_assoc,List.nil_append] using pushEnd v n L
    | cons k ns =>
      have h := push v n L (runs (k::ns))
      have h' := ih (Z n++I++L)
      have hh := join0 h h'
      simpa only [passCost,runs,stack,rep,List.singleton_append,List.append_assoc] using hh
#print axioms rightPass
/-- Short-gap left pop rules, leaving the arbitrary deeper tape unchanged. -/
theorem pop1 (v : Bool) (L : List Bool) :
    run0 (table v) 49 (A ([false]++I++[false,false]++L) H) =
      some (A L (H++[false,true,true,true,true,true,true,true,true])) := by cases v <;> rfl
theorem pop2 (v : Bool) (L : List Bool) :
    run0 (table v) 44 (A ([false,false]++I++[false,false]++L) H) =
      some (A L (H++[false,true,true,true,true,false,true,true,true,true])) := by cases v <;> rfl
theorem pop3 (v : Bool) (L : List Bool) :
    run0 (table v) 49 (A ([false,false,false]++I++[false,false,false,false]++L) H) =
      some (A L (H++[false,false,true,true,true,true,true,true,false,true,true,true,true])) := by cases v <;> rfl
#print axioms pop1
#print axioms pop2
#print axioms pop3
/-- Complete rightmost-to-rightmost local stack rewrites. -/
theorem rewriteLarge (v : Bool) (L : List Bool) :
    run0 (table v) 47 (A ([false,false,false,false]++L) H) =
      some (A ([false,false,false]++I++L) H) := by cases v <;> rfl
theorem rewriteOne (v : Bool) (L : List Bool) :
    run0 (table v) 71 (A ([false]++I++[false,false,false]++L) H) =
      some (A ([false,false,false,false,false,false,false]++I++L) H) := by cases v <;> rfl
theorem rewriteTwo (v : Bool) (L : List Bool) :
    run0 (table v) 75 (A ([false,false]++I++[false,false,false]++L) H) =
      some (A ([false,false]++I++[false,false]++I++L) H) := by cases v <;> rfl
#print axioms rewriteLarge
#print axioms rewriteOne
#print axioms rewriteTwo
end BB6.Agent50ZeroLFPair
