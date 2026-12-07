import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent49.Box27D14V19LeftCounter
open BB6Coverage BB6Coverage.Agent31Pump

/-! Three A1-hole rows: a guarded two-bit counter, with arbitrary carry length. -/
inductive Variant
  | r00 | r01 | r02
  deriving DecidableEq, Repr

def table (v : Variant) : PartialMachine := fun (q,b) =>
  match v,q.val,b with
  | _, 0, false => some (some ⟨true,true,1⟩)
  | _, 1, false => some (some ⟨true,false,2⟩)
  | _, 1, true => some (some ⟨true,true,5⟩)
  | _, 2, false => some (some ⟨false,false,3⟩)
  | _, 2, true => some (some ⟨false,false,3⟩)
  | _, 3, false => some (some ⟨false,true,3⟩)
  | _, 3, true => some (some ⟨true,false,4⟩)
  | .r00, 4, false => some (some ⟨false,true,1⟩)
  | .r01, 4, false | .r02, 4, false => some (some ⟨false,true,5⟩)
  | _, 4, true => some (some ⟨true,true,2⟩)
  | .r00, 5, false | .r02, 5, false => some (some ⟨true,false,3⟩)
  | .r01, 5, false => some (some ⟨true,false,2⟩)
  | _, 5, true => some (some ⟨true,true,0⟩)
  | _,_,_ => none

def base : Variant → Nat
  | .r00 => 2
  | _ => 1

def returnCost : Variant → Nat
  | .r00 => 7
  | _ => 2

def entryCost : Variant → Nat
  | .r00 => 27
  | _ => 14

def stopCost : Variant → Nat
  | .r01 => 5
  | _ => 4

def extra : Variant → Nat
  | .r01 => 0
  | _ => 1

def extraR : Variant → Nat
  | .r01 => 1
  | _ => 0

def zz : List Bool := [false,false]
def ones (n : Nat) := List.replicate n true
def zeros (n : Nat) := List.replicate n false
def phase (v : Variant) (k : Nat) (R : List Bool) : Z0 :=
  ⟨0,false::(ones (3*k+base v)++zz),R⟩

inductive Good : List Bool → Prop
  | cap : Good [true]
  | cap2 (b : Bool) : Good [b,true]
  | block (a b : Bool) (R : List Bool) : Good R → Good (a::b::false::R)

theorem first (v : Variant) :
    run0 (table v) (entryCost v) ⟨0,[],[]⟩ = some (phase v 0 [true]) := by
  cases v <;> rfl

theorem returnAtom (v : Variant) (R : List Bool) :
    run0 (table v) (returnCost v) ⟨4,zz,true::(zeros (base v)++R)⟩ =
      some (phase v 0 R) := by cases v <;> rfl

theorem pushAtom (v : Variant) (L R : List Bool) :
    run0 (table v) 3 ⟨0,false::L,true::true::false::R⟩ =
      some ⟨0,false::true::true::true::L,R⟩ := by cases v <;> rfl

theorem stopZeroAtom (v : Variant) (L R : List Bool) :
    run0 (table v) 4 ⟨0,false::true::L,false::R⟩ =
      some ⟨4,L,true::false::true::R⟩ := by cases v <;> rfl

theorem stopOneAtom (v : Variant) (L R : List Bool) :
    run0 (table v) (stopCost v) ⟨0,false::true::L,true::false::R⟩ =
      some ⟨4,ones (extra v)++true::L,true::(zeros (extraR v)++true::R)⟩ := by
  cases v <;> rfl

theorem capAtom (v : Variant) (L : List Bool) :
    run0 (table v) (stopCost v) ⟨0,false::true::L,[true]⟩ =
      some ⟨4,ones (extra v)++true::L,true::(zeros (extraR v)++[true])⟩ := by
  cases v <;> rfl

theorem cap2Atom (v : Variant) (L : List Bool) :
    run0 (table v) 7 ⟨0,false::true::L,[true,true]⟩ =
      some ⟨4,true::true::true::L,[true,false,true]⟩ := by
  cases v <;> rfl

theorem unwindAtom (v : Variant) (L R : List Bool) :
    run0 (table v) 3 ⟨4,true::L,true::R⟩ =
      some ⟨4,L,true::false::R⟩ := by cases v <;> rfl

theorem rep_add (a b : Nat) (x : Bool) :
    List.replicate (a+b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega,List.replicate_succ,List.replicate_succ,ih]
    rfl

theorem unwind (v : Variant) (n : Nat) (R : List Bool) :
    run0 (table v) (3*n) ⟨4,ones n++zz,true::R⟩ =
      some ⟨4,zz,true::(zeros n++R)⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have H := join0 (unwindAtom v (ones n++zz) R) (ih (false::R))
    rw [Nat.mul_succ,Nat.add_comm (3*n) 3]
    change run0 (table v) (3+3*n)
      ⟨4,true::(ones n++zz),true::R⟩ = some ⟨4,zz,true::(zeros (n+1)++R)⟩
    rw [show zeros (n+1)=zeros n++[false] by exact List.replicate_succ']
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using H

theorem push (v : Variant) (k : Nat) (R : List Bool) :
    run0 (table v) 3 (phase v k (true::true::false::R)) =
      some (phase v (k+1) R) := by
  have H := pushAtom v (ones (3*k+base v)++zz) R
  unfold phase
  rw [show 3*(k+1)+base v=3+(3*k+base v) by omega]
  simpa only [ones,rep_add,List.replicate_succ,List.replicate_zero,
    List.cons_append,List.nil_append,List.append_assoc] using H

def pad (k : Nat) (R : List Bool) : List Bool := zeros (3*k)++R

theorem padGood (k : Nat) (R : List Bool) (h : Good R) : Good (pad k R) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    unfold pad at *
    rw [show 3*(k+1)=3+3*k by omega]
    simp only [zeros,rep_add,List.replicate_succ,List.replicate_zero,
      List.cons_append,List.nil_append]
    exact Good.block false false _ ih

theorem finish (v : Variant) (n m k j : Nat) (R : List Bool)
    (h : n+m = base v+(3*k+j)) :
    run0 (table v) (3*n+returnCost v)
      ⟨4,ones n++zz,true::(zeros m++R)⟩ =
      some (phase v 0 (zeros (3*k+j)++R)) := by
  have H := unwind v n (zeros m++R)
  have he : zeros n++(zeros m++R) = zeros (base v)++(zeros (3*k+j)++R) := by
    unfold zeros
    rw [← List.append_assoc,← rep_add,h,rep_add,List.append_assoc]
  rw [he] at H
  exact join0 H (returnAtom v _)

theorem base_pos (v : Variant) : 0 < base v := by cases v <;> decide
theorem extra_sum (v : Variant) : extra v+extraR v=1 := by cases v <;> rfl
theorem phase_split (v : Variant) (k : Nat) (R : List Bool) :
    phase v k R = ⟨0,false::true::(ones (3*k+base v-1)++zz),R⟩ := by
  have hp := base_pos v
  unfold phase ones
  have he : List.replicate (3*k+base v) true = true::List.replicate (3*k+base v-1) true := by
    rw [← List.replicate_succ]
    congr 1
    omega
  rw [he,List.cons_append]

theorem stopZero (v : Variant) (k : Nat) (R : List Bool) :
    ∃ t, 0<t ∧ run0 (table v) t (phase v k (false::R)) =
      some (phase v 0 (pad k (true::R))) := by
  have hp := base_pos v
  have H1 := stopZeroAtom v (ones (3*k+base v-1)++zz) R
  rw [← phase_split] at H1
  have H2 := finish v (3*k+base v-1) 1 k 0 (true::R) (by omega)
  refine ⟨4+(3*(3*k+base v-1)+returnCost v),by omega,?_⟩
  exact join0 H1 H2

theorem ones_extra (v : Variant) (k : Nat) :
    ones (extra v)++true::(ones (3*k+base v-1)++zz) =
      ones (3*k+base v+extra v)++zz := by
  have hp := base_pos v
  unfold ones
  rw [← List.cons_append,← List.replicate_succ,← List.append_assoc,← rep_add]
  have he : extra v+(3*k+base v-1+1)=3*k+base v+extra v := by omega
  rw [he]

theorem stopOne (v : Variant) (k : Nat) (R : List Bool) :
    ∃ t, 0<t ∧ run0 (table v) t (phase v k (true::false::R)) =
      some (phase v 0 (pad k (false::true::R))) := by
  have H1 := stopOneAtom v (ones (3*k+base v-1)++zz) R
  rw [← phase_split,ones_extra] at H1
  have H2 := finish v (3*k+base v+extra v) (extraR v) k 1 (true::R) (by have h:=extra_sum v; omega)
  have H := join0 H1 H2
  refine ⟨stopCost v+(3*(3*k+base v+extra v)+returnCost v),?_,?_⟩
  · have h : 0<stopCost v := by cases v <;> decide
    omega
  · have he : zeros (3*k+1) = zeros (3*k)++[false] := List.replicate_succ'
    rw [he,List.append_assoc] at H
    exact H

theorem stopCap (v : Variant) (k : Nat) :
    ∃ t, 0<t ∧ run0 (table v) t (phase v k [true]) =
      some (phase v 0 (pad k [false,true])) := by
  have H1 := capAtom v (ones (3*k+base v-1)++zz)
  rw [← phase_split,ones_extra] at H1
  have H2 := finish v (3*k+base v+extra v) (extraR v) k 1 [true] (by have h:=extra_sum v; omega)
  have H := join0 H1 H2
  refine ⟨stopCost v+(3*(3*k+base v+extra v)+returnCost v),?_,?_⟩
  · have h : 0<stopCost v := by cases v <;> decide
    omega
  · have he : zeros (3*k+1) = zeros (3*k)++[false] := List.replicate_succ'
    rw [he,List.append_assoc] at H
    exact H

theorem ones_cap2 (v : Variant) (k : Nat) :
    true::true::true::(ones (3*k+base v-1)++zz) = ones (3*k+base v+2)++zz := by
  have hp := base_pos v
  unfold ones
  rw [show 3*k+base v+2=(3*k+base v-1)+3 by omega]
  simp only [List.replicate_succ,List.cons_append]

theorem stopCap2 (v : Variant) (k : Nat) :
    ∃ t, 0<t ∧ run0 (table v) t (phase v k [true,true]) =
      some (phase v 0 (pad (k+1) [true])) := by
  have H1 := cap2Atom v (ones (3*k+base v-1)++zz)
  rw [← phase_split,ones_cap2] at H1
  have H2 := finish v (3*k+base v+2) 1 (k+1) 0 [true] (by omega)
  exact ⟨7+(3*(3*k+base v+2)+returnCost v),by omega,join0 H1 H2⟩

theorem carry (v : Variant) (R : List Bool) (hg : Good R) (k : Nat) :
    ∃ t R', 0<t ∧ Good R' ∧ run0 (table v) t (phase v k R) = some (phase v 0 R') := by
  induction hg generalizing k with
  | cap =>
    obtain ⟨t,ht,hr⟩ := stopCap v k
    exact ⟨t,_,ht,padGood k _ (Good.cap2 false),hr⟩
  | cap2 b =>
    cases b with
    | false =>
      obtain ⟨t,ht,hr⟩ := stopZero v k [true]
      exact ⟨t,_,ht,padGood k _ (Good.cap2 true),hr⟩
    | true =>
      obtain ⟨t,ht,hr⟩ := stopCap2 v k
      exact ⟨t,_,ht,padGood (k+1) _ Good.cap,hr⟩
  | block a b R hg ih =>
    cases a with
    | false =>
      obtain ⟨t,ht,hr⟩ := stopZero v k (b::false::R)
      exact ⟨t,_,ht,padGood k _ (Good.block true b R hg),hr⟩
    | true =>
      cases b with
      | false =>
        obtain ⟨t,ht,hr⟩ := stopOne v k (false::R)
        exact ⟨t,_,ht,padGood k _ (Good.block false true R hg),hr⟩
      | true =>
        obtain ⟨t,R',ht,hg',hr⟩ := ih (k+1)
        exact ⟨3+t,R',by omega,hg',join0 (push v k R) hr⟩

theorem arbitrary (v : Variant) (n : Nat) :
    ∃ t R, n≤t ∧ Good R ∧ run0 (table v) t ⟨0,[],[]⟩ = some (phase v 0 R) := by
  induction n with
  | zero => exact ⟨entryCost v,[true],by omega,Good.cap,first v⟩
  | succ n ih =>
    obtain ⟨t,R,ht,hg,hr⟩ := ih
    obtain ⟨a,R',ha,hg',hs⟩ := carry v R hg 0
    exact ⟨t+a,R',by omega,hg',join0 hr hs⟩

open BB6Coverage.Agent50Zipper
theorem never (v : Variant) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,R,ht,hg,hr⟩ := arbitrary v n
  have hz : (zrun (table v) t start).map project = some (phase v 0 R) :=
    (run_project (table v) t start).trans hr
  cases h : zrun (table v) t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound (table v) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms carry
#print axioms arbitrary
#print axioms never
end BB6.Agent49.Box27D14V19LeftCounter
