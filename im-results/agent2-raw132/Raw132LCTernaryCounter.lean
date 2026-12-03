import Raw132LDRunBridge
import Agent46CanonicalCut

namespace BB6.Agent46Raw132LCTernary
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent2Raw132LDRunBridge (bits Equiv equiv_refl equiv_symm equiv_trans equiv_run bits_head_eq bits_tail_eq)
set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- false: 2485 (F0=0RA); true: 2552 (F0=0RB). E1 is the only hole. -/
def table (v : Bool) : PartialMachine := FAR.fromCodes [7,11,11,3,13,20,17,16,10,24,if v then 5 else 1,22]
def O (n : Nat) : List Bool := List.replicate n true
def mark (v : Bool) : List Bool := if v then [true,false] else [false]
def cfg (v : Bool) (k : Nat) (R : List Bool) : Z0 := ⟨0,R.headD false :: (O (2*k) ++ mark v),R.tail⟩

theorem cfg_equiv (v : Bool) (k : Nat) {a b : List Bool} (h : bits a = bits b) : Equiv (cfg v k a) (cfg v k b) :=
  ⟨rfl,congrArg (fun x => bits (x::(O (2*k)++mark v))) (bits_head_eq h),bits_tail_eq h⟩
theorem bits_append_congr (p : List Bool) {a b : List Bool} (h : bits a = bits b) : bits (p++a) = bits (p++b) := by
  induction p with
  | nil => exact h
  | cons x xs ih => simp only [List.cons_append,bits,ih]
theorem ones_snoc (n : Nat) (R : List Bool) : O n ++ true::R = O (n+1) ++ R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true::(O n ++ true::R) = true::(O (n+1) ++ R)
    rw [ih]

theorem scan (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) 2 (cfg v k (false::true::R)) = some (cfg v (k+1) R) := by
  have e : O (2*(k+1)) = true::true::O (2*k) := by
    rw [show 2*(k+1)=2*k+2 by omega]; rfl
  unfold cfg; rw [e]; cases v <;> rfl

theorem f_one (v : Bool) (L R : List Bool) : run0 (table v) 1 ⟨5,true::L,R⟩ = some ⟨5,L,true::R⟩ := by cases v <;> rfl
theorem f_sweep (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) n ⟨5,O n ++ L,R⟩ = some ⟨5,L,O n ++ R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have H := join0 (f_one v (O n++L) R) (ih (true::R))
    rw [show 1+n=n+1 by omega,ones_snoc] at H
    exact H

def extra (v : Bool) : Nat := if v then 3 else 1
theorem f_finish (v : Bool) (R : List Bool) : run0 (table v) (extra v) ⟨5,mark v,R⟩ = some (cfg v 0 R) := by cases v <;> rfl

theorem f_return (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) (n+extra v) ⟨5,O n++mark v,R⟩ = some (cfg v 0 (O n++R)) :=
  join0 (f_sweep v n (mark v) R) (f_finish v (O n++R))

theorem turnD (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) 2 (cfg v k (true::true::R)) = some ⟨5,O (2*k+1)++mark v,false::R⟩ := by cases v <;> rfl
theorem turnC (v : Bool) (k : Nat) (b : Bool) (R : List Bool) :
    run0 (table v) 5 (cfg v k (true::false::true::b::R)) = some ⟨5,O (2*k)++mark v,false::true::false::b::R⟩ := by cases v <;> rfl
theorem turnAC (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) 3 (cfg v k (false::false::true::false::R)) = some ⟨5,O (2*k+2)++mark v,false::false::R⟩ := by cases v <;> rfl
theorem turnBlank (v : Bool) (k : Nat) :
    run0 (table v) 12 (cfg v k []) = some ⟨5,O (2*k+1)++mark v,[false,true,false,false]⟩ := by cases v <;> rfl

theorem returnD (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) (2+(2*k+1+extra v)) (cfg v k (true::true::R)) = some (cfg v 0 (O (2*k)++true::false::R)) := by
  have H := join0 (turnD v k R) (f_return v (2*k+1) (false::R))
  rw [← ones_snoc (2*k) (false::R)] at H
  exact H

theorem returnC (v : Bool) (k : Nat) (b : Bool) (R : List Bool) :
    run0 (table v) (5+(2*k+extra v)) (cfg v k (true::false::true::b::R)) = some (cfg v 0 (O (2*k)++false::true::false::b::R)) :=
  join0 (turnC v k b R) (f_return v (2*k) (false::true::false::b::R))

theorem returnAC (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) (3+(2*k+2+extra v)) (cfg v k (false::false::true::false::R)) = some (cfg v 0 (O (2*k)++true::true::false::false::R)) := by
  have H := join0 (turnAC v k R) (f_return v (2*k+2) (false::false::R))
  rw [← ones_snoc (2*k+1) (false::false::R),← ones_snoc (2*k) (true::false::false::R)] at H
  exact H

theorem returnBlank (v : Bool) (k : Nat) :
    run0 (table v) (12+(2*k+1+extra v)) (cfg v k []) = some (cfg v 0 (O (2*k)++[true,false,true,false,false])) := by
  have H := join0 (turnBlank v k) (f_return v (2*k+1) [false,true,false,false])
  rw [← ones_snoc (2*k) [false,true,false,false]] at H
  exact H

inductive Digit | zero | one | two deriving DecidableEq, Repr
inductive Phase | empty | cc | b | dcc | ccc | bac deriving DecidableEq, Repr

def block : Digit → List Bool
  | .zero => [true,true,true,true]
  | .one => [true,false,true,true]
  | .two => [false,true,false,true]
def terminal : Phase → List Bool
  | .empty => []
  | .cc => [true,false,true,false]
  | .b => [false,true]
  | .dcc => [true,true,true,false,true,false]
  | .ccc => [true,false,true,false,true,false]
  | .bac => [false,true,false,false,true,false]
def enc : List Digit → Phase → List Bool
  | [],p => terminal p
  | d::ds,p => block d ++ enc ds p

theorem enc_reset (j : Nat) (ds : List Digit) (p : Phase) :
    enc (List.replicate j .zero ++ ds) p = O (4*j) ++ enc ds p := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change block .zero ++ enc (List.replicate j .zero ++ ds) p = O (4*(j+1)) ++ enc ds p
    rw [ih,show 4*(j+1)=4*j+4 by omega]
    rfl

def Reaches (v : Bool) (j : Nat) (R : List Bool) : Prop :=
  ∃ (n : Nat) (ds : List Digit) (p : Phase) (z : Z0), 0<n ∧ run0 (table v) n (cfg v (2*j) R) = some z ∧ Equiv z (cfg v 0 (enc ds p))

theorem zero_case (v : Bool) (j : Nat) (ds : List Digit) (p : Phase) : Reaches v j (enc (.zero::ds) p) := by
  have h := returnD v (2*j) (true::true::enc ds p)
  exact ⟨_,List.replicate j .zero ++ .one::ds,p,_,by omega,h,by
    rw [enc_reset,show 2*(2*j)=4*j by omega]; exact equiv_refl _⟩

theorem one_case (v : Bool) (j : Nat) (ds : List Digit) (p : Phase) : Reaches v j (enc (.one::ds) p) := by
  have h := returnC v (2*j) true (enc ds p)
  exact ⟨_,List.replicate j .zero ++ .two::ds,p,_,by omega,h,by
    rw [enc_reset,show 2*(2*j)=4*j by omega]; exact equiv_refl _⟩

theorem terminal_case (v : Bool) (j : Nat) (p : Phase) : Reaches v j (terminal p) := by
  cases p with
  | empty =>
    have h := returnBlank v (2*j)
    refine ⟨_,List.replicate j .zero,.cc,_,by omega,h,?_⟩
    rw [show List.replicate j Digit.zero = List.replicate j Digit.zero ++ [] by simp, enc_reset,show 2*(2*j)=4*j by omega]
    apply cfg_equiv
    apply bits_append_congr
    rfl
  | cc =>
    have h := returnC v (2*j) false []
    refine ⟨_,List.replicate j .zero,.b,_,by omega,h,?_⟩
    rw [show List.replicate j Digit.zero = List.replicate j Digit.zero ++ [] by simp,enc_reset,show 2*(2*j)=4*j by omega]
    apply cfg_equiv
    apply bits_append_congr
    rfl
  | b =>
    have h := join0 (scan v (2*j) []) (returnBlank v (2*j+1))
    refine ⟨_,List.replicate j .zero,.dcc,_,by omega,h,?_⟩
    rw [show List.replicate j Digit.zero = List.replicate j Digit.zero ++ [] by simp,enc_reset,show 2*(2*j+1)=4*j+2 by omega]
    apply cfg_equiv
    rw [← ones_snoc (4*j+1) [true,false,true,false,false],← ones_snoc (4*j) [true,true,false,true,false,false]]
    apply bits_append_congr
    rfl
  | dcc =>
    have h := returnD v (2*j) [true,false,true,false]
    refine ⟨_,List.replicate j .zero,.ccc,_,by omega,h,?_⟩
    rw [show List.replicate j Digit.zero = List.replicate j Digit.zero ++ [] by simp,enc_reset,show 2*(2*j)=4*j by omega]
    exact equiv_refl _
  | ccc =>
    have h := returnC v (2*j) false [true,false]
    refine ⟨_,List.replicate j .zero,.bac,_,by omega,h,?_⟩
    rw [show List.replicate j Digit.zero = List.replicate j Digit.zero ++ [] by simp,enc_reset,show 2*(2*j)=4*j by omega]
    exact equiv_refl _
  | bac =>
    have h := join0 (scan v (2*j) [false,false,true,false]) (returnAC v (2*j+1) [])
    refine ⟨_,List.replicate j .zero ++ [.zero],.empty,_,by omega,h,?_⟩
    rw [enc_reset,show 2*(2*j+1)=4*j+2 by omega]
    apply cfg_equiv
    rw [← ones_snoc (4*j+1) [true,true,false,false],← ones_snoc (4*j) [true,true,true,false,false]]
    apply bits_append_congr
    rfl

theorem returnAll (v : Bool) (j : Nat) (ds : List Digit) (p : Phase) : Reaches v j (enc ds p) := by
  induction ds generalizing j with
  | nil => exact terminal_case v j p
  | cons d ds ih =>
    cases d with
    | zero => exact zero_case v j ds p
    | one => exact one_case v j ds p
    | two =>
      have h := join0 (scan v (2*j) (false::true::enc ds p)) (scan v (2*j+1) (enc ds p))
      rw [show 2*j+1+1=2*(j+1) by omega] at h
      obtain ⟨n,u,ph,z,hn,hr,he⟩ := ih (j+1)
      exact ⟨_,u,ph,z,by omega,join0 h hr,he⟩

def seedPhase (v : Bool) : Phase := if v then .b else .empty
def seedTime (v : Bool) : Nat := if v then 15 else 0
theorem entry (v : Bool) : ∃ z, run0 (table v) (seedTime v) ⟨0,[],[]⟩ = some z ∧ Equiv z (cfg v 0 (enc [] (seedPhase v))) := by
  cases v <;> exact ⟨_,rfl,⟨rfl,rfl,rfl⟩⟩

theorem live (v : Bool) (k : Nat) : ∃ (t : Nat) (ds : List Digit) (p : Phase) (z : Z0), k ≤ t ∧ run0 (table v) t ⟨0,[],[]⟩ = some z ∧ Equiv z (cfg v 0 (enc ds p)) := by
  induction k with
  | zero =>
    obtain ⟨z,hr,he⟩ := entry v
    exact ⟨seedTime v,[],seedPhase v,z,by omega,hr,he⟩
  | succ k ih =>
    obtain ⟨t,ds,p,z,ht,hr,he⟩ := ih
    obtain ⟨n,u,ph,z',hn,hr',he'⟩ := returnAll v 0 ds p
    obtain ⟨z'',hr'',he''⟩ := equiv_run (table v) n (equiv_symm he) hr'
    exact ⟨t+n,u,ph,z'',by omega,join0 hr hr'',equiv_trans (equiv_symm he'') he'⟩

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,ds,p,z,ht,hr,_⟩ := live v n
  have hz : (zrun (table v) t start).map project = some z := (run_project (table v) t start).trans hr
  cases h : zrun (table v) t start with
  | none => simp [h] at hz
  | some zz =>
    have H := zrun_sound (table v) m hm t start zz h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    change (run m n blank).bind (run m (t-n)) = some (embed zz) at H
    cases he : run m n blank with
    | none => rw [he] at H; contradiction
    | some c => rfl

theorem cover (v : Bool) (B : Nat) : Cover (WeightedBound B) (table v) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never v m hm)
theorem cover2485 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,11,11,3,13,20,17,16,10,24,1,22]) := cover false B
theorem cover2552 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,11,11,3,13,20,17,16,10,24,5,22]) := cover true B

#print axioms returnAll
#print axioms cover2485
#print axioms cover2552
end BB6.Agent46Raw132LCTernary
