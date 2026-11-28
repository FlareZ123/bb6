import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E0Triple
open BB6Coverage BB6Coverage.Agent31Pump

inductive Variant where
  | left | slow | right

def b1 : Variant → Move
  | .slow => ⟨false,false,4⟩
  | _ => ⟨true,true,1⟩
def f0 : Variant → Move
  | .left => ⟨true,false,1⟩
  | _ => ⟨true,true,1⟩

def machine (v : Variant) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some (b1 v))
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some (f0 v))
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

def startCost : Variant → Nat | .left => 6 | _ => 4
def carryCost : Variant → Nat | .slow => 9 | _ => 3
def entryCost : Variant → Nat | .left => 32 | .slow => 34 | .right => 30

def zeros (n : Nat) := List.replicate n false
def filled (n : Nat) := List.replicate n true ++ [false]
def digit (b : Bool) : List Bool := [b,b,b]
def sentinel : List Bool := [false,false,true,true,true]
def enc : List Bool → List Bool
  | [] => sentinel
  | b::bs => digit b ++ enc bs

def home (xs : List Bool) : Z0 := ⟨0,[true,false],false::enc xs⟩
def scan (n : Nat) (xs : List Bool) : Z0 := ⟨1,(enc xs).headD false::filled (2+3*n),(enc xs).tail⟩

theorem enc_zeros (n : Nat) (xs : List Bool) :
    enc (List.replicate n false++xs) = zeros (3*n)++enc xs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,enc,ih,digit,zeros]
    rw [show 3*(n+1)=3+3*n by omega,← List.replicate_append_replicate,List.append_assoc]
    rfl

theorem cleanStep (v : Variant) (L R : List Bool) :
    run0 (machine v) 3 ⟨0,true::true::L,R⟩ = some ⟨0,true::L,false::R⟩ := by cases v <;> rfl

theorem clean (v : Variant) (n : Nat) (R : List Bool) :
    run0 (machine v) (3*n) ⟨0,true::filled n,R⟩ = some ⟨0,[true,false],zeros n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (cleanStep v (filled n) R) (ih (false::R))
    have he : zeros n ++ false::R = zeros (n+1)++R := by
      simp only [zeros,← List.replicate_append_replicate,List.append_assoc]; rfl
    rw [he] at h
    simpa only [filled,List.replicate_succ,List.cons_append,show 3*(n+1)=3+3*n by omega] using h

theorem startScan (v : Variant) (xs : List Bool) :
    run0 (machine v) (startCost v) (home xs) = some (scan 0 xs) := by
  cases v <;> cases xs with
  | nil => rfl
  | cons b xs => cases b <;> rfl

theorem scanOne (v : Variant) (L R : List Bool) :
    run0 (machine v) (carryCost v) ⟨1,true::true::L,[true,true]++R⟩ =
    some ⟨1,R.headD false::[true,true,true,true]++L,R.tail⟩ := by cases v <;> cases R <;> rfl

theorem scanZero (v : Variant) (L R : List Bool) :
    run0 (machine v) 5 ⟨1,false::true::L,[false,false]++R⟩ =
    some ⟨0,true::L,[true,true,true]++R⟩ := by cases v <;> rfl

theorem overflow (v : Variant) (L : List Bool) :
    run0 (machine v) (9+carryCost v) ⟨1,false::L,[false,true,true,true]⟩ =
    some ⟨0,[true,true,true,true,true]++L,[true,true,true]⟩ := by cases v <;> rfl

/-- A full scan consumes exactly the leading 1 digits. A zero digit is
    filled and the lower digits cleared; overflow grows the sentinel. -/
theorem resume (v : Variant) (xs : List Bool) (n : Nat) :
    ∃ t ys, 0<t ∧ run0 (machine v) t (scan n xs) = some (home ys) := by
  induction xs generalizing n with
  | nil =>
    have hs := overflow v (filled (2+3*n))
    have he : [true,true,true,true,true]++filled (2+3*n) = true::filled (6+3*n) := by
      simp only [filled,show 6+3*n=4+(2+3*n) by omega,← List.replicate_append_replicate,List.append_assoc]; rfl
    rw [he] at hs
    have h := join0 hs (clean v (6+3*n) [true,true,true])
    refine ⟨9+carryCost v+3*(6+3*n),List.replicate (n+1) false,by omega,?_⟩
    have he' : zeros (6+3*n)++[true,true,true] = false::enc (List.replicate (n+1) false) := by
      have h0 := enc_zeros (n+1) []
      rw [List.append_nil] at h0
      rw [h0]
      simp only [enc,sentinel,zeros,show 6+3*n=1+(3*(n+1)+2) by omega,← List.replicate_append_replicate,List.append_assoc]; rfl
    rw [he'] at h
    exact h
  | cons b xs ih =>
    cases b with
    | false =>
      have hs := scanZero v (filled (1+3*n)) (enc xs)
      have h := join0 hs (clean v (1+3*n) (digit true++enc xs))
      refine ⟨5+3*(1+3*n),List.replicate n false++true::xs,by omega,?_⟩
      have he : zeros (1+3*n)++(digit true++enc xs) = false::enc (List.replicate n false++true::xs) := by
        rw [enc_zeros]
        simp only [enc,zeros,← List.replicate_append_replicate,List.append_assoc]; rfl
      rw [he] at h
      have heL : false::true::filled (1+3*n) = false::filled (2+3*n) := by
        simp only [filled,show 2+3*n=(1+3*n)+1 by omega,List.replicate_succ,List.cons_append]
      rw [heL] at h
      exact h
    | true =>
      have hs := scanOne v (filled (1+3*n)) (enc xs)
      have he : [true,true,true,true]++filled (1+3*n) = filled (2+3*(n+1)) := by
        simp only [filled,show 2+3*(n+1)=4+(1+3*n) by omega,← List.replicate_append_replicate,List.append_assoc]; rfl
      have heL : true::true::filled (1+3*n) = true::filled (2+3*n) := by
        simp only [filled,show 2+3*n=(1+3*n)+1 by omega,List.replicate_succ,List.cons_append]
      rw [heL] at hs
      change run0 (machine v) (carryCost v) _ = some ⟨1,(enc xs).headD false::([true,true,true,true]++filled (1+3*n)),(enc xs).tail⟩ at hs
      rw [he] at hs
      obtain ⟨t,ys,ht,hr⟩ := ih (n+1)
      exact ⟨carryCost v+t,ys,by omega,join0 hs hr⟩

theorem entry (v : Variant) : run0 (machine v) (entryCost v) ⟨0,[],[]⟩ = some (home []) := by cases v <;> rfl

theorem arbitrary (v : Variant) (k : Nat) : ∃ t w, k≤t ∧ run0 (machine v) t ⟨0,[],[]⟩ = some (home w) := by
  induction k with
  | zero => exact ⟨entryCost v,[],by omega,entry v⟩
  | succ k ih =>
    obtain ⟨t,w,ht,hr⟩ := ih
    obtain ⟨d,u,hd,hs⟩ := resume v w 0
    exact ⟨t+(startCost v+d),u,by omega,join0 hr (join0 (startScan v w) hs)⟩

theorem never (v : Variant) (m : Machine) (hm : compatible (machine v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,w,ht,hr⟩ := arbitrary v n
  have hproj : (BB6Coverage.Agent50Zipper.zrun (machine v) t start).map project = some (home w) :=
    (run_project (machine v) t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun (machine v) t start with
  | none => simp [h] at hproj
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound (machine v) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

namespace M1388
def table := machine .left
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := E0Triple.never .left m hm
end M1388
namespace M1393
def table := machine .slow
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := E0Triple.never .slow m hm
end M1393
namespace M1395
def table := machine .right
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := E0Triple.never .right m hm
end M1395
#print axioms never
#print axioms M1388.never
#print axioms M1393.never
#print axioms M1395.never
end BB6.Agent19Raw40.E0Triple
