import SweepPumping
import Raw34Plan
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1OneRA.PairCounter
inductive Variant where | a | b | c | d deriving DecidableEq
def p : Variant → PartialMachine
 | .a => table [21,15,22,18,11,20,16,23,7,3,0,11]
 | .b => table [21,15,22,18,11,20,16,23,19,3,0,11]
 | .c => table [21,15,22,19,11,20,16,23,0,11,6,3]
 | .d => table [21,15,22,19,11,20,16,23,0,11,18,3]
def e : Variant → Fin 6 | .a | .b => 4 | .c | .d => 5
def finishCost : Variant → Nat | .a | .c => 13 | .b | .d => 11
def oddCost : Variant → Nat | .a | .c => 12 | .b | .d => 10
def P : List Bool := [true,true]
def Q : List Bool := [true,false]
def L : List Bool := [true,false,true]
def gate (bs : List Bool) : Z0 := ⟨3,L,P++bs⟩
def mid (k : Nat) (bs : List Bool) : Z0 := ⟨3,rep P (k+1)++L,bs⟩
def back (v : Variant) (odd : Bool) (k : Nat) (R : List Bool) : Z0 := ⟨e v,rep P (k+1)++(if odd then L else [false,true]),P++R⟩
theorem enter (v : Variant) (bs : List Bool) : run0 (p v) 2 (gate bs) = some (mid 0 bs) := by cases v <;> rfl
theorem carry (v : Variant) (k : Nat) (bs : List Bool) : run0 (p v) 2 (mid k (P++bs)) = some (mid (k+1) bs) := by cases v <;> rfl
theorem evenL (k : Nat) : true::(rep P k++L) = rep P (k+1)++[false,true] := by
 induction k with
 | zero => rfl
 | succ k ih => simpa only [rep,P,List.cons_append,List.nil_append] using congrArg (fun xs => true::true::xs) ih
theorem turnZero (v : Variant) (k : Nat) (bs : List Bool) : run0 (p v) 5 (mid k (false::bs)) = some (back v false k bs) := by
 unfold back; simp only [Bool.false_eq_true,ite_false,← evenL]; cases v <;> rfl
theorem turnEnd (v : Variant) (k : Nat) : run0 (p v) 5 (mid k []) = some (back v false k []) := by
 unfold back; simp only [Bool.false_eq_true,ite_false,← evenL]; cases v <;> rfl
theorem turnOddZero (v : Variant) (k : Nat) (bs : List Bool) : run0 (p v) 6 (mid k (true::false::bs)) = some (back v true k bs) := by cases v <;> rfl
theorem turnOddEnd (v : Variant) (k : Nat) : run0 (p v) 6 (mid k [true]) = some (back v true k []) := by cases v <;> rfl
theorem transfer (v : Variant) (L R : List Bool) : run0 (p v) 2 ⟨e v,P++L,R⟩ = some ⟨e v,L,Q++R⟩ := by cases v <;> rfl
theorem finishEven (v : Variant) (R : List Bool) : run0 (p v) (finishCost v) ⟨e v,[false,true],[true,false,true]++R⟩ = some (gate R) := by cases v <;> rfl
theorem finishOdd (v : Variant) (R : List Bool) : run0 (p v) (oddCost v) ⟨e v,L,[true,false,true]++R⟩ = some (gate (true::R)) := by cases v <;> rfl
def rest (k : Nat) (R : List Bool) : List Bool := (rep Q k++P++R).tail
theorem rest_head (k : Nat) (R : List Bool) : rep Q k++P++R = true::rest k R := by cases k <;> rfl
theorem drain (v : Variant) (odd : Bool) (k : Nat) (R : List Bool) :
  run0 (p v) (2*(k+1)+(if odd then oddCost v else finishCost v)) (back v odd k R) = some (gate (if odd then true::rest k R else rest k R)) := by
 have h := sweepL (p v) (e v) [] [] P Q 2 (transfer v) (k+1) (if odd then L else [false,true]) (P++R)
 simp only [List.nil_append] at h
 rw [show rep Q (k+1)++(P++R) = [true,false,true]++rest k R by
   change true::false::(rep Q k++(P++R)) = true::false::true::rest k R
   rw [← List.append_assoc, rest_head]] at h
 cases odd with
 | false => exact join0 h (finishEven v (rest k R))
 | true => exact join0 h (finishOdd v (rest k R))
theorem scan (v : Variant) (bs : List Bool) (k : Nat) : ∃ n R, 0<n ∧ run0 (p v) n (mid k bs) = some (gate R) := by
 cases bs with
 | nil => exact ⟨_,_,by omega,join0 (turnEnd v k) (drain v false k [])⟩
 | cons a bs =>
  cases a with
  | false => exact ⟨_,_,by omega,join0 (turnZero v k bs) (drain v false k bs)⟩
  | true =>
   cases bs with
   | nil => exact ⟨_,_,by omega,join0 (turnOddEnd v k) (drain v true k [])⟩
   | cons b bs =>
    cases b with
    | false => exact ⟨_,_,by omega,join0 (turnOddZero v k bs) (drain v true k bs)⟩
    | true =>
      obtain ⟨n,R,hn,h⟩ := scan v bs (k+1)
      exact ⟨2+n,R,by omega,join0 (carry v k bs) h⟩
 termination_by bs.length
theorem return_gate (v : Variant) (bs : List Bool) : ∃ n R, 0<n ∧ run0 (p v) n (gate bs) = some (gate R) := by
 obtain ⟨n,R,hn,h⟩ := scan v bs 0
 exact ⟨2+n,R,by omega,join0 (enter v bs) h⟩
def entryTime : Variant → Nat | .a | .c => 14 | .b | .d => 12
theorem entry (v : Variant) : run0 (p v) (entryTime v) ⟨0,[],[]⟩ = some (gate []) := by cases v <;> decide +kernel
theorem never (v : Variant) (m : Machine) (hm : compatible (p v) m) : NeverHalts m := by
 have arbitrary : ∀ k : Nat, ∃ t bs, k ≤ t ∧ run0 (p v) t ⟨0,[],[]⟩ = some (gate bs) := by
   intro k
   induction k with
   | zero => exact ⟨entryTime v,[],by omega,entry v⟩
   | succ k ih =>
     obtain ⟨t,bs,ht,hr⟩ := ih
     obtain ⟨n,R,hn,h⟩ := return_gate v bs
     exact ⟨t+n,R,by omega,join0 hr h⟩
 intro n
 obtain ⟨t,bs,ht,hr⟩ := arbitrary n
 have hz : (zrun (p v) t start).map project = some (gate bs) :=
   (run_project (p v) t start).trans hr
 cases h : zrun (p v) t start with
 | none => simp [h] at hz
 | some z =>
   have H := zrun_sound (p v) m hm t start z h
   rw [start_embed] at H
   rw [show t=n+(t-n) by omega,run_append] at H
   cases he : run m n blank with
   | none => simp [he] at H
   | some c => rfl
#print axioms return_gate
#print axioms never
end BB6.Agent23C1OneRA.PairCounter
