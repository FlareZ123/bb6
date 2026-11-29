import SweepPumping
import Raw34Plan
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1ZeroLA.Defect
inductive V where | a | b deriving DecidableEq
def p : V → PartialMachine
 | .a => table [21,18,22,20,11,2,16,23,0,7,14,16]
 | .b => table [21,18,22,20,11,2,16,23,0,7,14,5]
def X : List Bool := [true,false]
def Y : List Bool := [false,true]
def O : List Bool := [true,true,true,true]
def Q : List Bool := [false,true,false,true]
def base (n : Nat) : Z0 := ⟨0,[],rep Y (n+1)++[false]⟩
def defect (k b : Nat) : Z0 := ⟨0,[],rep X (2*(k+1))++[false]++rep X b⟩
def sCost : V → Nat | .a => 4 | .b => 6
def entryTime : V → Nat | .a => 15 | .b => 17
theorem entry (v : V) : run0 (p v) (entryTime v) ⟨0,[],[]⟩ = some (base 1) := by cases v <;> decide +kernel
theorem scan1 (v : V) (L R : List Bool) : run0 (p v) 2 ⟨0,false::L,X++R⟩ = some ⟨0,false::true::true::L,R⟩ := by cases v <;> rfl
theorem scan (v : V) (n : Nat) (L R : List Bool) : run0 (p v) (2*n) ⟨0,false::L,rep X n++R⟩ = some ⟨0,false::(rep [true,true] n++L),R⟩ := by
 induction n generalizing L with
 | zero => rfl
 | succ n ih =>
   have h := join0 (scan1 v L (rep X n++R)) (ih ([true,true]++L))
   simpa only [rep,List.append_assoc,← List.append_assoc (rep [true,true] n) [true,true] L,rep_snoc [true,true] n,show 2+2*n=2*(n+1) by omega] using h
theorem scanStart (v : V) (n : Nat) (R : List Bool) : run0 (p v) (2*(n+1)) ⟨0,[],rep X (n+1)++R⟩ = some ⟨0,false::rep [true,true] (n+1),R⟩ := by
 have h : run0 (p v) 2 ⟨0,[],X++(rep X n++R)⟩ = some ⟨0,false::[true,true],rep X n++R⟩ := by cases v <;> rfl
 have h := join0 h (scan v n [true,true] R)
 simpa only [rep,List.append_assoc,rep_snoc [true,true] n,show 2+2*n=2*(n+1) by omega] using h
theorem rep_pair (P : List Bool) (n : Nat) : rep P (2*n) = rep (P++P) n := by
 induction n with
 | zero => rfl
 | succ n ih => rw [show 2*(n+1)=2*n+1+1 by omega]; simp only [rep,ih,List.append_assoc]
theorem scanEven (v : V) (k : Nat) (R : List Bool) : run0 (p v) (4*(k+1)) ⟨0,[],rep X (2*(k+1))++R⟩ = some ⟨0,false::rep O (k+1),R⟩ := by
 have h := scanStart v (2*k+1) R
 rw [show 2*k+1+1=2*(k+1) by omega,rep_pair [true,true] (k+1)] at h
 rw [show ([true,true] : List Bool) ++ [true,true] = O by rfl] at h
 simpa only [show 2*(2*(k+1))=4*(k+1) by omega] using h
theorem turnInner (v : V) (L R : List Bool) : run0 (p v) 3 ⟨0,false::L,[false,true,false]++R⟩ = some ⟨0,true::true::L,[false,false]++R⟩ := by cases v <;> rfl
theorem turnEnd (v : V) (L : List Bool) : run0 (p v) 11 ⟨0,false::L,[false]⟩ = some ⟨0,O++L,[false]⟩ := by cases v <;> rfl
theorem transfer (v : V) (L R : List Bool) : run0 (p v) (sCost v) ⟨0,O++L,R⟩ = some ⟨0,L,Q++R⟩ := by cases v <;> rfl
theorem finish (v : V) (R : List Bool) : run0 (p v) 3 ⟨0,[true,true],R⟩ = some ⟨0,[],[true,false,true]++R⟩ := by cases v <;> rfl
theorem rot (n : Nat) : rep Y n ++ [false] = false::rep X n := by
 induction n with
 | zero => rfl
 | succ n ih =>
   change false::true::(rep Y n++[false]) = false::true::false::rep X n
   rw [ih]
theorem enter (v : V) (n : Nat) : run0 (p v) 6 (base n) = some (defect 0 n) := by
 unfold base defect
 rw [rep, List.append_assoc,rot]
 cases v <;> rfl
theorem commute (n : Nat) : true::true::rep O n = rep O n++[true,true] := by
 induction n with
 | zero => rfl
 | succ n ih => simp only [rep,O,List.cons_append,List.nil_append]; exact congrArg (fun l => true::true::true::true::l) ih
theorem endPhase (v : V) (k : Nat) : run0 (p v) (4*(k+1)+11+sCost v*(k+2)) (defect k 0) = some (base (2*(k+2)-1)) := by
 have h := scanEven v k [false]
 have h := join0 h (turnEnd v (rep O (k+1)))
 have h2 := sweepL (p v) 0 [] [] O Q (sCost v) (transfer v) (k+2) [] [false]
 simp only [List.nil_append,List.append_nil] at h2
 have h := join0 h h2
 unfold defect base
 rw [show 2*(k+2)-1+1=2*(k+2) by omega,rep_pair Y (k+2)]
 simpa only [rep,List.append_nil,show Y++Y=Q by rfl] using h
theorem innerPhase (v : V) (k b : Nat) : run0 (p v) (4*(k+1)+3+sCost v*(k+1)+3) (defect k (b+1)) = some (defect (k+1) b) := by
 have h := scanEven v k ([false,true,false]++rep X b)
 have h := join0 h (turnInner v (rep O (k+1)) (rep X b))
 rw [commute] at h
 have h2 := sweepL (p v) 0 [] [] O Q (sCost v) (transfer v) (k+1) [true,true] ([false,false]++rep X b)
 simp only [List.nil_append] at h2
 have h := join0 (join0 h h2) (finish v (rep Q (k+1)++([false,false]++rep X b)))
 unfold defect
 rw [← show Y++Y=Q by rfl,← rep_pair Y (k+1)] at h
 have e : [true,false,true]++(rep Y (2*(k+1))++([false,false]++rep X b)) = rep X (2*(k+2))++[false]++rep X b := by
   simp only [List.append_assoc]
   change true::false::(true::(rep Y (2*(k+1))++false::false::rep X b)) = _
   change true::false::true::(rep Y (2*(k+1))++([false]++(false::rep X b))) = _
   rw [← List.append_assoc (rep Y (2*(k+1))) [false] (false::rep X b),rot]
   change X++(X++(rep X (2*(k+1))++false::rep X b)) = _
   rw [show 2*(k+2)=2*(k+1)+1+1 by omega]
   simp only [rep,List.cons_append,List.nil_append,X]
 rw [e] at h
 simpa only [List.append_assoc,rep,show 2*(k+1+1)=2*(k+2) by omega,show ([false] ++ (X ++ rep X b)) = [false,true,false]++rep X b by rfl] using h
theorem defectReturn (v : V) (k b : Nat) : ∃ t n, 0<t ∧ run0 (p v) t (defect k b) = some (base n) := by
 induction b generalizing k with
 | zero => exact ⟨_,_,by omega,endPhase v k⟩
 | succ b ih =>
   obtain ⟨t,n,ht,h⟩ := ih (k+1)
   exact ⟨_,n,by omega,join0 (innerPhase v k b) h⟩
theorem return_gate (v : V) (n : Nat) : ∃ t n', 0<t ∧ run0 (p v) t (base n) = some (base n') := by
 obtain ⟨t,n',ht,h⟩ := defectReturn v 0 n
 exact ⟨_,n',by omega,join0 (enter v n) h⟩
theorem never (v : V) (m : Machine) (hm : compatible (p v) m) : NeverHalts m := by
 have arbitrary : ∀ k : Nat, ∃ t j, k ≤ t ∧ run0 (p v) t ⟨0,[],[]⟩ = some (base j) := by
   intro k
   induction k with
   | zero => exact ⟨entryTime v,1,by omega,entry v⟩
   | succ k ih =>
     obtain ⟨t,j,ht,hr⟩ := ih
     obtain ⟨n,j',hn,h⟩ := return_gate v j
     exact ⟨t+n,j',by omega,join0 hr h⟩
 intro n
 obtain ⟨t,j,ht,hr⟩ := arbitrary n
 have hz : (zrun (p v) t start).map project = some (base j) :=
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
end BB6.Agent23C1ZeroLA.Defect
