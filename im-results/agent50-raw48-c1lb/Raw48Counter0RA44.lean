import Raw48Counter0RA36_45
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50Raw48Marker.M44
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw48Counter BB6.Agent50Raw48Marker
abbrev T44 := table true ⟨true,false,0⟩
def Z : List Bool := [false,false,true]
def I : List Bool := [true,false,true]
def S : List Bool := [false,true,false]
def K : List Bool := [false,true,true]
def B (x : Nat) (R : List Bool) : Z0 := ⟨1,[true]++rep Y x++[true],X++R⟩
def D (x : Nat) (R : List Bool) : Z0 := e (X++rep X x++R)
def C (x k : Nat) (R : List Bool) : Z0 := ⟨2,[true,true,true]++rep K k++S++rep Y x++[true],R⟩
def E (x k : Nat) (R : List Bool) : Z0 := ⟨4,[true]++rep K k++S++rep Y x++[true],X++R⟩
inductive Digits : List Bool → Prop
  | stop : Digits S
  | zero {R} : Digits R → Digits (Z++R)
  | one {R} : Digits R → Digits (I++R)

theorem ones (k : Nat) {R : List Bool} (h : Digits R) : Digits (rep I k++R) := by
  induction k with
  | zero => exact h
  | succ k ih => simpa only [rep,List.append_assoc] using Digits.one ih

/-- Carry passes a zero digit, changing its encoding to a saved one. -/
theorem carryZero (x k : Nat) (R : List Bool) : run0 T44 3 (C x k (Z++R)) = some (C x (k+1) R) := by rfl

theorem carryStart (x : Nat) (R : List Bool) : run0 T44 5 (B x (Z++R)) = some (C x 0 R) := by rfl

theorem carryOne (x k : Nat) (R : List Bool) : run0 T44 4 (C x k (I++R)) = some (E x k (Z++R)) := by rfl

theorem carryEnd (x k : Nat) : run0 T44 21 (C x k S) = some (E x (k+1) S) := by rfl

theorem returnDigit (x k : Nat) (R : List Bool) : run0 T44 (3*k) (E x k R) = some (E x 0 (rep I k++R)) := by
  simpa only [E,rep,List.append_assoc,List.nil_append] using sweepL T44 4 [true] X K I 3 (by intro L R; rfl) k (S++rep Y x++[true]) R

theorem returnPrefix (x : Nat) (R : List Bool) : run0 T44 (5+2*x) (E x 0 R) = some (D (x+1) (I++R)) := by
  have h0 : run0 T44 4 (E x 0 R) = some ⟨0,rep Y x++[true],[true,false,true,true,false,true]++R⟩ := by rfl
  have h := join0 h0 (returnLeft true ⟨true,false,0⟩ x ([true,false,true,true,false,true]++R))
  rw [show 4+(2*x+1)=5+2*x by omega] at h
  have he : rep X x++[false]++([true,false,true,true,false,true]++R) = X++rep X (x+1)++(I++R) := by
    have hx : rep X x ++ rep X 2 = X ++ rep X (x+1) := by
      rw [← rep_add,show x+2=(x+1)+1 by omega,rep]
    simpa only [rep,X,I,Z,List.append_assoc,List.cons_append,List.nil_append] using congrArg (fun L : List Bool => L ++ (I++R)) hx
  rw [he] at h
  exact h

theorem returnAll (x k : Nat) (R : List Bool) (hR : Digits R) : ∃ t R', 0<t ∧ run0 T44 t (E x k R) = some (D (x+1) R') ∧ Digits R' := by
  exact ⟨3*k+(5+2*x),I++rep I k++R,by omega,by simpa only [List.append_assoc] using join0 (returnDigit x k R) (returnPrefix x (rep I k++R)),Digits.one (ones k hR)⟩

theorem carry (x k : Nat) (R : List Bool) (hR : Digits R) : ∃ t R', 0<t ∧ run0 T44 t (C x k R) = some (D (x+1) R') ∧ Digits R' := by
  induction hR generalizing k with
  | stop =>
    obtain ⟨t,R',ht,h,hR'⟩ := returnAll x (k+1) S Digits.stop
    exact ⟨21+t,R',by omega,join0 (carryEnd x k) h,hR'⟩
  | @zero R hR ih =>
    obtain ⟨t,R',ht,h,hR'⟩ := ih (k+1)
    exact ⟨3+t,R',by omega,join0 (carryZero x k R) h,hR'⟩
  | @one R hR _ =>
    obtain ⟨t,R',ht,h,hR'⟩ := returnAll x k (Z++R) (Digits.zero hR)
    exact ⟨4+t,R',by omega,join0 (carryOne x k R) h,hR'⟩

theorem digitOne (x : Nat) (R : List Bool) : run0 T44 (8+2*x) (B x (I++R)) = some (D (x+1) (Z++R)) := by
  have h0 : run0 T44 7 (B x (I++R)) = some ⟨0,rep Y x++[true],[true,false,true,false,false,true]++R⟩ := by rfl
  have h := join0 h0 (returnLeft true ⟨true,false,0⟩ x ([true,false,true,false,false,true]++R))
  rw [show 7+(2*x+1)=8+2*x by omega] at h
  have he : rep X x++[false]++([true,false,true,false,false,true]++R) = X++rep X (x+1)++(Z++R) := by
    have hx : rep X x ++ rep X 2 = X ++ rep X (x+1) := by
      rw [← rep_add,show x+2=(x+1)+1 by omega,rep]
    simpa only [rep,X,I,Z,List.append_assoc,List.cons_append,List.nil_append] using congrArg (fun L : List Bool => L ++ (Z++R)) hx
  rw [he] at h
  exact h

theorem digitEnd (x : Nat) : run0 T44 23 (B x S) = some (E x 0 S) := by rfl

theorem digitProgress (x : Nat) (R : List Bool) (hR : Digits R) : ∃ t R', 0<t ∧ run0 T44 t (D x R) = some (D (x+1) R') ∧ Digits R' := by
  have h0 := prelude true ⟨true,false,0⟩ x R
  cases hR with
  | stop =>
    obtain ⟨t,R',ht,h,hR'⟩ := returnAll x 0 S Digits.stop
    exact ⟨2+2*x+23+t,R',by omega,join0 (join0 h0 (digitEnd x)) h,hR'⟩
  | @zero R hR =>
    obtain ⟨t,R',ht,h,hR'⟩ := carry x 0 R hR
    exact ⟨2+2*x+5+t,R',by omega,join0 (join0 h0 (carryStart x R)) h,hR'⟩
  | @one R hR => exact ⟨2+2*x+(8+2*x),Z++R,by omega,join0 h0 (digitOne x R),Digits.zero hR⟩

def Good (z : Z0) : Prop := ∃ x R, Digits R ∧ z=D x R

theorem entry : run0 T44 48 ⟨0,[],[]⟩ = some (D 1 (I++S)) := by rfl

theorem progress (z : Z0) (hz : Good z) : ∃ n z', 0<n ∧ run0 T44 n z=some z' ∧ Good z' := by
  obtain ⟨x,R,hR,rfl⟩ := hz
  obtain ⟨t,R',ht,h,hR'⟩ := digitProgress x R hR
  exact ⟨t,_,ht,h,⟨x+1,R',hR',rfl⟩⟩

theorem never (m : Machine) (hm : compatible T44 m) : NeverHalts m :=
  never_of_progress T44 Good ⟨48,_,entry,⟨1,I++S,Digits.one Digits.stop,rfl⟩⟩ progress m hm
#print axioms never
end BB6.Agent50Raw48Marker.M44
