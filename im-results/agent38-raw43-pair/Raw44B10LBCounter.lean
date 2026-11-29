import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent38Raw44B10LBCounter
open BB6Coverage BB6Coverage.Agent31Pump

/-- Flag false selects leaf 61, true selects leaf 184. -/
def table (b : Bool) : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => some (some ⟨!b,true,if b then 5 else 4⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨false,false,1⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true => some (some ⟨false,true,if b then 4 else 0⟩)
  | 3, false => some (some ⟨true,false,3⟩)
  | 3, true => some (some ⟨true,false,1⟩)
  | 4, true => some (some ⟨b,true,if b then 0 else 5⟩)
  | 5, false => some (some ⟨true,false,0⟩)
  | 5, true => some (some ⟨false,true,if b then 4 else 0⟩)
  | _, _ => none
abbrev T : List Bool := [true,true,true]
abbrev U : List Bool := [false,false,true]
abbrev V : List Bool := [false,true,true]
def phase (b : Bool) : Fin 6 := if b then 4 else 0
def digit (b : Bool) : List Bool := if b then V else U
def enc : List Bool → List Bool
  | [] => []
  | x::xs => digit x ++ enc xs
def tail (s : Bool) : List Bool := if s then [false,true] else []
def counter (ds : List Bool) (s : Bool) : Z0 := ⟨5,U++enc ds++tail s,[]⟩
def front (k : Nat) (s : Bool) : Z0 := ⟨1,[],(if s then [false] else [])++rep T (k+1)++[false]⟩
def carry (k : Nat) (ds : List Bool) (s : Bool) : Z0 := ⟨1,enc ds++tail s,[false,false]++rep T k++[false]⟩
inductive Inv : Z0 → Prop
  | count (ds : List Bool) (s : Bool) : Inv (counter ds s)
  | edge (k : Nat) (s : Bool) : Inv (front k s)

theorem enc_append (a b : List Bool) : enc (a++b)=enc a++enc b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [enc,ih,List.append_assoc]
theorem enc_zeros (k : Nat) : enc (List.replicate k false) = rep U k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,enc,digit,rep,ih]

theorem oneComm (k : Nat) : [true] ++ rep T k = rep T k ++ [true] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rep,List.append_assoc]
    change T ++ ([true] ++ rep T k) = T ++ (rep T k ++ [true])
    rw [ih]

theorem word (k : Nat) : rep T (k+1) ++ [false] = [true,true] ++ rep T k ++ [true,false] := by
  simp only [rep,List.append_assoc]
  change [true,true] ++ ([true] ++ (rep T k ++ [false])) = _
  rw [← List.append_assoc [true] (rep T k) [false],oneComm]
  simp only [List.append_assoc]
  rfl

theorem init (b : Bool) : run0 (table b) 14 ⟨0,[],[]⟩ = some (counter [true] false) := by cases b <;> decide

theorem startCount (b : Bool) (L : List Bool) : run0 (table b) 5 ⟨5,U++L,[]⟩ = some ⟨1,L,[false,false,false]⟩ := by cases b <;> rfl

theorem carryOne (b : Bool) (L R : List Bool) : run0 (table b) 7 ⟨1,V++L,[false,false]++R⟩ = some ⟨1,L,[false,false]++T++R⟩ := by cases b <;> rfl

theorem carryZero (b : Bool) (L R : List Bool) : run0 (table b) 5 ⟨1,U++L,[false,false]++R⟩ = some ⟨1,[false,true]++L,T++R⟩ := by cases b <;> rfl

theorem enterPhase (b : Bool) (L R : List Bool) : run0 (table b) 2 ⟨1,[false,true]++L,[true,true]++R⟩ = some ⟨phase b,[true,false,true,true]++L,R⟩ := by cases b <;> rfl

theorem phaseOne (b : Bool) (L R : List Bool) : run0 (table b) 3 ⟨phase b,[true]++L,T++R⟩ = some ⟨phase b,[true]++U++L,R⟩ := by cases b <;> rfl

theorem phaseFinish (b : Bool) (L : List Bool) : run0 (table b) 2 ⟨phase b,[true]++L,[true,false]⟩ = some ⟨5,U++L,[]⟩ := by cases b <;> rfl

theorem overflow0 (b : Bool) (R : List Bool) : run0 (table b) 5 ⟨1,[],[false,false]++R⟩ = some ⟨1,[],T++R⟩ := by cases b <;> rfl

theorem overflow1 (b : Bool) (R : List Bool) : run0 (table b) 6 ⟨1,[false,true],[false,false]++R⟩ = some ⟨1,[],[false]++T++R⟩ := by cases b <;> rfl

theorem front0 (b : Bool) (R : List Bool) : run0 (table b) 2 ⟨1,[],[true,true]++R⟩ = some ⟨phase b,[true,false,true],R⟩ := by cases b <;> rfl

theorem front1 (b : Bool) (R : List Bool) : run0 (table b) 5 ⟨1,[],[false,true,true]++R⟩ = some ⟨phase b,[true,false,true,true],R⟩ := by cases b <;> rfl

/-- The rightward phase turns triples of ones into zero digits and then returns to F. -/
theorem phaseRun (b : Bool) (k : Nat) (L : List Bool) :
    run0 (table b) (3*k+2) ⟨phase b,[true]++L,rep T k++[true,false]⟩ = some ⟨5,U++rep U k++L,[]⟩ := by
  have h := sweepR (table b) (phase b) [true] [] T U 3 (phaseOne b) k L [true,false]
  have h2 := phaseFinish b (rep U k++L)
  simp only [List.nil_append,List.append_assoc] at h h2 ⊢
  exact join0 h h2

theorem zeroExit (b : Bool) (k : Nat) (ds : List Bool) (s : Bool) :
    run0 (table b) (3*k+9) (carry k (false::ds) s) = some (counter (List.replicate k false ++ true::ds) s) := by
  let L := enc ds++tail s
  have h1 := carryZero b L (rep T k++[false])
  have h2 := enterPhase b L (rep T k++[true,false])
  have h3 := phaseRun b k (V++L)
  simp only [List.append_assoc] at h1 h2 h3
  have hw := word k
  simp only [rep,List.append_assoc] at hw
  rw [hw] at h1
  have H := join0 (join0 h1 h2) h3
  unfold carry counter
  simp only [enc_append,enc_zeros,enc,digit,if_true,if_false,Bool.false_eq_true,List.append_assoc]
  rw [show 3*k+9=5+2+(3*k+2) by omega]
  exact H

theorem oneCarry (b : Bool) (k : Nat) (ds : List Bool) (s : Bool) :
    run0 (table b) 7 (carry k (true::ds) s) = some (carry (k+1) ds s) := by
  have h := carryOne b (enc ds++tail s) (rep T k++[false])
  simpa only [carry,enc,digit,if_true,rep,List.append_assoc] using h

theorem overflow (b : Bool) (k : Nat) (s : Bool) :
    run0 (table b) (if s then 6 else 5) (carry k [] s) = some (front k s) := by
  cases s
  · have h := overflow0 b (rep T k++[false])
    simpa only [carry,front,enc,tail,if_false,Bool.false_eq_true,List.nil_append,rep,List.append_assoc] using h
  · have h := overflow1 b (rep T k++[false])
    simpa only [carry,front,enc,tail,if_true,List.nil_append,rep,List.append_assoc] using h

theorem carryExit (b : Bool) (ds : List Bool) (k : Nat) (s : Bool) :
    ∃ t z, 0<t ∧ run0 (table b) t (carry k ds s)=some z ∧ Inv z := by
  induction ds generalizing k with
  | nil =>
    exact ⟨if s then 6 else 5,front k s,by cases s <;> decide,overflow b k s,Inv.edge k s⟩
  | cons x xs ih =>
    cases x
    · exact ⟨3*k+9,counter (List.replicate k false++true::xs) s,by omega,zeroExit b k xs s,Inv.count _ _⟩
    · obtain ⟨t,z,ht,hr,hz⟩ := ih (k+1)
      exact ⟨7+t,z,by omega,join0 (oneCarry b k xs s) hr,hz⟩

theorem edgeExit (b : Bool) (k : Nat) (s : Bool) :
    ∃ t z, 0<t ∧ run0 (table b) t (front k s)=some z ∧ Inv z := by
  cases s
  · have h1 := front0 b (rep T k++[true,false])
    have h2 := phaseRun b k [false,true]
    simp only [List.append_assoc] at h1 h2
    refine ⟨2+(3*k+2),counter (List.replicate k false) true,by omega,?_,Inv.count _ _⟩
    unfold front counter
    simp only [enc_zeros,tail,if_false,if_true,Bool.false_eq_true,List.nil_append,word,List.append_assoc]
    exact join0 h1 h2
  · have h1 := front1 b (rep T k++[true,false])
    have h2 := phaseRun b k V
    simp only [List.append_assoc] at h1 h2
    refine ⟨5+(3*k+2),counter (List.replicate k false++[true]) false,by omega,?_,Inv.count _ _⟩
    unfold front counter
    simp only [enc_append,enc_zeros,enc,digit,tail,if_true,if_false,Bool.false_eq_true,List.append_nil,List.nil_append,word,List.append_assoc]
    exact join0 h1 h2

theorem advance (b : Bool) (z : Z0) (hz : Inv z) : ∃ t z',0<t ∧ run0 (table b) t z=some z' ∧ Inv z' := by
  cases hz with
  | count ds s =>
    have h := startCount b (enc ds++tail s)
    have h0 : run0 (table b) 5 (counter ds s)=some (carry 0 ds s) := by simpa [counter,carry,rep,List.append_assoc] using h
    obtain ⟨t,z',ht,hr,hi⟩ := carryExit b ds 0 s
    exact ⟨5+t,z',by omega,join0 h0 hr,hi⟩
  | edge k s => exact edgeExit b k s

theorem never (b : Bool) (m : Machine) (hm : compatible (table b) m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t z, k≤t ∧ run0 (table b) t ⟨0,[],[]⟩=some z ∧ Inv z := by
    intro k
    induction k with
    | zero => exact ⟨14,counter [true] false,by omega,init b,Inv.count _ _⟩
    | succ k ih =>
      obtain ⟨t,z,ht,hr,hi⟩ := ih
      obtain ⟨u,z',hu,hs,hj⟩ := advance b z hi
      exact ⟨t+u,z',by omega,join0 hr hs,hj⟩
  intro n
  obtain ⟨t,z,ht,hr,_⟩ := arbitrary n
  open BB6Coverage.Agent50Zipper in
  have hz : (zrun (table b) t start).map project=some z := (run_project (table b) t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun (table b) t start with
  | none => simp [h] at hz
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound (table b) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms never
end BB6.Agent38Raw44B10LBCounter
