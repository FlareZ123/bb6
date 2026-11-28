import Raw48CounterCore

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50Raw48Marker
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw48Counter

/-- The two marker machines differ in E1 and F0 only. F1 is unassigned. -/
def table (v : Bool) (f : Move) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,2⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨v,false,5⟩)
  | 5,false => some (some f)
  | _,_ => none

abbrev T36 := table false ⟨false,false,0⟩
abbrev T45 := table true ⟨true,false,4⟩
def X : List Bool := [false,true]
def Y : List Bool := [true,false]
def O : List Bool := [true,true]
def e (r : List Bool) : Z0 := ⟨4,[],r⟩
def P (x : Nat) : Z0 := e (X++rep X x++[false])

theorem rep_add (a b : Nat) (B : List Bool) : rep B (a+b) = rep B a ++ rep B b := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [show a+1+b=(a+b)+1 by omega]; simp only [rep,ih,List.append_assoc]

theorem shift (x : Nat) (R : List Bool) :
    [false]++(rep Y x++R) = rep X x++([false]++R) := by
  simpa only [X,Y,List.append_assoc,List.cons_append,List.nil_append] using congrArg (fun L : List Bool => L++R) (rotate false [true] x)

theorem shift1 (x : Nat) (R : List Bool) :
    [true]++(rep O x++R) = rep O x++([true]++R) := by
  simpa only [O,List.append_assoc,List.cons_append,List.nil_append] using congrArg (fun L : List Bool => L++R) (rotate true [true] x)

/-- The common forward sweep of the alternating prefix. R can contain any markers. -/
theorem prelude (v : Bool) (f : Move) (x : Nat) (R : List Bool) :
    run0 (table v f) (2+2*x) (e (X++rep X x++R)) =
      some ⟨1,[true]++rep Y x++[true],X++R⟩ := by
  have h0 : run0 (table v f) 2 (e (X++rep X x++R)) =
      some ⟨1,[true,true],X++rep X x++R⟩ := by rfl
  have h1 : run0 (table v f) (2*x) ⟨1,[true,true],X++rep X x++R⟩ =
      some ⟨1,[true]++rep Y x++[true],X++R⟩ := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      sweepR (table v f) 1 [true] X X Y 2 (by intro L R; rfl) x [true] R
  exact join0 h0 h1

/-- Return left across the alternating prefix. The marker and tail are arbitrary. -/
theorem returnLeft (v : Bool) (f : Move) (x : Nat) (R : List Bool) :
    run0 (table v f) (2*x+1) ⟨0,rep Y x++[true],R⟩ =
      some (e (rep X x++[false]++R)) := by
  have h0 : run0 (table v f) (2*x) ⟨0,rep Y x++[true],R⟩ =
      some ⟨0,[true],rep Y x++R⟩ := by
    simpa only [List.nil_append] using
      sweepL (table v f) 0 [] [] Y Y 2 (by intro L R; rfl) x [true] R
  have h1 : run0 (table v f) 1 ⟨0,[true],rep Y x++R⟩ =
      some (e ([false]++rep Y x++R)) := by rfl
  rw [List.append_assoc,shift] at h1
  simpa only [List.append_assoc] using join0 h0 h1

namespace M36

def T : List Bool := [false,false,false,false,true,false,true,false]
def U : List Bool := [false,false,false,true,false,true,false]
def M (x y : Nat) : Z0 := e (rep X x++T++rep Y y)
def Good (z : Z0) : Prop := (∃ x, z=P x) ∨ ∃ x y, z=M x y

theorem plainToMarker (x : Nat) : run0 T36 (26+4*x) (P x) = some (M x 0) := by
  have h0 := prelude false ⟨false,false,0⟩ x [false]
  have h1 : run0 T36 23 ⟨1,[true]++rep Y x++[true],X++[false]⟩ =
      some ⟨0,rep Y x++[true],U⟩ := by rfl
  have h := join0 (join0 h0 h1) (returnLeft false ⟨false,false,0⟩ x U)
  rw [show (2+2*x)+23+(2*x+1)=26+4*x by omega] at h
  simpa only [P,M,rep,List.append_assoc,List.append_nil,T,U,List.cons_append,List.nil_append] using h

theorem markerMove (x y : Nat) : run0 T36 (26+4*x) (M (x+1) y) = some (M x (y+2)) := by
  have h0 := prelude false ⟨false,false,0⟩ x (T++rep Y y)
  have h1 : run0 T36 23 ⟨1,[true]++rep Y x++[true],X++(T++rep Y y)⟩ =
      some ⟨0,rep Y x++[true],U++Y++Y++rep Y y⟩ := by rfl
  have h := join0 (join0 h0 h1) (returnLeft false ⟨false,false,0⟩ x (U++Y++Y++rep Y y))
  rw [show (2+2*x)+23+(2*x+1)=26+4*x by omega] at h
  have he : [false]++(U++Y++Y++rep Y y) = T++rep Y (y+2) := by
    rw [Nat.add_comm y 2,rep_add]
    rfl
  rw [show rep X x++[false]++(U++Y++Y++rep Y y) = rep X x++(T++rep Y (y+2)) by rw [List.append_assoc,he]] at h
  simpa only [M,rep,List.append_assoc] using h

theorem markerReset (y : Nat) : run0 T36 41 (M 0 y) = some (P (y+5)) := by
  have h : run0 T36 41 (M 0 y) = some (e (rep X 6++([false]++rep Y y))) := by rfl
  have hs : [false]++rep Y y = rep X y++[false] := by
    simpa only [List.append_nil] using shift y []
  rw [hs,← List.append_assoc,← rep_add] at h
  rw [show 6+y=(y+5)+1 by omega,rep] at h
  simpa only [P,List.append_assoc] using h

theorem progress (z : Z0) (hz : Good z) : ∃ n z', 0<n ∧ run0 T36 n z=some z' ∧ Good z' := by
  rcases hz with ⟨x,rfl⟩ | ⟨x,y,rfl⟩
  · exact ⟨_,_,by omega,plainToMarker x,Or.inr ⟨x,0,rfl⟩⟩
  · cases x with
    | zero => exact ⟨_,_,by decide,markerReset y,Or.inl ⟨y+5,rfl⟩⟩
    | succ x => exact ⟨_,_,by omega,markerMove x y,Or.inr ⟨x,y+2,rfl⟩⟩

theorem entry : run0 T36 18 ⟨0,[],[]⟩ = some (P 1) := by rfl
theorem never (m : Machine) (hm : compatible T36 m) : NeverHalts m :=
  never_of_progress T36 Good ⟨18,_,entry,Or.inl ⟨1,rfl⟩⟩ progress m hm
#print axioms never
end M36

namespace M45

def S : List Bool := [true,false,true,false,true,false]
def M (x y : Nat) : Z0 := e (X++rep X x++[false]++rep O y++S)
def Good (z : Z0) : Prop := (∃ x, z=P x) ∨ ∃ x y, z=M x y

theorem plainToMarker (x : Nat) : run0 T45 (33+4*x) (P x) = some (M 0 (x+1)) := by
  have h0 := prelude true ⟨true,false,4⟩ x [false]
  have h1 : run0 T45 21 ⟨1,[true]++rep Y x++[true],X++[false]⟩ =
      some ⟨4,Y++rep Y x++[true],[false,true,false,true,false]⟩ := by rfl
  have h2 : run0 T45 (2*x) ⟨4,Y++rep Y x++[true],[false,true,false,true,false]⟩ =
      some ⟨4,Y++[true],rep O x++[false,true,false,true,false]⟩ := by
    simpa only [List.nil_append] using
      sweepL T45 4 Y [] Y O 2 (by intro L R; rfl) x [true] [false,true,false,true,false]
  have h3 : run0 T45 10 ⟨4,Y++[true],rep O x++[false,true,false,true,false]⟩ =
      some (e ([false,true,false,true,true]++[true]++rep O x++[false,true,false,true,false])) := by rfl
  have he : [false,true,false,true,true]++[true]++rep O x++[false,true,false,true,false] =
      X++[false]++rep O (x+1)++S := by
    simp only [List.append_assoc]
    rw [shift1]
    rfl
  rw [he] at h3
  have h := join0 (join0 (join0 h0 h1) h2) h3
  rw [show ((2+2*x)+21)+2*x+10=33+4*x by omega] at h
  simpa only [P,M,rep,List.append_assoc,List.nil_append] using h

theorem markerMove (x y : Nat) : run0 T45 (14+4*x) (M x (y+1)) = some (M (x+2) y) := by
  have h0 := prelude true ⟨true,false,4⟩ x ([false]++O++rep O y++S)
  have h1 : run0 T45 5 ⟨1,[true]++rep Y x++[true],X++([false]++O++rep O y++S)⟩ =
      some ⟨0,rep Y 3++rep Y x++[true],rep O y++S⟩ := by rfl
  have h2 : run0 T45 (2*x) ⟨0,rep Y 3++rep Y x++[true],rep O y++S⟩ =
      some ⟨0,rep Y 3++[true],rep Y x++(rep O y++S)⟩ := by
    simpa only [List.nil_append] using
      sweepL T45 0 (rep Y 3) [] Y Y 2 (by intro L R; rfl) x [true] (rep O y++S)
  have h3 : run0 T45 7 ⟨0,rep Y 3++[true],rep Y x++(rep O y++S)⟩ =
      some (e (rep X 3++[false]++rep Y x++(rep O y++S))) := by rfl
  have he : rep X 3++[false]++rep Y x++(rep O y++S) = X++rep X (x+2)++[false]++rep O y++S := by
    simp only [List.append_assoc]
    rw [shift]
    rw [Nat.add_comm x 2,rep_add]
    rfl
  rw [he] at h3
  have h := join0 (join0 (join0 h0 h1) h2) h3
  rw [show ((2+2*x)+5)+2*x+7=14+4*x by omega] at h
  simpa only [M,rep,List.append_assoc] using h

theorem markerZero (x : Nat) : M x 0 = P (x+3) := by
  unfold M P
  rw [rep_add x 3 X]
  simp only [rep,List.append_assoc,List.nil_append]
  rfl

theorem progress (z : Z0) (hz : Good z) : ∃ n z', 0<n ∧ run0 T45 n z=some z' ∧ Good z' := by
  rcases hz with ⟨x,rfl⟩ | ⟨x,y,rfl⟩
  · exact ⟨_,_,by omega,plainToMarker x,Or.inr ⟨0,x+1,rfl⟩⟩
  · cases y with
    | zero => rw [markerZero]; exact ⟨_,_,by omega,plainToMarker (x+3),Or.inr ⟨0,x+4,rfl⟩⟩
    | succ y => exact ⟨_,_,by omega,markerMove x y,Or.inr ⟨x+2,y,rfl⟩⟩

theorem entry : run0 T45 18 ⟨0,[],[]⟩ = some (P 1) := by rfl
theorem never (m : Machine) (hm : compatible T45 m) : NeverHalts m :=
  never_of_progress T45 Good ⟨18,_,entry,Or.inl ⟨1,rfl⟩⟩ progress m hm
#print axioms never
end M45
end BB6.Agent50Raw48Marker
