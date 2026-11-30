import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55LF0LECarry
open BB6Coverage BB6Coverage.Agent31Pump

inductive Kind where
  | k261 | k266 | k2628

def table261 (s : Slot) : Option (Option Move) :=
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨false,false,4⟩)
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none

def table266 (s : Slot) : Option (Option Move) :=
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨false,false,4⟩)
  | 5,true => some (some ⟨true,false,1⟩)
  | _,_ => none

def table2628 (s : Slot) : Option (Option Move) :=
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,true,1⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨false,false,4⟩)
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none

def table : Kind → PartialMachine
  | .k261 => table261
  | .k266 => table266
  | .k2628 => table2628

/-- Positive-return invariant; carries may change the length of the digit word. -/
theorem never_of_closed (p : PartialMachine) (I : Z0 → Prop)
    (entry : Nat) (a : Z0) (first : run0 p entry ⟨0,[],[]⟩ = some a)
    (initial : I a)
    (closed : ∀ z, I z → ∃ n w, 0 < n ∧ run0 p n z = some w ∧ I w)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ k : Nat, ∃ n z, k ≤ n ∧ run0 p n ⟨0,[],[]⟩ = some z ∧ I z := by
    intro k
    induction k with
    | zero => exact ⟨entry,a,by omega,first,initial⟩
    | succ k ih =>
      obtain ⟨n,z,hn,hz,hI⟩ := ih
      obtain ⟨t,w,ht,hw,hJ⟩ := closed z hI
      exact ⟨n+t,w,by omega,join0 hz hw,hJ⟩
  intro n
  obtain ⟨k,z,hk,hz,_⟩ := arbitrary n
  have H : (BB6Coverage.Agent50Zipper.zrun p k start).map project = some z :=
    (run_project p k start).trans hz
  cases h : BB6Coverage.Agent50Zipper.zrun p k start with
  | none => simp [h] at H
  | some t =>
    have hrun := BB6Coverage.Agent50Zipper.zrun_sound p m hm k start t h
    rw [start_embed,show k=n+(k-n) by omega,run_append] at hrun
    cases he : run m n blank with
    | none => simp [he] at hrun
    | some c => rfl

def ones (n : Nat) := rep [true] n
def zeros (n : Nat) := rep [false] n
def section (n : Nat) (P : List Bool) : Z0 := ⟨3,zeros (n+2) ++ P,[]⟩

theorem dstep (k : Kind) (L R : List Bool) :
    run0 (table k) 1 ⟨3,[false]++L,R⟩ = some ⟨3,L,[true]++R⟩ := by
  cases k <;> rfl

theorem cstep (k : Kind) (L R : List Bool) :
    run0 (table k) 1 ⟨2,[true]++L,[true]++R⟩ =
      some ⟨2,[true]++[false]++L,R⟩ := by cases k <;> rfl

theorem prepare (k : Kind) (n : Nat) (P : List Bool) :
    run0 (table k) (n+2) (section n P) =
      some ⟨3,P,true::true::ones n⟩ := by
  have h := sweepL (table k) 3 [] [] [false] [true] 1
    (by intro L R; simpa only [List.nil_append] using dstep k L R) (n+2) P []
  simpa only [Nat.one_mul,List.nil_append,List.append_nil,section,ones,zeros,rep,List.cons_append] using h

theorem finish (k : Kind) (n : Nat) (P : List Bool) :
    run0 (table k) (n+2) ⟨2,true::P,ones n⟩ = some (section (n+1) P) := by
  have a := sweepR (table k) 2 [true] [] [true] [false] 1
    (by intro L R; simpa only [List.nil_append] using cstep k L R) n P []
  simp only [Nat.one_mul,List.nil_append,List.append_nil,List.cons_append,zeros,ones] at a
  have b : run0 (table k) 2 ⟨2,true::(rep [false] n ++ P),[]⟩ =
      some ⟨3,false::false::false::(rep [false] n ++ P),[]⟩ := by cases k <;> rfl
  have h := join0 a b
  simpa only [section,zeros,rep,List.cons_append,List.nil_append,ones] using h

theorem carryBinary (k : Kind) (hk : k = .k261 ∨ k = .k2628)
    (X R : List Bool) :
    ∃ t Y, run0 (table k) t ⟨1,X,true::R⟩ = some ⟨2,true::Y,R⟩ := by
  induction X generalizing R with
  | nil =>
    exact ⟨1,[true],by rcases hk with rfl|rfl <;> rfl⟩
  | cons b X ih =>
    cases b
    · exact ⟨1,true::X,by rcases hk with rfl|rfl <;> rfl⟩
    · have a : run0 (table k) 1 ⟨1,true::X,true::R⟩ =
          some ⟨1,X,true::true::R⟩ := by rcases hk with rfl|rfl <;> rfl
      obtain ⟨t,Y,h⟩ := ih (true::R)
      have c : run0 (table k) 1 ⟨2,true::Y,true::R⟩ =
          some ⟨2,true::false::Y,R⟩ := by cases k <;> rfl
      exact ⟨1+t+1,false::Y,join0 (join0 a h) c⟩

/-- Radix-four digit code for 266: 000,100,011,111, with empty or 1 sentinel. -/
inductive Digits : List Bool → Prop where
  | nil : Digits []
  | one : Digits [true]
  | d0 {X} : Digits X → Digits (false::false::false::X)
  | d1 {X} : Digits X → Digits (true::false::false::X)
  | d2 {X} : Digits X → Digits (false::true::true::X)
  | d3 {X} : Digits X → Digits (true::true::true::X)

theorem carry266 {X : List Bool} (h : Digits X) (R : List Bool) :
    ∃ t Y, Digits Y ∧
      run0 (table .k266) t ⟨1,X,true::R⟩ = some ⟨2,true::Y,R⟩ := by
  induction h generalizing R with
  | nil => exact ⟨1,[true],Digits.one,rfl⟩
  | one => exact ⟨5,[false,true,true],Digits.d2 Digits.nil,rfl⟩
  | @d0 X h ih => exact ⟨1,true::false::false::X,Digits.d1 h,rfl⟩
  | @d1 X h ih => exact ⟨5,false::true::true::X,Digits.d2 h,rfl⟩
  | @d2 X h ih => exact ⟨1,true::true::true::X,Digits.d3 h,rfl⟩
  | @d3 X h ih =>
    have a : run0 (table .k266) 3 ⟨1,true::true::true::X,true::R⟩ =
      some ⟨1,X,true::true::true::true::R⟩ := by rfl
    obtain ⟨t,Y,hY,b⟩ := ih (true::true::true::R)
    have c : run0 (table .k266) 3 ⟨2,true::Y,true::true::true::R⟩ =
      some ⟨2,true::false::false::false::Y,R⟩ := by rfl
    exact ⟨3+t+3,false::false::false::Y,Digits.d0 hY,join0 (join0 a b) c⟩

inductive Payload : Kind → List Bool → Prop where
  | a261 (X) : Payload .k261 (true::true::false::false::false::false::X)
  | b261 (X) : Payload .k261 (true::true::false::true::true::false::X)
  | a266 {X} : Digits X → Payload .k266 (true::true::false::false::false::X)
  | b266 {X} : Digits X → Payload .k266 (true::true::false::true::true::X)
  | a2628 (X) : Payload .k2628 (true::false::false::false::false::X)
  | b2628 (X) : Payload .k2628 (true::true::false::false::false::X)
  | c2628 (X) : Payload .k2628 (true::true::false::true::true::false::X)

theorem middle {k : Kind} {P : List Bool} (h : Payload k P) (n : Nat) :
    ∃ t j Q, 0 < t ∧ Payload k Q ∧
      run0 (table k) t ⟨3,P,true::true::ones n⟩ =
        some ⟨2,true::Q,ones j⟩ := by
  cases h with
  | a261 X =>
    exact ⟨13,n+1,_,by decide,Payload.b261 X,rfl⟩
  | b261 X =>
    have a : run0 (table .k261) 10
        ⟨3,true::true::false::true::true::false::X,true::true::ones n⟩ =
      some ⟨1,X,true::true::true::false::true::false::true::true::ones n⟩ := by rfl
    obtain ⟨t,Y,b⟩ := carryBinary .k261 (Or.inl rfl) X
      (true::true::false::true::false::true::true::ones n)
    have c : run0 (table .k261) 8
        ⟨2,true::Y,true::true::false::true::false::true::true::ones n⟩ =
      some ⟨2,true::true::true::false::false::false::false::Y,ones (n+1)⟩ := by rfl
    exact ⟨10+t+8,n+1,_,by omega,Payload.a261 Y,join0 (join0 a b) c⟩
  | @a266 X h =>
    exact ⟨13,n+1,_,by decide,Payload.b266 h,rfl⟩
  | @b266 X h =>
    have a : run0 (table .k266) 7
        ⟨3,true::true::false::true::true::X,true::true::ones n⟩ =
      some ⟨1,X,true::true::false::true::false::true::true::ones n⟩ := by rfl
    obtain ⟨t,Y,hY,b⟩ := carry266 h (true::false::true::false::true::true::ones n)
    have c : run0 (table .k266) 7
        ⟨2,true::Y,true::false::true::false::true::true::ones n⟩ =
      some ⟨2,true::true::true::false::false::false::Y,ones (n+1)⟩ := by rfl
    exact ⟨7+t+7,n+1,_,by omega,Payload.a266 hY,join0 (join0 a b) c⟩
  | a2628 X =>
    exact ⟨5,n+1,_,by decide,Payload.b2628 X,rfl⟩
  | b2628 X =>
    exact ⟨14,n,_,by decide,Payload.c2628 X,rfl⟩
  | c2628 X =>
    have a : run0 (table .k2628) 10
        ⟨3,true::true::false::true::true::false::X,true::true::ones n⟩ =
      some ⟨1,X,true::true::true::false::true::false::true::true::ones n⟩ := by rfl
    obtain ⟨t,Y,b⟩ := carryBinary .k2628 (Or.inr rfl) X
      (true::true::false::true::false::true::true::ones n)
    have c : run0 (table .k2628) 9
        ⟨2,true::Y,true::true::false::true::false::true::true::ones n⟩ =
      some ⟨2,true::true::false::false::false::false::Y,ones (n+2)⟩ := by rfl
    exact ⟨10+t+9,n+2,_,by omega,Payload.a2628 Y,join0 (join0 a b) c⟩

def Inv (k : Kind) (z : Z0) : Prop :=
  ∃ n P, Payload k P ∧ z = section n P

theorem closed (k : Kind) (z : Z0) (h : Inv k z) :
    ∃ t w, 0 < t ∧ run0 (table k) t z = some w ∧ Inv k w := by
  obtain ⟨n,P,hP,rfl⟩ := h
  obtain ⟨t,j,Q,ht,hQ,b⟩ := middle hP n
  have a := prepare k n P
  have c := finish k j Q
  exact ⟨n+2+t+(j+2),section (j+1) Q,by omega,join0 (join0 a b) c,⟨j+1,Q,hQ,rfl⟩⟩

theorem never (k : Kind) (m : Machine) (hm : compatible (table k) m) :
    NeverHalts m := by
  cases k
  | k261 =>
    exact never_of_closed (table .k261) (Inv .k261) 49
      (section 4 [true,true,false,false,false,false,true]) (by rfl)
      ⟨4,_,Payload.a261 [true],rfl⟩ (closed .k261) m hm
  | k266 =>
    exact never_of_closed (table .k266) (Inv .k266) 21
      (section 2 [true,true,false,true,true]) (by rfl)
      ⟨2,_,Payload.b266 Digits.nil,rfl⟩ (closed .k266) m hm
  | k2628 =>
    exact never_of_closed (table .k2628) (Inv .k2628) 49
      (section 4 [true,false,false,false,false,true]) (by rfl)
      ⟨4,_,Payload.a2628 [true],rfl⟩ (closed .k2628) m hm

#print axioms never
#print axioms closed
#print axioms carryBinary
#print axioms carry266
end BB6.Agent9Raw55LF0LECarry
