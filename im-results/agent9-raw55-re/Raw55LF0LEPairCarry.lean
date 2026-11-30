import Raw55LF0LECarry
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55LF0LEPairCarry
open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent9Raw55LF0LECarry (never_of_closed ones zeros section)

def table (right : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,right,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨false,false,4⟩)
  | _,_ => none

def pair0 : List Bool := [true,false,false,true,false,false]
def pair1 : List Bool := [true,false,true,true,false,false]
def end1 : List Bool := [true,false,true]
def end01 : List Bool := [true,false,false,true,false,true]
def end11 : List Bool := [true,false,true,true,false,true]
def wave : List Bool := [false,true,false,true,false,true]

/-- Encoded little-endian pair digits 00 or 10, with a terminal 1, 01 or 11.
No unrestricted sequence of triple symbols is admitted: in particular
the unsafe internal adjacency of two 101 triples is excluded. -/
inductive Word : List Bool → Prop where
  | e1 : Word end1
  | e01 : Word end01
  | e11 : Word end11
  | d0 {X} : Word X → Word (pair0++X)
  | d1 {X} : Word X → Word (pair1++X)

def out (c : Bool) (P R : List Bool) : Z0 :=
  if c then ⟨2,true::P,R⟩ else ⟨3,P,R⟩

/-- Both exit phases can unwind one saved alternating block. -/
theorem recycle (right c : Bool) {P : List Bool} (h : Word P) (R : List Bool) :
    run0 (table right) 8 (out c P (wave++R)) =
      some (out c (pair0++P) R) := by
  cases c <;> cases h <;> cases right <;> rfl

def lowCost (right : Bool) := if right then 7 else 5
def passCost (right : Bool) := if right then 10 else 6
def end1Cost (right : Bool) := if right then 13 else 9
def end11Cost (right : Bool) := if right then 23 else 19

/-- Carry traverses a finite encoded word, then unwinds all previous pair-one
blocks into pair-zero blocks. The two possible exit phases are essential:
a terminal 1 returns D, whereas the other terminal cases return C. -/
theorem carry (right : Bool) {P : List Bool} (h : Word P) (R : List Bool) :
    ∃ t Q c, Word Q ∧ run0 (table right) t ⟨0,P,true::R⟩ =
      some (out c Q R) := by
  induction h generalizing R with
  | e1 =>
    exact ⟨end1Cost right,end01,false,Word.e01,by cases right <;> rfl⟩
  | e01 =>
    exact ⟨lowCost right,end11,true,Word.e11,by cases right <;> rfl⟩
  | e11 =>
    exact ⟨end11Cost right,pair0++end1,true,Word.d0 Word.e1,by cases right <;> rfl⟩
  | @d0 X h ih =>
    exact ⟨lowCost right,pair1++X,true,Word.d1 h,by cases right <;> rfl⟩
  | @d1 X h ih =>
    have a : run0 (table right) (passCost right) ⟨0,pair1++X,true::R⟩ =
        some ⟨0,X,true::(wave++R)⟩ := by cases right <;> rfl
    obtain ⟨t,Q,c,hQ,b⟩ := ih (wave++R)
    have e := recycle right c hQ R
    exact ⟨passCost right+t+8,pair0++Q,c,Word.d0 hQ,join0 (join0 a b) e⟩

theorem prepare (right : Bool) (n : Nat) (P : List Bool) :
    run0 (table right) (n+2) (section n P) =
      some ⟨3,P,true::true::ones n⟩ := by
  have h := sweepL (table right) 3 [] [] [false] [true] 1
    (by intro L R; cases right <;> rfl) (n+2) P []
  simpa only [Nat.one_mul,List.nil_append,List.append_nil,section,ones,zeros,rep,List.cons_append] using h

theorem finish (right : Bool) (n : Nat) (P : List Bool) :
    run0 (table right) (n+2) ⟨2,true::P,ones n⟩ = some (section (n+1) P) := by
  have a := sweepR (table right) 2 [true] [] [true] [false] 1
    (by intro L R; cases right <;> rfl) n P []
  simp only [Nat.one_mul,List.nil_append,List.append_nil,List.cons_append,zeros,ones] at a
  have b : run0 (table right) 2 ⟨2,true::(rep [false] n ++ P),[]⟩ =
      some ⟨3,false::false::false::(rep [false] n ++ P),[]⟩ := by cases right <;> rfl
  have h := join0 a b
  simpa only [section,zeros,rep,List.cons_append,List.nil_append,ones] using h

def firstCarryCost (right : Bool) := if right then 10 else 8
def firstEnd1Cost (right : Bool) := if right then 20 else 18
def firstEnd11Cost (right : Bool) := if right then 23 else 21

theorem middle (right : Bool) {P : List Bool} (h : Word P) (n : Nat) :
    ∃ t j Q, 0 < t ∧ Word Q ∧
      run0 (table right) t ⟨3,P,true::true::ones n⟩ =
      some ⟨2,true::Q,ones j⟩ := by
  cases h with
  | e1 =>
    exact ⟨firstEnd1Cost right,n,end11,by cases right <;> decide,Word.e11,
      by cases right <;> rfl⟩
  | e01 =>
    exact ⟨7,n+1,end11,by decide,Word.e11,by cases right <;> rfl⟩
  | e11 =>
    exact ⟨firstEnd11Cost right,n+1,pair0++end1,by cases right <;> decide,
      Word.d0 Word.e1,by cases right <;> rfl⟩
  | @d0 X h =>
    exact ⟨7,n+1,pair1++X,by decide,Word.d1 h,by cases right <;> rfl⟩
  | @d1 X h =>
    have a : run0 (table right) (firstCarryCost right)
        ⟨3,pair1++X,true::true::ones n⟩ =
        some ⟨0,X,true::(wave++true::ones n)⟩ := by cases right <;> rfl
    obtain ⟨t,Q,c,hQ,b⟩ := carry right h (wave++true::ones n)
    have e := recycle right c hQ (true::ones n)
    have g := join0 (join0 a b) e
    cases c
    · have f : run0 (table right) 7 ⟨3,pair0++Q,true::ones n⟩ =
          some ⟨2,true::(pair1++Q),ones n⟩ := by cases right <;> rfl
      exact ⟨firstCarryCost right+t+8+7,n,pair1++Q,by omega,Word.d1 hQ,join0 g f⟩
    · exact ⟨firstCarryCost right+t+8,n+1,pair0++Q,by omega,Word.d0 hQ,g⟩

def Inv (z : Z0) : Prop := ∃ n P, Word P ∧ z = section n P

theorem closed (right : Bool) (z : Z0) (h : Inv z) :
    ∃ t w, 0 < t ∧ run0 (table right) t z = some w ∧ Inv w := by
  obtain ⟨n,P,hP,rfl⟩ := h
  obtain ⟨t,j,Q,ht,hQ,b⟩ := middle right hP n
  have a := prepare right n P
  have c := finish right j Q
  exact ⟨n+2+t+(j+2),section (j+1) Q,by omega,join0 (join0 a b) c,⟨j+1,Q,hQ,rfl⟩⟩

def entry (right : Bool) := if right then 55 else 53

theorem never (right : Bool) (m : Machine) (hm : compatible (table right) m) :
    NeverHalts m :=
  never_of_closed (table right) Inv (entry right) (section 3 (pair0++end1))
    (by cases right <;> rfl) ⟨3,_,Word.d0 Word.e1,rfl⟩ (closed right) m hm

#print axioms never
#print axioms carry
#print axioms middle
#print axioms recycle
end BB6.Agent9Raw55LF0LEPairCarry
