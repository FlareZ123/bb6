import Box27ReturnInvariant
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D02V20QuinaryCounter
open BB6Coverage BB6Coverage.Agent31Pump

-- [8,0,11,20,13,13,2,13,22,4,23,5]
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some none
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,4⟩)
  | 2,false => some (some ⟨false,false,3⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨false,true,0⟩)
  | 3,true => some (some ⟨false,false,3⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨true,false,5⟩)
  | 5,true => some (some ⟨false,false,1⟩)
  | _,_ => none
def Z : List Bool := [false,false,false]
def O : List Bool := [true,true,true]
def D1 : List Bool := [true,false,false]
def D2 : List Bool := [true,false,true]
def D3 : List Bool := [false,true,false]
def D4 : List Bool := [true,true,false]

-- Base-five digits, with a special short terminal digit.
inductive Word : List Bool → Prop where
  | nil : Word []
  | one : Word [true]
  | zero {R} : Word R → Word (Z++R)
  | d1 {R} : Word R → Word (D1++R)
  | d2 {R} : Word R → Word (D2++R)
  | d3 {R} : Word R → Word (D3++R)
  | d4 {R} : Word R → Word (D4++R)

theorem aNil (L : List Bool) :
    run0 table 3 ⟨0,false::L,[]⟩ = some ⟨3,L,[false,true]⟩ := by rfl
theorem aOne (L : List Bool) :
    run0 table 11 ⟨0,false::L,[true]⟩ = some ⟨3,L,false::D2⟩ := by rfl
theorem aZero (L R : List Bool) :
    run0 table 3 ⟨0,false::L,Z++R⟩ = some ⟨3,L,false::(D1++R)⟩ := by rfl
theorem aD1 (L R : List Bool) :
    run0 table 11 ⟨0,false::L,D1++R⟩ = some ⟨3,L,false::(D2++R)⟩ := by rfl
theorem aD2 (L R : List Bool) :
    run0 table 7 ⟨0,false::L,D2++R⟩ = some ⟨3,L,false::(D3++R)⟩ := by rfl
theorem aD3 (L R : List Bool) :
    run0 table 3 ⟨0,false::L,D3++R⟩ = some ⟨3,L,false::(D4++R)⟩ := by rfl
theorem carry (L R : List Bool) :
    run0 table 3 ⟨0,false::L,D4++R⟩ =
      some ⟨0,false::(O++L),R⟩ := by rfl
theorem eraseAtom (L R : List Bool) :
    run0 table 3 ⟨3,[]++O++L,[false]++R⟩ =
      some ⟨3,[]++L,[false]++Z++R⟩ := by rfl
theorem finish (R : List Bool) :
    run0 table 1 ⟨3,[false],false::R⟩ = some ⟨0,[false,false],R⟩ := by rfl

theorem reset (k : Nat) (R : List Bool) :
    run0 table (3*k+1) ⟨3,rep O k++[false],false::R⟩ =
      some ⟨0,[false,false],rep Z k++R⟩ := by
  have H := sweepL table 3 [] [false] O Z 3 eraseAtom k [false] R
  simp only [List.nil_append,List.append_assoc,List.cons_append] at H
  exact join0 H (finish (rep Z k++R))

theorem increment {w : List Bool} (hw : Word w) (k : Nat) :
    ∃ t u, 0<t ∧ Word u ∧
      run0 table t ⟨0,false::(rep O k++[false]),w⟩ =
        some ⟨0,[false,false],rep Z k++u⟩ := by
  induction hw generalizing k with
  | nil =>
    exact ⟨3+(3*k+1),[true],by omega,.one,
      join0 (aNil (rep O k++[false])) (reset k [true])⟩
  | one =>
    exact ⟨11+(3*k+1),D2,by omega,.d2 .nil,
      join0 (aOne (rep O k++[false])) (reset k D2)⟩
  | @zero R hr ih =>
    exact ⟨3+(3*k+1),D1++R,by omega,.d1 hr,
      join0 (aZero (rep O k++[false]) R) (reset k (D1++R))⟩
  | @d1 R hr ih =>
    exact ⟨11+(3*k+1),D2++R,by omega,.d2 hr,
      join0 (aD1 (rep O k++[false]) R) (reset k (D2++R))⟩
  | @d2 R hr ih =>
    exact ⟨7+(3*k+1),D3++R,by omega,.d3 hr,
      join0 (aD2 (rep O k++[false]) R) (reset k (D3++R))⟩
  | @d3 R hr ih =>
    exact ⟨3+(3*k+1),D4++R,by omega,.d4 hr,
      join0 (aD3 (rep O k++[false]) R) (reset k (D4++R))⟩
  | @d4 R hr ih =>
    obtain ⟨t,u,ht,hu,H⟩ := ih (k+1)
    have H0 := carry (rep O k++[false]) R
    have H' : run0 table t ⟨0,false::(O++(rep O k++[false])),R⟩ =
        some ⟨0,[false,false],rep Z k++(Z++u)⟩ := by
      simpa only [rep,List.append_assoc,← rep_snoc Z k,List.append_assoc] using H
    exact ⟨3+t,Z++u,by omega,.zero hu,join0 H0 H'⟩

theorem entry : run0 table 4 ⟨0,[],[]⟩ = some ⟨0,[false,false],[true]⟩ := by rfl
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_return table (fun z => ∃ R, Word R ∧ z=⟨0,[false,false],R⟩) 4 _ _ m hm
  · exact ⟨_,⟨[true],.one,rfl⟩,entry⟩
  · intro z hz
    obtain ⟨R,hR,rfl⟩ := hz
    obtain ⟨t,u,ht,hu,H⟩ := increment hR 0
    exact ⟨t,⟨0,[false,false],u⟩,ht,⟨u,hu,rfl⟩,H⟩
#print axioms increment
#print axioms never
end BB6.Agent49.Box27D02V20QuinaryCounter
