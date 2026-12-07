import Box27ReturnInvariant
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D02V06NestedEight
open BB6Coverage BB6Coverage.Agent31Pump

-- [8,21,11,6,13,13,2,20,3,8,19,0]
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,5⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,false,3⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨false,true,0⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,true,1⟩)
  | 5,false => some (some ⟨true,false,4⟩)
  | 5,true => some none
  | _,_ => none

-- A digit false is a run of 2 ones, true a run of 8 ones.
def two : List Bool := [true,true]
def four : List Bool := [true,true,true,true]
def six : List Bool := [true,true,true,true,true,true]
def eight : List Bool := [true,true,true,true,true,true,true,true]
def B1 : List Bool := [false,true]
def B2 : List Bool := [false,false,true]
def B4 : List Bool := [false,false,false,false,true]
def B5 : List Bool := [false,false,false,false,false,true]
def B8 : List Bool := [false,false,false,false,false,false,false,false,true]
def ones (d : Bool) := if d then eight else two
def block (d : Bool) := if d then B8 else B2
def rightWord : List Bool → List Bool
  | [] => []
  | d::ds => false::(ones d ++ rightWord ds)
def scanWord (ds : List Bool) := (rightWord ds).tail
def count8 : List Bool → Nat
  | [] => 0
  | d::ds => (if d then 1 else 0)+count8 ds

-- Finite atoms, universally quantified over every untouched tape tail.
theorem startSweep (xs L : List Bool) :
    run0 table 6 ⟨0,false::L,two++rightWord xs⟩ =
      some ⟨0,false::(B1++L),true::scanWord xs⟩ := by cases xs <;> rfl
theorem startBlank (xs : List Bool) :
    run0 table 6 ⟨0,[],two++rightWord xs⟩ =
      some ⟨0,false::B1,true::scanWord xs⟩ := by cases xs <;> rfl
theorem startFour (xs L : List Bool) :
    run0 table 6 ⟨0,false::L,two++(false::(four++rightWord xs))⟩ =
      some ⟨0,false::(B1++L),true::(four++rightWord xs)⟩ := by rfl
theorem startFourBlank (xs : List Bool) :
    run0 table 6 ⟨0,[],two++(false::(four++rightWord xs))⟩ =
      some ⟨0,false::B1,true::(four++rightWord xs)⟩ := by rfl
theorem scanDigit (d : Bool) (xs L : List Bool) :
    run0 table (if d then 13 else 7) ⟨0,false::L,true::scanWord (d::xs)⟩ =
      some ⟨0,false::(block d++L),true::scanWord xs⟩ := by
  cases d <;> cases xs <;> rfl
theorem scanFour (xs L : List Bool) :
    run0 table 9 ⟨0,false::L,true::(four++rightWord xs)⟩ =
      some ⟨0,false::(B4++L),true::scanWord xs⟩ := by cases xs <;> rfl
theorem turn (L : List Bool) :
    run0 table 6 ⟨0,false::L,[true]⟩ = some ⟨0,true::L,two⟩ := by rfl
theorem blockTwo (L R : List Bool) :
    run0 table 3 ⟨0,true::(B2++L),R⟩ =
      some ⟨0,true::L,true::true::false::R⟩ := by rfl
theorem capOne (L R : List Bool) :
    run0 table 8 ⟨0,true::(B1++L),two++R⟩ =
      some ⟨0,true::L,four++R⟩ := by rfl
theorem firstFour (xs L : List Bool) :
    run0 table 3 ⟨0,true::(B4++L),two++rightWord xs⟩ =
      some ⟨0,false::(B1++L),two++rightWord (false::xs)⟩ := by rfl
theorem firstEight (xs L : List Bool) :
    run0 table 3 ⟨0,true::(B8++L),two++rightWord xs⟩ =
      some ⟨0,false::(B5++L),two++rightWord (false::xs)⟩ := by rfl
theorem bridge (xs L : List Bool) :
    run0 table 3 ⟨0,true::(B5++L),four++rightWord xs⟩ =
      some ⟨0,false::(B2++L),two++(false::(four++rightWord xs))⟩ := by rfl
theorem finish (R : List Bool) :
    run0 table 3 ⟨0,[true],R⟩ = some ⟨0,[],two++(false::R)⟩ := by rfl

-- Eight-block processing creates exactly one new eight digit; all
-- recursive calls operate on fewer eight digits. The scan-restoration
-- lemma uses structural recursion on the digit list inside the bound.
def EightRule (xs : List Bool) : Prop :=
  ∀ L : List Bool, ∃ t ys, count8 ys = count8 xs+1 ∧
    run0 table t ⟨0,true::(B8++L),two++rightWord xs⟩ =
      some ⟨0,true::L,two++rightWord ys⟩

theorem restoreBound (N : Nat)
    (small : ∀ xs, count8 xs < N → EightRule xs)
    (xs : List Bool) (bound : count8 xs ≤ N) (L : List Bool) :
    ∃ t ys, count8 ys = count8 xs ∧
      run0 table t ⟨0,false::L,true::scanWord xs⟩ =
        some ⟨0,true::L,two++rightWord ys⟩ := by
  induction xs generalizing L with
  | nil => exact ⟨6,[],rfl,turn L⟩
  | cons d xs ih =>
    have hb : count8 xs ≤ N := by cases d <;> simp [count8] at bound <;> omega
    obtain ⟨t,ys,hy,H⟩ := ih hb (block d++L)
    have H0 := scanDigit d xs L
    have H01 := join0 H0 H
    cases d with
    | false =>
      exact ⟨_,false::ys,by simpa [count8] using hy,
        join0 H01 (blockTwo L (two++rightWord ys))⟩
    | true =>
      have hn : count8 ys < N := by simp [count8] at bound; omega
      obtain ⟨u,z,hz,H2⟩ := small ys hn L
      exact ⟨_,z,by simp [count8]; omega,join0 H01 H2⟩

theorem fourBound (N : Nat)
    (small : ∀ xs, count8 xs < N → EightRule xs)
    (xs : List Bool) (bound : count8 xs ≤ N) (L : List Bool) :
    ∃ t ys, count8 ys = count8 xs ∧
      run0 table t ⟨0,true::(B4++L),two++rightWord xs⟩ =
        some ⟨0,true::L,six++rightWord ys⟩ := by
  have H1 := firstFour xs L
  have H2 := startSweep (false::xs) (B1++L)
  have hb : count8 (false::xs) ≤ N := by simpa [count8] using bound
  obtain ⟨t,ys,hy,H3⟩ := restoreBound N small (false::xs) hb (B1++(B1++L))
  have H4 := capOne (B1++L) (rightWord ys)
  have H5 := capOne L (two++rightWord ys)
  exact ⟨_,ys,by simpa [count8] using hy,join0 (join0 (join0 (join0 H1 H2) H3) H4) H5⟩

theorem eightBound (N : Nat)
    (small : ∀ xs, count8 xs < N → EightRule xs)
    (xs : List Bool) (bound : count8 xs ≤ N) : EightRule xs := by
  intro L
  have H1 := firstEight xs L
  have H2 := startSweep (false::xs) (B5++L)
  have hb : count8 (false::xs) ≤ N := by simpa [count8] using bound
  obtain ⟨t,ys,hy,H3⟩ := restoreBound N small (false::xs) hb (B1++(B5++L))
  have H4 := capOne (B5++L) (rightWord ys)
  have H5 := bridge ys L
  have H6 := startFour ys (B2++L)
  have H7 := scanFour ys (B1++(B2++L))
  have hy' : count8 ys = count8 xs := by simpa [count8] using hy
  obtain ⟨u,z,hz,H8⟩ := restoreBound N small ys (by omega) (B4++(B1++(B2++L)))
  obtain ⟨v,w,hw,H9⟩ := fourBound N small z (by omega) (B1++(B2++L))
  have H10 := capOne (B2++L) (four++rightWord w)
  have H11 := blockTwo L (eight++rightWord w)
  exact ⟨_,true::w,by simp [count8]; omega,
    join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 H1 H2) H3) H4) H5) H6) H7) H8) H9) H10) H11⟩

theorem eightRule (xs : List Bool) : EightRule xs := by
  have all : ∀ n (xs : List Bool), count8 xs ≤ n → EightRule xs := by
    intro n
    induction n with
    | zero =>
      intro zs hz
      apply eightBound 0 _ zs hz
      intro ys hy
      omega
    | succ n ih =>
      intro zs hz
      apply eightBound (n+1) _ zs hz
      intro ys hy
      exact ih ys (by omega)
  exact all (count8 xs) xs (by omega)

def front (flag : Bool) (xs : List Bool) : Z0 :=
  ⟨0,[],two++(if flag then false::(four++rightWord xs) else rightWord xs)⟩
theorem entry : run0 table 13 ⟨0,[],[]⟩ = some (front false [false]) := by rfl

theorem nextFalse (xs : List Bool) :
    ∃ t ys, 0<t ∧ run0 table t (front false xs) = some (front true ys) := by
  have H1 := startBlank xs
  obtain ⟨t,ys,hy,H2⟩ := restoreBound (count8 xs) (fun ys _ => eightRule ys) xs (by omega) B1
  have H3 := capOne [] (rightWord ys)
  have H4 := finish (four++rightWord ys)
  exact ⟨6+t+8+3,ys,by omega,join0 (join0 (join0 H1 H2) H3) H4⟩
theorem nextTrue (xs : List Bool) :
    ∃ t ys, 0<t ∧ run0 table t (front true xs) = some (front false (true::ys)) := by
  have H1 := startFourBlank xs
  have H2 := scanFour xs B1
  obtain ⟨t,z,hz,H3⟩ := restoreBound (count8 xs) (fun ys _ => eightRule ys) xs (by omega) (B4++B1)
  obtain ⟨u,ys,hy,H4⟩ := fourBound (count8 z) (fun ys _ => eightRule ys) z (by omega) B1
  have H5 := capOne [] (four++rightWord ys)
  have H6 := finish (eight++rightWord ys)
  exact ⟨6+9+t+u+8+3,ys,by omega,join0 (join0 (join0 (join0 (join0 H1 H2) H3) H4) H5) H6⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_return table (fun z => ∃ flag xs, z=front flag xs) 13 _ _ m hm
  · exact ⟨front false [false],⟨false,[false],rfl⟩,entry⟩
  · intro z hz
    obtain ⟨flag,xs,rfl⟩ := hz
    cases flag with
    | false =>
      obtain ⟨t,ys,ht,H⟩ := nextFalse xs
      exact ⟨t,front true ys,ht,⟨true,ys,rfl⟩,H⟩
    | true =>
      obtain ⟨t,ys,ht,H⟩ := nextTrue xs
      exact ⟨t,front false (true::ys),ht,⟨false,true::ys,rfl⟩,H⟩
#print axioms eightRule
#print axioms nextFalse
#print axioms nextTrue
#print axioms never
end BB6.Agent49.Box27D02V06NestedEight
