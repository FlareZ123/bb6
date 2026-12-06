import SweepPumping
namespace BB6.Agent32Raw30OneREOneRDR79
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => none
  | 4,false => some (some ⟨true,true,3⟩)
  | 4,true => some (some ⟨false,true,0⟩)
  | 5,false => some (some ⟨true,true,4⟩)
  | 5,true => some (some ⟨true,false,5⟩)
  | _,_ => none

def o : Nat → List Bool
  | 0 => []
  | n+1 => true::o n

def X (m : Nat) (L R : List Bool) : Z0 := ⟨0,true::false::(o m++L),R⟩
def Y (m : Nat) (L R : List Bool) : Z0 := ⟨0,false::false::(o m++L),R⟩

theorem o_add (m n : Nat) : o (m+n) = o m ++ o n := by
  induction m with
  | zero => simp [o]
  | succ m ih =>
    rw [show m+1+n=m+n+1 by omega,o,ih]
    rfl

theorem scanOne (L R : List Bool) :
    run0 table 5 ⟨0,false::false::L,true::R⟩ =
      some ⟨0,false::false::true::L,R⟩ := by rfl

theorem scan (n m : Nat) (L R : List Bool) :
    run0 table (5*n) (Y m L (o n++R)) = some (Y (m+n) L R) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    have h1 : run0 table 5 (Y m L (o (n+1)++R)) =
      some (Y (m+1) L (o n++R)) := scanOne (o m++L) (o n++R)
    have h2 := ih (m+1)
    have h := join0 h1 h2
    rw [show 5*(n+1)=5+5*n by omega,show m+(n+1)=m+1+n by omega]
    exact h

theorem Fscan (n : Nat) (L R : List Bool) :
    run0 table n ⟨5,o n++L,R⟩ = some ⟨5,L,o n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 : run0 table 1 ⟨5,o (n+1)++L,R⟩ =
      some ⟨5,o n++L,true::R⟩ := by rfl
    have h2 := ih (true::R)
    have h := join0 h1 h2
    rw [show 1+n=n+1 by omega] at h
    have he : o (n+1)++R = o n++true::R := by
      rw [o_add n 1,List.append_assoc]; rfl
    rw [he]
    exact h

theorem shiftL (n m : Nat) (L R : List Bool) :
    run0 table (n+8) (X (n+2) (false::(o m++L)) R) =
      some (X (m+1) L (o n++[false,true]++R)) := by
  have h1 : run0 table 4 (X (n+2) (false::(o m++L)) R) =
    some ⟨5,o (n+2)++false::(o m++L),[false,true]++R⟩ := by rfl
  rw [o_add n 2,List.append_assoc] at h1
  have h2 := Fscan n (o 2++false::(o m++L)) ([false,true]++R)
  have h3 : run0 table 4 ⟨5,o 2++false::(o m++L),o n++([false,true]++R)⟩ =
    some (X (m+1) L (o n++([false,true]++R))) := by rfl
  rw [show n+8=4+n+4 by omega,List.append_assoc]
  exact join0 (join0 h1 h2) h3

theorem shiftBlank (n : Nat) (R : List Bool) :
    run0 table (n+8) (X (n+2) [] R) =
      some (X 1 [] (o n++[false,true]++R)) := by
  have h1 : run0 table 4 (X (n+2) [] R) =
    some ⟨5,o (n+2)++[],[false,true]++R⟩ := by rfl
  rw [List.append_nil,o_add n 2] at h1
  have h2 := Fscan n (o 2) ([false,true]++R)
  have h3 : run0 table 4 ⟨5,o 2,o n++([false,true]++R)⟩ =
    some (X 1 [] (o n++([false,true]++R))) := by rfl
  rw [show n+8=4+n+4 by omega,List.append_assoc]
  exact join0 (join0 h1 h2) h3

theorem finishBlank (R : List Bool) :
    run0 table 7 (X 1 [] R) = some (Y 1 [] (true::R)) := by rfl

theorem Ynil (m : Nat) (L : List Bool) :
    run0 table 15 (Y m L []) = some (X (m+1) L [true,true,false,true]) := by rfl
theorem Yone (m : Nat) (L : List Bool) :
    run0 table 11 (Y m L [false,true]) = some (X (m+1) L [true,false,true]) := by rfl
theorem Ybig (n m : Nat) (L R : List Bool) :
    run0 table 4 (Y m L (false::o (n+3)++R)) =
      some (X 3 (false::(o m++L)) (o n++R)) := by rfl
theorem Ypair (m : Nat) (L R : List Bool) :
    run0 table 4 (Y m L (false::true::true::false::R)) =
      some (Y 3 (false::(o m++L)) R) := by rfl

/-- A word of positive runs. The grammar excludes an isolated nonterminal
    run of length one at each position where the return can inspect it. -/
inductive Tail where
  | nil
  | one
  | big (k : Nat) (t : Tail)
  | pair (b : Nat) (t : Tail)
  deriving Repr

def enc : Tail → List Bool
  | .nil => []
  | .one => [false,true]
  | .big k t => false::(o (k+3)++enc t)
  | .pair b t => false::true::true::false::(o (b+1)++enc t)

def next : Tail → Tail
  | .nil => .big 0 .one
  | .one => .pair 0 .nil
  | .big k t => .pair k t
  | .pair b t => .big (b+1) (next t)

def res : Tail → List Bool
  | .nil => [true,true,false,true]
  | .one => [true,false,true]
  | .big k t => true::false::(o (k+1)++enc t)
  | .pair b t => o (b+3)++enc (next t)

theorem enc_next (t : Tail) : enc (next t) = false::true::res t := by
  cases t <;> rfl

def procCost : Tail → Nat
  | .nil => 15
  | .one => 11
  | .big _ _ => 13
  | .pair b t => 4+5*(b+1)+procCost t+(b+3+8)

theorem process (t : Tail) (m : Nat) (L : List Bool) :
    run0 table (procCost t) (Y m L (enc t)) = some (X (m+1) L (res t)) := by
  induction t generalizing m L with
  | nil => exact Ynil m L
  | one => exact Yone m L
  | big k t ih =>
    have h1 := Ybig k m L (enc t)
    have h2 := shiftL 1 m L (o k++enc t)
    exact join0 h1 h2
  | pair b t ih =>
    have h1 := Ypair m L (o (b+1)++enc t)
    have h2 := scan (b+1) 3 (false::(o m++L)) (enc t)
    have h3 := ih (3+(b+1)) (false::(o m++L))
    have h4 := shiftL (b+3) m L (res t)
    rw [show 3+(b+1)+1=b+3+2 by omega] at h3
    simp only [procCost,enc,res]
    rw [enc_next]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using join0 (join0 (join0 h1 h2) h3) h4

def root (b : Nat) (t : Tail) : Z0 := Y 1 [] (o b++enc t)
def rootCost (b : Nat) (t : Tail) : Nat := 5*b+procCost t+(b+8)+7
theorem rootReturn (b : Nat) (t : Tail) :
    run0 table (rootCost b t) (root b t) = some (root (b+1) (next t)) := by
  have h1 := scan b 1 [] (enc t)
  have h2 := process t (1+b) []
  rw [show 1+b+1=b+2 by omega] at h2
  have h3 := shiftBlank b (res t)
  have h4 := finishBlank (o b++[false,true]++res t)
  have h := join0 (join0 (join0 h1 h2) h3) h4
  unfold root rootCost
  rw [enc_next]
  simpa only [o,List.append_assoc,List.cons_append,List.nil_append] using h

def tailAt : Nat → Tail
  | 0 => .one
  | n+1 => next (tailAt n)
def family (n : Nat) : Z0 := root (n+3) (tailAt n)
def cost (n : Nat) : Nat := rootCost (n+3) (tailAt n)
theorem seed : run0 table 22 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  unfold cost family
  rw [show n+1+3=n+3+1 by omega]
  exact rootReturn (n+3) (tailAt n)

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 22 cost seed (by intro n; unfold cost rootCost; omega) growth m hm

#print axioms process
#print axioms growth
#print axioms never
end BB6.Agent32Raw30OneREOneRDR79
