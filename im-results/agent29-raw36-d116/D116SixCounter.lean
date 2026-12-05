import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent29D116SixCounter
open BB6Coverage BB6Coverage.Agent31Pump Lean
syntax "w" str : term
macro_rules
  | `(w $s:str) => do
    let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else `(false)
    `([$xs.toArray,*])

def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => some (some ⟨false,true,5⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => none
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true => some (some ⟨true,true,5⟩)
  | 3, false => some (some ⟨false,false,3⟩)
  | 3, true => some (some ⟨true,false,4⟩)
  | 4, false => some (some ⟨true,false,3⟩)
  | 4, true => some (some ⟨true,true,2⟩)
  | 5, false => some (some ⟨false,true,4⟩)
  | 5, true => some (some ⟨false,true,0⟩)
  | _, _ => none

abbrev Z (n : Nat) := rep [false] n
def F (b : Bool) (n : Nat) (R : List Bool) : Z0 :=
  ⟨5,b::(Z (2*n)++w "11"),R⟩
def D (l r : List Bool) : Z0 := ⟨3,l,r⟩
def Path (a b : Z0) : Prop := ∃ k, run0 table k a = some b
theorem path {a b : Z0} {k : Nat}
    (h : run0 table k a = some b) : Path a b := ⟨k,h⟩
theorem trans {a b c : Z0} (h : Path a b) (g : Path b c) : Path a c := by
  obtain ⟨k,h⟩ := h
  obtain ⟨j,g⟩ := g
  exact path (join0 h g)

private theorem zadd (a b : Nat) : Z (a+b) = Z a++Z b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [Nat.succ_add]
    change false::Z (a+b) = false::(Z a++Z b)
    exact congrArg (List.cons false) ih

private theorem scan (n : Nat) (L R : List Bool) :
    run0 table n (D (Z n++L) R) = some (D L (Z n++R)) := by
  simpa only [D,List.nil_append,Nat.one_mul] using
    sweepL table 3 [] [] [false] [false] 1 (by intro L R; rfl) n L R

private theorem exit (b : Bool) (R : List Bool) :
    run0 table 3 (D (w "11") (b::R)) = some (F b 0 R) := by cases b <;> rfl

private theorem enter0 (n : Nat) (R : List Bool) :
    run0 table 2 (F false n (false::R)) =
      some (D (Z (2*n+1)++w "11") (true::R)) := by rfl

private theorem enter0Root (n : Nat) :
    run0 table 2 (F false n []) =
      some (D (Z (2*n+1)++w "11") [true]) := by rfl

private theorem enter10 (n : Nat) (b : Bool) (R : List Bool) :
    run0 table 7 (F false n (true::false::b::R)) =
      some (D (Z (2*n)++w "11") (true::true::b::b::R)) := by
  cases b <;> rfl

private theorem enter10Root (n : Nat) :
    run0 table 7 (F false n [true]) =
      some (D (Z (2*n)++w "11") (w "1100")) := by rfl

/-- Reset the unary frame onto the right, setting the first right bit. -/
theorem reset0 (n : Nat) (R : List Bool) :
    Path (F false n (false::R)) (F false 0 (Z (2*n)++true::R)) := by
  exact path (join0 (join0 (enter0 n R)
    (scan (2*n+1) (w "11") (true::R)))
    (exit false (Z (2*n)++true::R)))

private theorem reset0Root (n : Nat) :
    run0 table (2+(2*n+1)+3) (F false n []) =
      some (F false 0 (Z (2*n)++[true])) :=
  join0 (join0 (enter0Root n) (scan (2*n+1) (w "11") [true]))
    (exit false (Z (2*n)++[true]))

private theorem reset10Zero (b : Bool) (R : List Bool) :
    Path (F false 0 (true::false::b::R)) (F true 0 (true::b::b::R)) := by
  exact path (join0 (enter10 0 b R) (exit true (true::b::b::R)))

private theorem reset10Succ (n : Nat) (b : Bool) (R : List Bool) :
    Path (F false (n+1) (true::false::b::R))
      (F false 0 (Z (2*n+1)++true::true::b::b::R)) := by
  exact path (join0 (join0 (enter10 (n+1) b R)
    (scan (2*(n+1)) (w "11") (true::true::b::b::R)))
    (exit false (Z (2*n+1)++true::true::b::b::R)))

private theorem reset10Root (n : Nat) :
    Path (F false (n+1) [true])
      (F false 0 (Z (2*n+1)++w "1100")) := by
  exact path (join0 (join0 (enter10Root (n+1))
    (scan (2*(n+1)) (w "11") (w "1100")))
    (exit false (Z (2*n+1)++w "1100")))

private theorem pop (n : Nat) (b : Bool) (R : List Bool) :
    Path (F true n (true::b::R)) (F b (n+1) R) := by
  exact ⟨2,rfl⟩

private theorem popRoot (n : Nat) :
    Path (F true n [true]) (F false (n+1) []) := by exact ⟨2,rfl⟩

def Low (k : Nat) : Prop :=
  ∀ R : List Bool, Path (F false 0 (Z (4*k)++R)) (F false (2*k) R)
def Carry (k : Nat) : Prop :=
  ∀ b R, Path (F false (2*k) (true::false::b::R))
    (F true (2*k) (true::b::b::R))

private theorem changeBit (k : Nat) (low : Low k) (R : List Bool) :
    Path (F false (2*k) (false::R)) (F false (2*k) (true::R)) := by
  have h := reset0 (2*k) R
  rw [show 2*(2*k)=4*k by omega] at h
  exact trans h (low (true::R))

private theorem oddReset (k : Nat) (b : Bool) (R : List Bool) (low : Low k) :
    Path (F false (2*k+1) (false::b::R)) (F false (2*k) (false::false::true::b::R)) := by
  have h := reset0 (2*k+1) (b::R)
  rw [show 2*(2*k+1)=4*k+2 by omega,zadd,List.append_assoc] at h
  exact trans h (low (false::false::true::b::R))

/-- Drain one high four-bit digit after the lower zero blocks.  The high
    digit's final bit is returned as the carry flag, all suffix bits opaque. -/
private theorem digit (k : Nat) (low : Low k) (carry : Carry k)
    (b : Bool) (R : List Bool) :
    Path (F false 0 (Z (4*k)++false::false::false::b::R))
      (F b (2*k+2) R) := by
  exact trans (trans (trans (trans (trans (trans (trans (trans
    (low (false::false::false::b::R))
    (changeBit k low (false::false::b::R)))
    (carry false (b::R)))
    (pop (2*k) false (false::b::R)))
    (oddReset k b R low))
    (changeBit k low (false::true::b::R)))
    (carry true (b::R)))
    (pop (2*k) true (true::b::R)))
    (pop (2*k+1) b R)

private theorem lowerNext (k : Nat)
    (prev : ∀ b R, Path (F false 0 (Z (4*k)++false::false::false::b::R))
      (F b (2*k+2) R)) : Low (k+1) := by
  intro R
  rw [show 4*(k+1)=4*k+4 by omega,zadd,List.append_assoc,
    show 2*(k+1)=2*k+2 by omega]
  exact prev false R

private theorem carryNext (k : Nat)
    (prev : ∀ b R, Path (F false 0 (Z (4*k)++false::false::false::b::R))
      (F b (2*k+2) R)) : Carry (k+1) := by
  intro b R
  have h := reset10Succ (2*k+1) b R
  rw [show 2*k+1+1=2*(k+1) by omega,
      show 2*(2*k+1)+1=4*k+3 by omega,zadd,List.append_assoc] at h
  rw [show 2*(k+1)=2*k+2 by omega] at h ⊢
  exact trans h (prev true (true::b::b::R))

theorem drain (k : Nat) (b : Bool) (R : List Bool) :
    Path (F false 0 (Z (4*k)++false::false::false::b::R))
      (F b (2*k+2) R) := by
  induction k generalizing b R with
  | zero =>
    exact digit 0 (by intro R; exact ⟨0,rfl⟩) reset10Zero b R
  | succ k ih => exact digit (k+1) (lowerNext k ih) (carryNext k ih) b R

theorem lowAll (k : Nat) : Low k := by
  cases k with
  | zero => intro R; exact ⟨0,rfl⟩
  | succ k => exact lowerNext k (drain k)
theorem carryAll (k : Nat) : Carry k := by
  cases k with
  | zero => exact reset10Zero
  | succ k => exact carryNext k (drain k)

private theorem rootCarry (k : Nat) :
    Path (F false (2*(k+1)) [true]) (F true (2*(k+1)) (w "100")) := by
  have h := reset10Root (2*k+1)
  rw [show 2*k+1+1=2*(k+1) by omega,
      show 2*(2*k+1)+1=4*k+3 by omega,zadd,List.append_assoc] at h
  rw [show 2*(k+1)=2*k+2 by omega] at h ⊢
  exact trans h (drain k true (w "100"))

/-- Finish the odd half-block after the lower complete blocks drain. -/
private theorem finish (k : Nat) :
    Path (F false (2*k+1) [false]) (F false (2*k+2) []) := by
  have h := reset0 (2*k+1) []
  rw [show 2*(2*k+1)=4*k+2 by omega,zadd,List.append_assoc] at h
  exact trans (trans (trans (trans (trans h
    (lowAll k (w "001")))
    (changeBit k (lowAll k) (w "01")))
    (carryAll k true []))
    (pop (2*k) true [true]))
    (popRoot (2*k+1))

def family (k : Nat) := F false (2*(k+1)) []
theorem growth (k : Nat) : ∃ t, 0<t ∧ run0 table t (family k) = some (family (k+1)) := by
  have h := reset0Root (2*(k+1))
  have h' : Path (F false 0 (Z (2*(2*(k+1)))++[true])) (family (k+1)) := by
    rw [show 2*(2*(k+1))=4*(k+1) by omega]
    exact trans (trans (trans (lowAll (k+1) [true])
      (rootCarry k)) (pop (2*(k+1)) false [false])) (finish (k+1))
  obtain ⟨t,ht⟩ := h'
  exact ⟨2+(2*(2*(k+1))+1)+3+t,by omega,join0 h ht⟩
private theorem entry : run0 table 54 ⟨0,[],[]⟩ = some (family 0) := by rfl
noncomputable def cost (k : Nat) : Nat := Classical.choose (growth k)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 54 cost entry
    (fun n => (Classical.choose_spec (growth n)).1)
    (fun n => (Classical.choose_spec (growth n)).2) m hm
#print axioms drain
#print axioms growth
#print axioms never
end BB6.Agent29D116SixCounter
