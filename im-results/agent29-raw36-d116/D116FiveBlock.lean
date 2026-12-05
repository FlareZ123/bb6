import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent29D116FiveBlock
open BB6Coverage BB6Coverage.Agent31Pump Lean
syntax "w" str : term
macro_rules
  | `(w $s:str) => do
    let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else `(false)
    `([$xs.toArray,*])

def table (v : Bool) : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => if v then some (some ⟨true,true,5⟩) else some (some ⟨true,true,4⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨false,true,2⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true => none
  | 3, false => some (some ⟨false,false,3⟩)
  | 3, true => some (some ⟨true,false,4⟩)
  | 4, false => if v then some (some ⟨false,true,5⟩) else some (some ⟨true,true,0⟩)
  | 4, true => if v then some (some ⟨false,false,4⟩) else some (some ⟨false,false,5⟩)
  | 5, false => if v then some (some ⟨true,true,0⟩) else some (some ⟨false,true,4⟩)
  | 5, true => if v then some (some ⟨true,false,5⟩) else some (some ⟨false,false,5⟩)
  | _, _ => none

abbrev Z (n : Nat) := rep [false] n
abbrev O (n : Nat) := rep [true] n
def A (n : Nat) (R : List Bool) : Z0 :=
  ⟨2,false::(O (5*n+3)++[false]),R⟩
def H (n : Nat) (R : List Bool) : Z0 :=
  ⟨2,false::false::(O (5*n+2)++[false]),R⟩
def B (n : Nat) (R : List Bool) : Z0 :=
  ⟨2,false::(O (5*n+5)++[false]),R⟩
def S (R : List Bool) : Z0 := ⟨2,w "00110",R⟩
def T (v : Bool) (L R : List Bool) : Z0 := ⟨if v then 4 else 5,L,R⟩
def Path (v : Bool) (a b : Z0) : Prop := ∃ k, run0 (table v) k a = some b
theorem path {v : Bool} {a b : Z0} {k : Nat}
    (h : run0 (table v) k a = some b) : Path v a b := ⟨k,h⟩
theorem trans {v : Bool} {a b c : Z0} (h : Path v a b) (g : Path v b c) : Path v a c := by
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
private theorem oadd (a b : Nat) : O (a+b) = O a++O b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [Nat.succ_add]
    change true::O (a+b) = true::(O a++O b)
    exact congrArg (List.cons true) ih

private theorem scan (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) n (T v (O n++L) R) = some (T v L (Z n++R)) := by
  simpa only [T,List.nil_append,Nat.one_mul] using
    sweepL (table v) (if v then 4 else 5) [] [] [true] [false] 1
      (by intro L R; cases v <;> rfl) n L R

private theorem enterB (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) 5 (B n (false::R)) =
      some (T v (O (5*n+3)++[false]) (w "0100"++R)) := by cases v <;> rfl
private theorem enterBRoot (v : Bool) (n : Nat) :
    run0 (table v) 5 (B n []) =
      some (T v (O (5*n+3)++[false]) (w "0100")) := by cases v <;> rfl
private theorem enterA (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) 5 (A (n+1) (false::R)) =
      some (T v (O (5*n+6)++[false]) (w "0100"++R)) := by cases v <;> rfl
private theorem enterARoot (v : Bool) (n : Nat) :
    run0 (table v) 5 (A (n+1) []) =
      some (T v (O (5*n+6)++[false]) (w "0100")) := by cases v <;> rfl
private theorem enterH (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) 6 (H (n+1) (false::R)) =
      some (T v (O (5*n+5)++[false]) (w "01000"++R)) := by cases v <;> rfl
private theorem exit (v : Bool) (R : List Bool) :
    run0 (table v) 4 (T v [false] (w "0000"++R)) =
      some (A 0 R) := by cases v <;> rfl

private theorem resetCore (v : Bool) (a : Nat) (R : List Bool) :
    run0 (table v) ((a+3)+4) (T v (O (a+3)++[false]) (w "0100"++R)) =
      some (A 0 (Z a++(w "100"++R))) := by
  have h := scan v (a+3) [false] (w "0100"++R)
  rw [show a+3=3+a by omega,zadd,List.append_assoc] at h
  have heq : Z 3 ++ (Z a ++ (w "0100"++R)) =
      w "0000" ++ (Z a ++ (w "100"++R)) := by
    have hr : Z a++[false] = false::Z a := rep_snoc [false] a
    calc
      _ = Z 3 ++ ((Z a++[false])++(w "100"++R)) := by
        simp only [List.append_assoc]; rfl
      _ = _ := by rw [hr]; rfl
  rw [heq] at h
  have hj := join0 h (exit v (Z a++(w "100"++R)))
  rw [show 3+a=a+3 by omega] at hj
  exact hj

theorem resetB (v : Bool) (n : Nat) (R : List Bool) :
    Path v (B n (false::R)) (A 0 (Z (5*n)++(w "100"++R))) :=
  path (join0 (enterB v n R) (resetCore v (5*n) R))
private theorem resetBRoot (v : Bool) (n : Nat) :
    run0 (table v) (5+((5*n+3)+4)) (B n []) =
      some (A 0 (Z (5*n)++w "100")) :=
  join0 (enterBRoot v n) (resetCore v (5*n) [])
theorem resetA (v : Bool) (n : Nat) (R : List Bool) :
    Path v (A (n+1) (false::R)) (A 0 (Z (5*n)++(w "000100"++R))) := by
  have h := join0 (enterA v n R) (resetCore v (5*n+3) R)
  rw [zadd,List.append_assoc] at h
  exact path h
private theorem resetARoot (v : Bool) (n : Nat) :
    Path v (A (n+1) []) (A 0 (Z (5*n)++w "000100")) := by
  have h := join0 (enterARoot v n) (resetCore v (5*n+3) [])
  rw [zadd,List.append_assoc] at h
  exact path h
theorem resetH (v : Bool) (n : Nat) (R : List Bool) :
    Path v (H (n+1) (false::R)) (A 0 (Z (5*n)++(w "001000"++R))) := by
  have h := join0 (enterH v n R) (resetCore v (5*n+2) (false::R))
  rw [zadd,List.append_assoc] at h
  exact path h

private theorem baseE (v : Bool) (R : List Bool) :
    Path v (A 0 (w "00"++R)) (B 0 R) := by
  exact ⟨22,by cases v <;> rfl⟩
def popCost (v : Bool) := if v then 9 else 7
def AH (b : Bool) (n : Nat) (R : List Bool) : Z0 :=
  if b then H n R else A n R
private theorem popA (v b : Bool) (n : Nat) (R : List Bool) :
    Path v (A n (w "100"++b::false::R)) (AH b (n+1) R) := by
  exact ⟨popCost v,by cases v <;> cases b <;> rfl⟩
private theorem popB (v : Bool) (n : Nat) (R : List Bool) :
    Path v (B n (w "10000"++R)) (B (n+1) R) := by
  exact ⟨popCost v,by cases v <;> rfl⟩
private theorem popARoot (v : Bool) (n : Nat) :
    Path v (A n (w "100")) (A (n+1) []) := by
  exact ⟨popCost v,by cases v <;> rfl⟩
private theorem popBRoot (v : Bool) (n : Nat) :
    Path v (B n (w "1000")) (B (n+1) []) := by
  exact ⟨popCost v,by cases v <;> rfl⟩

def Digit (v : Bool) (n : Nat) : Prop :=
  ∀ b R, Path v (A 0 (Z (5*n)++(w "000"++b::false::R))) (AH b (n+1) R)
def End00 (v : Bool) (n : Nat) : Prop :=
  ∀ R, Path v (A 0 (Z (5*n)++(w "00"++R))) (B n R)

private theorem lowNext (v : Bool) (n : Nat) (d : Digit v n) (R : List Bool) :
    Path v (A 0 (Z (5*(n+1))++R)) (A (n+1) R) := by
  rw [show 5*(n+1)=5*n+5 by omega,zadd,List.append_assoc]
  exact d false R

private theorem endNext (v : Bool) (n : Nat) (d : Digit v n) (e : End00 v n) :
    End00 v (n+1) := by
  intro R
  exact trans (trans (trans (trans (trans
    (lowNext v n d (w "00"++R))
    (resetA v n (false::R)))
    (d true (w "00"++R)))
    (resetH v n (false::R)))
    (e (w "10000"++R)))
    (popB v n R)

private theorem digitFromEnd (v : Bool) (n : Nat) (e : End00 v n)
    (low : ∀ R, Path v (A 0 (Z (5*n)++R)) (A n R)) :
    Digit v n := by
  intro b R
  exact trans (trans (trans
    (e (false::b::false::R))
    (resetB v n (b::false::R)))
    (low (w "100"++b::false::R)))
    (popA v b n R)

/-- Mutually inductive five-bit drain, preserving an arbitrary right tail. -/
theorem drain (v : Bool) (n : Nat) : Digit v n ∧ End00 v n := by
  induction n with
  | zero =>
    have e : End00 v 0 := baseE v
    exact ⟨digitFromEnd v 0 e (by intro R; exact ⟨0,rfl⟩),e⟩
  | succ n ih =>
    have e := endNext v n ih.1 ih.2
    exact ⟨digitFromEnd v (n+1) e (lowNext v n ih.1),e⟩

theorem lowAll (v : Bool) (n : Nat) (R : List Bool) :
    Path v (A 0 (Z (5*n)++R)) (A n R) := by
  cases n with
  | zero => exact ⟨0,rfl⟩
  | succ n => exact lowNext v n (drain v n).1 R

def family (n : Nat) := B n []
theorem growth (v : Bool) (n : Nat) :
    ∃ t, 0<t ∧ run0 (table v) t (family n) = some (family (n+1)) := by
  have h := resetBRoot v n
  have h' : Path v (A 0 (Z (5*n)++w "100")) (family (n+1)) := by
    exact trans (trans (trans (trans (trans (trans
      (lowAll v n (w "100"))
      (popARoot v n))
      (resetARoot v n))
      ((drain v n).1 true [false]))
      (resetH v n []))
      ((drain v n).2 (w "1000")))
      (popBRoot v n)
  obtain ⟨t,ht⟩ := h'
  exact ⟨5+((5*n+3)+4)+t,by omega,join0 h ht⟩
private theorem entry (v : Bool) : run0 (table v) 13 ⟨0,[],[]⟩ = some (family 0) := by
  cases v <;> rfl
noncomputable def cost (v : Bool) (n : Nat) : Nat := Classical.choose (growth v n)
theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) family 13 (cost v) (entry v)
    (fun n => (Classical.choose_spec (growth v n)).1)
    (fun n => (Classical.choose_spec (growth v n)).2) m hm
end BB6.Agent29D116FiveBlock

namespace BB6.Agent29D116FiveBlockRE
open BB6Coverage
def table := BB6.Agent29D116FiveBlock.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent29D116FiveBlock.never false m hm
#print axioms never
end BB6.Agent29D116FiveBlockRE

namespace BB6.Agent29D116FiveBlockRF
open BB6Coverage
def table := BB6.Agent29D116FiveBlock.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent29D116FiveBlock.never true m hm
#print axioms never
end BB6.Agent29D116FiveBlockRF
