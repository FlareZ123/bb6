import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent29D116FiveBlockLF
open BB6Coverage BB6Coverage.Agent31Pump Lean
syntax "w" str : term
macro_rules
  | `(w $s:str) => do
    let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else `(false)
    `([$xs.toArray,*])

def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => some (some ⟨true,false,5⟩)
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨true,true,0⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true => none
  | 3, false => some (some ⟨false,false,3⟩)
  | 3, true => some (some ⟨true,false,4⟩)
  | 4, false => some (some ⟨true,true,5⟩)
  | 4, true => some (some ⟨false,false,4⟩)
  | 5, false => some (some ⟨true,false,0⟩)
  | 5, true => some (some ⟨false,true,5⟩)
  | _, _ => none

abbrev Z (n : Nat) := rep [false] n
abbrev O (n : Nat) := rep [true] n
def A (n : Nat) (R L : List Bool) : Z0 :=
  ⟨2,false::(O (5*n+4)++false::L),R⟩
def B (n : Nat) (R L : List Bool) : Z0 :=
  ⟨2,false::(O (5*n+6)++false::L),R⟩
def E (L R : List Bool) : Z0 := ⟨4,L,R⟩
def F (L R : List Bool) : Z0 := ⟨5,L,R⟩
def X (L R : List Bool) : Z0 := ⟨0,L,R⟩
def Path (a b : Z0) : Prop := ∃ k, run0 table k a = some b
theorem path {a b : Z0} {k : Nat}
    (h : run0 table k a = some b) : Path a b := ⟨k,h⟩
theorem trans {a b c : Z0} (h : Path a b) (g : Path b c) : Path a c := by
  obtain ⟨k,h⟩ := h
  obtain ⟨j,g⟩ := g
  exact path (join0 h g)

def Route (a b : List Bool → Z0) : Prop :=
  ∀ L, ∃ L', Path (a L) (b L')
theorem same {a b : List Bool → Z0} (h : ∀ L, Path (a L) (b L)) :
    Route a b := fun L => ⟨L,h L⟩
theorem comp {a b c : List Bool → Z0} (h : Route a b) (g : Route b c) :
    Route a c := by
  intro L
  obtain ⟨L',h⟩ := h L
  obtain ⟨L'',g⟩ := g L'
  exact ⟨L'',trans h g⟩

private theorem zadd (a b : Nat) : Z (a+b) = Z a++Z b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [Nat.succ_add]
    change false::Z (a+b) = false::(Z a++Z b)
    exact congrArg (List.cons false) ih
private theorem scan (n : Nat) (L R : List Bool) :
    run0 table n (E (O n++L) R) = some (E L (Z n++R)) := by
  simpa only [E,List.nil_append,Nat.one_mul] using
    sweepL table 4 [] [] [true] [false] 1 (by intro L R; rfl) n L R

/-- A and F alternate leftwards until they turn on a mismatching bit.
    The untouched finite left tail can be arbitrary, including empty. -/
def Turn (z : Z0) (R : List Bool) : Prop :=
  ∃ k L, Path z (F (true::L) (O (k+1)++R))
private theorem turnA0 (j : Nat) (L R : List Bool) :
    Turn (X (false::L) (O (j+2)++R)) R :=
  ⟨j,true::L,⟨3,rfl⟩⟩
private theorem turnAEmpty (j : Nat) (R : List Bool) :
    Turn (X [] (O (j+2)++R)) R :=
  ⟨j,[true],⟨3,rfl⟩⟩
private theorem turnStep {a b : Z0} {R : List Bool}
    (h : Path a b) (g : Turn b R) : Turn a R := by
  obtain ⟨k,L,g⟩ := g
  exact ⟨k,L,trans h g⟩
theorem turnAll (L : List Bool) :
    (∀ j R, Turn (X L (O (j+2)++R)) R) ∧
    (∀ j R, Turn (F L (O (j+2)++R)) R) := by
  induction L with
  | nil =>
    constructor
    · exact turnAEmpty
    · intro j R
      exact turnStep (b:=X [] (O ((j+1)+2)++R)) ⟨1,rfl⟩ (turnAEmpty (j+1) R)
  | cons b L ih =>
    cases b
    · constructor
      · intro j R; exact turnA0 j L R
      · intro j R
        exact turnStep (b:=X L (O ((j+1)+2)++R)) ⟨1,rfl⟩ (ih.1 (j+1) R)
    · constructor
      · intro j R
        exact turnStep (b:=F L (O ((j+1)+2)++R)) ⟨1,rfl⟩ (ih.2 (j+1) R)
      · intro j R; exact ⟨j+1,L,⟨0,rfl⟩⟩

private theorem sweepBack (k : Nat) (L R : List Bool) :
    run0 table k (F (true::L) (O k++R)) =
      some (F (true::(Z k++L)) R) := by
  simpa only [F,List.nil_append,Nat.one_mul,List.cons_append] using
    sweepR table 5 [true] [] [true] [false] 1 (by intro L R; rfl) k L R

private theorem turnEntry (L R : List Bool) :
    run0 table 3 (E (false::L) (false::R)) =
      some (F L (O 2++R)) := by rfl
private theorem finishA (L R : List Bool) :
    run0 table 6 (F (true::false::L) (w "0000"++R)) =
      some (A 0 R L) := by rfl
private theorem finishB (L R : List Bool) :
    run0 table 8 (F (true::false::L) (w "001000"++R)) =
      some (B 0 R L) := by rfl

private theorem exitA (L R : List Bool) :
    ∃ L', Path (E (false::L) (Z 5++R)) (A 0 R L') := by
  have he := turnEntry L (w "0000"++R)
  obtain ⟨k,M,h⟩ := (turnAll L).2 0 (w "0000"++R)
  exact ⟨Z k++M,trans (trans (path he) h)
    (path (join0 (sweepBack (k+1) M (w "0000"++R)) (finishA (Z k++M) R)))⟩

private theorem exitB (L R : List Bool) :
    ∃ L', Path (E (false::L) (w "0001000"++R)) (B 0 R L') := by
  have he := turnEntry L (w "001000"++R)
  obtain ⟨k,M,h⟩ := (turnAll L).2 0 (w "001000"++R)
  exact ⟨Z k++M,trans (trans (path he) h)
    (path (join0 (sweepBack (k+1) M (w "001000"++R)) (finishB (Z k++M) R)))⟩

private theorem enterB (n : Nat) (L R : List Bool) :
    run0 table 4 (B n (false::R) L) =
      some (E (O (5*n+5)++false::L) (w "100"++R)) := by rfl
private theorem enterBRoot (n : Nat) (L : List Bool) :
    run0 table 4 (B n [] L) =
      some (E (O (5*n+5)++false::L) (w "100")) := by rfl
private theorem enterA (n : Nat) (L R : List Bool) :
    run0 table 4 (A (n+1) (false::R) L) =
      some (E (O (5*n+8)++false::L) (w "100"++R)) := by rfl
private theorem enterARoot (n : Nat) (L : List Bool) :
    run0 table 4 (A (n+1) [] L) =
      some (E (O (5*n+8)++false::L) (w "100")) := by rfl
private theorem resetCore (a : Nat) (L R : List Bool) :
    ∃ L', Path (E (O (a+5)++false::L) (w "100"++R))
      (A 0 (Z a++(w "100"++R)) L') := by
  have h := scan (a+5) (false::L) (w "100"++R)
  rw [show a+5=5+a by omega,zadd,List.append_assoc] at h
  obtain ⟨L',g⟩ := exitA L (Z a++(w "100"++R))
  rw [show 5+a=a+5 by omega] at h
  exact ⟨L',trans (path h) g⟩

theorem resetB (n : Nat) (R : List Bool) :
    Route (B n (false::R)) (A 0 (Z (5*n)++(w "100"++R))) := by
  intro L
  obtain ⟨L',g⟩ := resetCore (5*n) L R
  exact ⟨L',trans (path (enterB n L R)) g⟩

theorem resetA (n : Nat) (R : List Bool) :
    Route (A (n+1) (false::R)) (A 0 (Z (5*n)++(w "000100"++R))) := by
  intro L
  obtain ⟨L',g⟩ := resetCore (5*n+3) L R
  rw [zadd,List.append_assoc] at g
  exact ⟨L',trans (path (enterA n L R)) g⟩

private theorem resetARoot (n : Nat) :
    Route (A (n+1) []) (A 0 (Z (5*n)++w "000100")) := by
  intro L
  obtain ⟨L',g⟩ := resetCore (5*n+3) L []
  rw [zadd,List.append_assoc] at g
  exact ⟨L',trans (path (enterARoot n L)) g⟩

private theorem baseE (R : List Bool) :
    Route (A 0 (w "00"++R)) (B 0 R) := by
  intro L
  have h : run0 table 4 (A 0 (w "00"++R) L) =
      some (E (O 3++false::L) (w "1000"++R)) := by rfl
  have g := scan 3 (false::L) (w "1000"++R)
  obtain ⟨L',p⟩ := exitB L R
  exact ⟨L',trans (path (join0 h g)) p⟩

private theorem popA (n : Nat) (R : List Bool) :
    Route (A n (w "10000"++R)) (A (n+1) R) := same (fun L => ⟨9,rfl⟩)
private theorem popB (n : Nat) (R : List Bool) :
    Route (A n (w "1001000"++R)) (B (n+1) R) := same (fun L => ⟨11,rfl⟩)
private theorem popARoot (n : Nat) :
    Route (A n (w "100")) (A (n+1) []) := same (fun L => ⟨9,rfl⟩)
private theorem popBRoot (n : Nat) :
    Route (A n (w "100100")) (B (n+1) []) := same (fun L => ⟨11,rfl⟩)

def Low (n : Nat) : Prop :=
  ∀ R, Route (A 0 (Z (5*n)++R)) (A n R)
def End00 (n : Nat) : Prop :=
  ∀ R, Route (A 0 (Z (5*n)++(w "00"++R))) (B n R)

private theorem lowNext (n : Nat) (d : Low n) (e : End00 n) :
    Low (n+1) := by
  intro R
  rw [show 5*(n+1)=5*n+5 by omega,zadd,List.append_assoc]
  exact comp (comp (comp
    (e (w "000"++R))
    (resetB n (w "00"++R)))
    (d (w "10000"++R)))
    (popA n R)

private theorem endNext (n : Nat) (d : Low n) (e : End00 n)
    (dl : Low (n+1)) : End00 (n+1) := by
  intro R
  exact comp (comp (comp (comp (comp
    (dl (w "00"++R))
    (resetA n (false::R)))
    (e (w "01000"++R)))
    (resetB n (w "1000"++R)))
    (d (w "1001000"++R)))
    (popB n R)

theorem drain (n : Nat) : Low n ∧ End00 n := by
  induction n with
  | zero => exact ⟨by intro R; exact same (fun L => ⟨0,rfl⟩),baseE⟩
  | succ n ih =>
    have d := lowNext n ih.1 ih.2
    exact ⟨d,endNext n ih.1 ih.2 d⟩

theorem growth (n : Nat) (L : List Bool) :
    ∃ L' t, 0<t ∧ run0 table t (B n [] L) = some (B (n+1) [] L') := by
  have h := enterBRoot n L
  obtain ⟨M,g⟩ := resetCore (5*n) L []
  have h' : Route (A 0 (Z (5*n)++w "100")) (B (n+1) []) := by
    exact comp (comp (comp (comp (comp (comp
      ((drain n).1 (w "100"))
      (popARoot n))
      (resetARoot n))
      ((drain n).2 (w "0100")))
      (resetB n (w "100")))
      ((drain n).1 (w "100100")))
      (popBRoot n)
  obtain ⟨L',p⟩ := h' M
  obtain ⟨t,ht⟩ := trans g p
  exact ⟨L',4+t,by omega,join0 h ht⟩

noncomputable def tails : Nat → List Bool
  | 0 => w "011"
  | n+1 => Classical.choose (growth n (tails n))
noncomputable def family (n : Nat) := B n [] (tails n)
private theorem entry : run0 table 47 ⟨0,[],[]⟩ = some (family 0) := by rfl
private theorem growFamily (n : Nat) :
    ∃ t,0<t ∧ run0 table t (family n) = some (family (n+1)) := by
  exact Classical.choose_spec (growth n (tails n))
noncomputable def cost (n : Nat) : Nat := Classical.choose (growFamily n)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 47 cost entry
    (fun n => (Classical.choose_spec (growFamily n)).1)
    (fun n => (Classical.choose_spec (growFamily n)).2) m hm
#print axioms turnAll
#print axioms drain
#print axioms growth
#print axioms never
end BB6.Agent29D116FiveBlockLF
