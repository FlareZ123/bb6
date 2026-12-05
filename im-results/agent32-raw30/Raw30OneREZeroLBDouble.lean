import SweepPumping
import SparseBlankDelay
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30OneREZeroLBDouble
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

/-- F0 is the only parameter; A1 is unassigned throughout. -/
def machine (f : Option (Option Move)) : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,1⟩)
  | 4,false => some (some ⟨false,false,1⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => f
  | 5,true => some (some ⟨true,true,3⟩)
  | _,_ => none

def table : PartialMachine := machine none

def B (L R : List Bool) : Z0 := ⟨1,L,R⟩
def F (L R : List Bool) : Z0 := ⟨5,L,R⟩
def O (n : Nat) : List Bool := rep [true] n

theorem oadd (a b : Nat) : O (a+b) = O a ++ O b := by
  induction a with
  | zero => simp [O,rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    simp only [O,rep,List.cons_append,List.nil_append] at *
    rw [ih]

theorem osucc (n : Nat) : O (n+1) = true::O n := rfl
theorem otwo (n : Nat) : O (n+2) = true::true::O n := rfl

theorem rstep (f : Option (Option Move)) (L R : List Bool) :
    run0 (machine f) 3 (B (false::L) (false::true::R)) =
      some (B (false::true::L) (false::R)) := rfl

theorem rfirst (f : Option (Option Move)) (R : List Bool) :
    run0 (machine f) 3 (B [] (false::true::R)) =
      some (B [false,true] (false::R)) := rfl

theorem rscan (f : Option (Option Move)) (n : Nat) (L R : List Bool) :
    run0 (machine f) (3*n) (B (false::L) (false::(O n++R))) =
      some (B (false::(O n++L)) (false::R)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (rstep f L (O n++R)) (ih (true::L))
    have he : O n ++ true::L = O (n+1)++L := by
      rw [oadd]
      simp only [O,rep,List.append_nil,List.singleton_append,List.append_assoc]
    simpa only [osucc,List.cons_append,he,show 3*(n+1)=3+3*n by omega] using h

theorem rstart (f : Option (Option Move)) (n : Nat) (R : List Bool) :
    run0 (machine f) (3*(n+1)) (B [] (false::(O (n+1)++R))) =
      some (B (false::O (n+1)) (false::R)) := by
  have h := join0 (rfirst f (O n++R)) (rscan f n [true] R)
  have he : O n ++ [true] = O (n+1) := by
    rw [oadd]; rfl
  simpa only [osucc,List.cons_append,he,show 3*(n+1)=3+3*n by omega] using h

theorem lstep (f : Option (Option Move)) (L R : List Bool) :
    run0 (machine f) 6 (B (true::true::L) (false::R)) =
      some (B L (false::true::true::R)) := rfl

theorem lscan (f : Option (Option Move)) (n : Nat) (L R : List Bool) :
    run0 (machine f) (6*n) (B (O (2*n)++L) (false::R)) =
      some (B L (false::(O (2*n)++R))) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (lstep f (O (2*n)++L) R) (ih (true::true::R))
    have he : O (2*n) ++ true::true::R = O (2*(n+1))++R := by
      rw [show 2*(n+1)=2*n+2 by omega,oadd]
      simp only [O,rep,List.append_nil,List.nil_append,List.append_assoc,List.cons_append]
    simpa only [show 2*(n+1)=2*n+2 by omega,otwo,List.cons_append,he,show 6*(n+1)=6+6*n by omega] using h

-- The section after sweeping all a ones has left 0 O(a).
theorem unaryBridge (f : Option (Option Move)) (L : List Bool) (pad : Bool) :
    run0 (machine f) 6 (B (false::L) (if pad then [false,false] else [false])) =
      some (B (true::true::true::L) [false]) := by
  cases pad <;> rfl

theorem pair1Bridge (f : Option (Option Move)) (L : List Bool) :
    run0 (machine f) 6 (B (false::L) [false,false,true]) =
      some (F (false::false::true::true::true::L) []) := rfl

theorem pair2Bridge (f : Option (Option Move)) (L : List Bool) :
    run0 (machine f) 10 (B (false::L) [false,false,true,true]) =
      some (B (true::true::true::L) [false,true,true]) := rfl

theorem pair3Bridge (f : Option (Option Move)) (L R : List Bool) :
    run0 (machine f) 10 (B (false::L) (false::false::true::true::true::R)) =
      some (B (true::true::true::L) (false::true::false::R)) := rfl

theorem oddFinish (f : Option (Option Move)) (R : List Bool) :
    run0 (machine f) 2 (B [true] (false::R)) =
      some (B [] (false::true::false::R)) := rfl

def rightFill (v : Bool) : Option (Option Move) := some (some ⟨v,true,0⟩)

theorem rightBridge (v : Bool) (L : List Bool) :
    run0 (machine (rightFill v)) (if v then 22 else 58) (F (false::false::L) []) =
      some (B L (false::true::false::O (if v then 4 else 6))) := by
  cases v <;> rfl

def U (a : Nat) (pad : Bool) : Z0 :=
  B [] (false::(O a ++ if pad then [false] else []))
def P (a b : Nat) : Z0 := B [] (false::(O a ++ false::O b))
def Q (a : Nat) : Z0 := F (false::false::O a) []

theorem unaryOdd (f : Option (Option Move)) (k : Nat) (pad : Bool) :
    run0 (machine f) (12*k+21) (U (2*k+1) pad) = some (U (2*k+4) false) := by
  have h1 := rstart f (2*k) (if pad then [false] else [])
  have h2 := unaryBridge f (O (2*k+1)) pad
  have h1' : run0 (machine f) (3*(2*k+1)) (U (2*k+1) pad) =
      some (B (false::O (2*k+1)) (if pad then [false,false] else [false])) := by
    cases pad <;> simpa [U] using h1
  have h := join0 h1' h2
  have h3 := lscan f (k+2) [] []
  have he : true::true::true::O (2*k+1) = O (2*(k+2))++[] := by
    rw [List.append_nil,show 2*(k+2)=2*k+1+3 by omega]
    rfl
  rw [he] at h
  have g := join0 h h3
  simpa [U,List.append_nil,show 2*(k+2)=2*k+4 by omega,show 3*(2*k+1)+6+6*(k+2)=12*k+21 by omega] using g

theorem unaryEven (f : Option (Option Move)) (k : Nat) (pad : Bool) :
    run0 (machine f) (12*k+38) (U (2*k+4) pad) = some (P 1 (2*k+6)) := by
  have h1 := rstart f (2*k+3) (if pad then [false] else [])
  have h2 := unaryBridge f (O (2*k+4)) pad
  have h1' : run0 (machine f) (3*(2*k+4)) (U (2*k+4) pad) =
      some (B (false::O (2*k+4)) (if pad then [false,false] else [false])) := by
    cases pad <;> simpa [U,show 2*k+3+1=2*k+4 by omega] using h1
  have h := join0 h1' h2
  have h3 := lscan f (k+3) [true] []
  have he : true::true::true::O (2*k+4) = O (2*(k+3))++[true] := by
    rw [← show O 1=[true] by rfl,← oadd,show 2*(k+3)+1=2*k+4+3 by omega]
    rfl
  rw [he] at h
  have g := join0 h h3
  have h4 := oddFinish f (O (2*(k+3))++[])
  have j := join0 g h4
  simpa only [P,O,rep,List.nil_append,List.append_nil,List.cons_append,
    show 2*(k+3)=2*k+6 by omega,show 3*(2*k+4)+6+6*(k+3)+2=12*k+38 by omega] using j

theorem pairOne (f : Option (Option Move)) (k : Nat) :
    run0 (machine f) (6*k+9) (P (2*k+1) 1) = some (Q (2*k+4)) := by
  have h1 := rstart f (2*k) [false,true]
  have h2 := pair1Bridge f (O (2*k+1))
  have g := join0 h1 h2
  simpa only [P,Q,O,rep,List.nil_append,List.append_nil,List.cons_append,show 3*(2*k+1)+6=6*k+9 by omega] using g

theorem pairTwo (f : Option (Option Move)) (k : Nat) :
    run0 (machine f) (12*k+25) (P (2*k+1) 2) = some (U (2*k+6) false) := by
  have h1 := rstart f (2*k) [false,true,true]
  have h2 := pair2Bridge f (O (2*k+1))
  have h := join0 h1 h2
  have he : true::true::true::O (2*k+1) = O (2*(k+2))++[] := by
    rw [List.append_nil,show 2*(k+2)=2*k+1+3 by omega]; rfl
  rw [he] at h
  have h3 := lscan f (k+2) [] [true,true]
  have g := join0 h h3
  have he2 : O (2*(k+2))++[true,true] = O (2*k+6) := by
    rw [← show O 2=[true,true] by rfl,← oadd,show 2*(k+2)+2=2*k+6 by omega]
  rw [he2] at g
  simpa [U,P,O,rep,List.nil_append,List.append_nil,List.cons_append,
    show 3*(2*k+1)+10+6*(k+2)=12*k+25 by omega] using g

theorem pairMore (f : Option (Option Move)) (k b : Nat) :
    run0 (machine f) (12*k+25) (P (2*k+1) (b+3)) = some (P (2*k+5) b) := by
  have h1 := rstart f (2*k) (false::O (b+3))
  have h2 := pair3Bridge f (O (2*k+1)) (O b)
  have h := join0 h1 h2
  have he : true::true::true::O (2*k+1) = O (2*(k+2))++[] := by
    rw [List.append_nil,show 2*(k+2)=2*k+1+3 by omega]; rfl
  rw [he] at h
  have h3 := lscan f (k+2) [] (true::false::O b)
  have g := join0 h h3
  have he2 : O (2*(k+2))++true::false::O b = O (2*k+5)++false::O b := by
    rw [show 2*k+5=2*(k+2)+1 by omega,oadd]
    simp only [O,rep,List.nil_append,List.append_nil,List.append_assoc,List.cons_append]
  rw [he2] at g
  simpa only [P,O,rep,List.nil_append,List.append_nil,List.cons_append,
    show 3*(2*k+1)+10+6*(k+2)=12*k+25 by omega] using g

theorem rightReturn (v : Bool) (k : Nat) :
    run0 (machine (rightFill v)) ((if v then 22 else 58)+6*(k+2))
      (Q (2*k+4)) = some (P (2*k+5) (if v then 4 else 6)) := by
  have h1 := rightBridge v (O (2*k+4))
  have h2 := lscan (rightFill v) (k+2) [] (true::false::O (if v then 4 else 6))
  have he : O (2*(k+2))++[] = O (2*k+4) := by
    rw [List.append_nil,show 2*(k+2)=2*k+4 by omega]
  rw [he] at h2
  have g := join0 h1 h2
  have he2 : O (2*(k+2))++true::false::O (if v then 4 else 6) =
      O (2*k+5)++false::O (if v then 4 else 6) := by
    rw [show 2*k+5=2*(k+2)+1 by omega,oadd]
    simp only [O,rep,List.nil_append,List.append_nil,List.append_assoc,List.cons_append]
  rw [he2] at g
  exact g

/-- A closed grammar of section configurations. pair k b stores
    2*k+1 ones, a separator, then b+1 ones. even k stores 2*k+4 ones. -/
inductive Section where
  | odd (k : Nat) (pad : Bool)
  | even (k : Nat) (pad : Bool)
  | pair (k b : Nat)
  | query (k : Nat)
  deriving DecidableEq, Repr

def conf : Section → Z0
  | .odd k pad => U (2*k+1) pad
  | .even k pad => U (2*k+4) pad
  | .pair k b => P (2*k+1) (b+1)
  | .query k => Q (2*k+4)

/-- All pre-query sections, independent of F0's value. -/
def pre : Section → Option (Nat × Section)
  | .odd k _ => some (12*k+21,.even k false)
  | .even k _ => some (12*k+38,.pair 0 (2*k+5))
  | .pair k 0 => some (6*k+9,.query k)
  | .pair k 1 => some (12*k+25,.even (k+1) false)
  | .pair k 2 => some (12*k+25,.odd (k+2) true)
  | .pair k (b+3) => some (12*k+25,.pair (k+2) b)
  | .query _ => none

theorem preSound (f : Option (Option Move)) (s : Section) :
    ∀ c s', pre s = some (c,s') → run0 (machine f) c (conf s) = some (conf s') := by
  intro c s' h
  cases s with
  | odd k pad =>
    simp [pre] at h
    obtain ⟨rfl,rfl⟩ := h
    exact unaryOdd f k pad
  | even k pad =>
    simp [pre] at h
    obtain ⟨rfl,rfl⟩ := h
    exact unaryEven f k pad
  | query k => simp [pre] at h
  | pair k b =>
    match b with
    | 0 =>
      simp [pre] at h
      obtain ⟨rfl,rfl⟩ := h
      exact pairOne f k
    | 1 =>
      simp [pre] at h
      obtain ⟨rfl,rfl⟩ := h
      simpa only [conf,show 2*(k+1)+4=2*k+6 by omega] using pairTwo f k
    | 2 =>
      simp [pre] at h
      obtain ⟨rfl,rfl⟩ := h
      have g := pairMore f k 0
      simpa [conf,P,U,O,rep,List.nil_append,List.append_nil,List.cons_append,
        show 2*(k+2)=2*k+4 by omega] using g
    | b+3 =>
      simp [pre] at h
      obtain ⟨rfl,rfl⟩ := h
      simpa only [conf,show 2*(k+2)+1=2*k+5 by omega,
        show b+3+1=b+1+3 by omega] using pairMore f k (b+1)

theorem prePositive (s : Section) (c : Nat) (s' : Section)
    (h : pre s = some (c,s')) : 0<c := by
  cases s with
  | odd k pad => simp [pre] at h; omega
  | even k pad => simp [pre] at h; omega
  | query k => simp [pre] at h
  | pair k b =>
    match b with
    | 0 => simp [pre] at h; omega
    | 1 => simp [pre] at h; omega
    | 2 => simp [pre] at h; omega
    | b+3 => simp [pre] at h; omega

def walk : Nat → Section → Option (Nat × Section)
  | 0,s => some (0,s)
  | n+1,s => do
    let (c,s') ← pre s
    let (d,s'') ← walk n s'
    pure (c+d,s'')

theorem walkSound (f : Option (Option Move)) (n : Nat) (s : Section) :
    ∀ c s', walk n s = some (c,s') →
      run0 (machine f) c (conf s) = some (conf s') := by
  induction n generalizing s with
  | zero =>
    intro c s' h
    simp [walk] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | succ n ih =>
    intro c s' h
    cases hp : pre s with
    | none => simp [walk,hp] at h
    | some a =>
      rcases a with ⟨x,u⟩
      cases hw : walk n u with
      | none => simp [walk,hp,hw] at h
      | some b =>
        rcases b with ⟨y,v⟩
        simp [walk,hp,hw] at h
        obtain ⟨rfl,rfl⟩ := h
        exact join0 (preSound f s x u hp) (ih u y v hw)

theorem seed (f : Option (Option Move)) :
    run0 (machine f) 19 ⟨0,[],[]⟩ = some (conf (.even 0 false)) := rfl

theorem pretrace : walk 121 (.even 0 false) = some (36824,.query 74) := by decide +kernel

theorem firstHole : run0 table 36843 ⟨0,[],[]⟩ = some (Q 152) := by
  have h := join0 (seed none) (walkSound none 121 (.even 0 false) 36824 (.query 74) pretrace)
  rw [show 19+36824=36843 by omega] at h
  exact h

def advance (v : Bool) (s : Section) : Nat × Section :=
  match s with
  | .query k => ((if v then 22 else 58)+6*(k+2),.pair (k+2) (if v then 3 else 5))
  | s => (pre s).getD (0,s)

theorem advanceSound (v : Bool) (s : Section) :
    run0 (machine (rightFill v)) (advance v s).1 (conf s) =
      some (conf (advance v s).2) := by
  cases s with
  | query k =>
    cases v with
    | false => simpa [advance,conf,show 2*(k+2)+1=2*k+5 by omega] using (rightReturn false k)
    | true => simpa [advance,conf,show 2*(k+2)+1=2*k+5 by omega] using (rightReturn true k)
  | odd k pad => exact unaryOdd (rightFill v) k pad
  | even k pad => exact unaryEven (rightFill v) k pad
  | pair k b =>
    match b with
    | 0 => exact preSound _ _ _ _ (by rfl : pre (.pair k 0) = some (6*k+9,.query k))
    | 1 => exact preSound _ _ _ _ (by rfl : pre (.pair k 1) = some (12*k+25,.even (k+1) false))
    | 2 => exact preSound _ _ _ _ (by rfl : pre (.pair k 2) = some (12*k+25,.odd (k+2) true))
    | b+3 => exact preSound _ _ _ _ (by rfl : pre (.pair k (b+3)) = some (12*k+25,.pair (k+2) b))

theorem advancePositive (v : Bool) (s : Section) : 0 < (advance v s).1 := by
  cases s with
  | query k => cases v <;> simp [advance] <;> omega
  | odd k pad => simp [advance,pre] <;> omega
  | even k pad => simp [advance,pre] <;> omega
  | pair k b =>
    match b with
    | 0 => simp [advance,pre] <;> omega
    | 1 => simp [advance,pre] <;> omega
    | 2 => simp [advance,pre] <;> omega
    | b+3 => simp [advance,pre] <;> omega

def orbit (v : Bool) : Nat → Section
  | 0 => .even 0 false
  | n+1 => (advance v (orbit v n)).2

theorem orbitStep (v : Bool) (n : Nat) :
    run0 (machine (rightFill v)) (advance v (orbit v n)).1 (conf (orbit v n)) =
      some (conf (orbit v (n+1))) := advanceSound v (orbit v n)

/-- For non-right-A fills, A can only be entered on a zero. The second
    clause is needed only for a left move into A: every entry into F then
    comes from E1, which writes zero immediately left of the new head. -/
def Good (mv : Move) (z : Z0) : Prop :=
  (z.q = 0 → z.l.headD false = false) ∧
  (mv.next = 0 → z.q = 5 → z.l.tail.headD false = false)

theorem knownStep (f : Option (Option Move)) (q : Fin 6) (b : Bool)
    (L R : List Bool) (t : Move)
    (ht : machine f (q,b) = some (some t)) (hb : L.headD false=b) :
    step0 (machine f) ⟨q,L,R⟩ = some (move0 t ⟨q,L,R⟩) := by
  simp only [step0,hb,ht,Option.bind_some,id_eq,Option.map_some]

theorem localStep (mv : Move) (hd : mv.next ≠ 0 ∨ mv.right = false)
    (z : Z0) (hg : Good mv z) :
    ∃ z', step0 (machine (some (some mv))) z = some z' ∧ Good mv z' := by
  rcases z with ⟨q,L,R⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases hb : L.headD false
  · refine ⟨_,knownStep _ 0 false L R ⟨true,true,1⟩ (by rfl) hb,?_⟩
    simp [Good,move0]
  · have h := hg.1 rfl
    rw [hb] at h
    contradiction
  · refine ⟨_,knownStep _ 1 false L R ⟨true,true,2⟩ (by rfl) hb,?_⟩
    simp [Good,move0]
  · refine ⟨_,knownStep _ 1 true L R ⟨true,false,4⟩ (by rfl) hb,?_⟩
    simp [Good,move0]
  · refine ⟨_,knownStep _ 2 false L R ⟨false,true,3⟩ (by rfl) hb,?_⟩
    simp [Good,move0]
  · refine ⟨_,knownStep _ 2 true L R ⟨true,true,4⟩ (by rfl) hb,?_⟩
    simp [Good,move0]
  · refine ⟨_,knownStep _ 3 false L R ⟨true,false,1⟩ (by rfl) hb,?_⟩
    simp [Good,move0]
  · refine ⟨_,knownStep _ 3 true L R ⟨false,false,1⟩ (by rfl) hb,?_⟩
    simp [Good,move0]
  · refine ⟨_,knownStep _ 4 false L R ⟨false,false,1⟩ (by rfl) hb,?_⟩
    simp [Good,move0]
  · refine ⟨_,knownStep _ 4 true L R ⟨false,true,5⟩ (by rfl) hb,?_⟩
    simp [Good,move0]
  · refine ⟨_,knownStep _ 5 false L R mv (by rfl) hb,?_⟩
    rcases hd with h|h
    · cases hr : mv.right <;> simp [Good,move0,h,hr]
    · simp only [Good,move0,h,Bool.false_eq_true,ite_false]
      constructor
      · exact fun hn => hg.2 hn rfl
      · intro hn h5
        rw [hn] at h5
        contradiction
  · refine ⟨_,knownStep _ 5 true L R ⟨true,true,3⟩ (by rfl) hb,?_⟩
    simp [Good,move0]

def localOrbit (mv : Move) : Nat → Z0
  | 0 => ⟨0,[],[]⟩
  | n+1 => (step0 (machine (some (some mv))) (localOrbit mv n)).getD (localOrbit mv n)

theorem localInvariant (mv : Move) (hd : mv.next ≠ 0 ∨ mv.right = false)
    (n : Nat) : Good mv (localOrbit mv n) := by
  induction n with
  | zero => simp [Good,localOrbit]
  | succ n ih =>
    obtain ⟨z,hz,hg⟩ := localStep mv hd (localOrbit mv n) ih
    simpa only [localOrbit,hz,Option.getD_some] using hg

theorem localGrowth (mv : Move) (hd : mv.next ≠ 0 ∨ mv.right = false) (n : Nat) :
    run0 (machine (some (some mv))) 1 (localOrbit mv n) = some (localOrbit mv (n+1)) := by
  obtain ⟨z,hz,hg⟩ := localStep mv hd (localOrbit mv n) (localInvariant mv hd n)
  simp only [run0,hz,Option.bind_some,localOrbit,Option.getD_some]

theorem rightNever (v : Bool) (m : Machine) (hm : compatible (machine (rightFill v)) m) :
    NeverHalts m :=
  never_of_growth (machine (rightFill v)) (fun k => conf (orbit v k))
    19 (fun k => (advance v (orbit v k)).1) (seed (rightFill v))
    (fun k => advancePositive v (orbit v k)) (orbitStep v) m hm

theorem localNever (mv : Move) (hd : mv.next ≠ 0 ∨ mv.right = false)
    (m : Machine) (hm : compatible (machine (some (some mv))) m) : NeverHalts m :=
  never_of_growth (machine (some (some mv))) (localOrbit mv) 0 (fun _ => 1)
    rfl (by intro k; decide) (localGrowth mv hd) m hm

theorem movingNever (mv : Move) (m : Machine) (hm : compatible (machine (some (some mv))) m) :
    NeverHalts m := by
  rcases mv with ⟨w,r,q⟩
  by_cases hq : q=0
  · subst q
    cases r
    · exact localNever ⟨w,false,0⟩ (Or.inr rfl) m hm
    · exact rightNever w m hm
  · exact localNever ⟨w,r,q⟩ (Or.inl hq) m hm

theorem fillCompatible (f : Option Move) (m : Machine) (hm : compatible table m)
    (hf : m (5,false) = f) : compatible (machine (some f)) m := by
  intro s t ht
  by_cases h : s = ((5 : Fin 6),false)
  · subst s
    change some f = some t at ht
    cases ht
    exact hf
  · apply hm s t
    have he : machine (some f) s = table s := by
      rcases s with ⟨q,b⟩
      have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b
      all_goals first | rfl | exact False.elim (h rfl)
    rw [← he]
    exact ht

theorem reached (m : Machine) (hm : compatible table m) :
    ∃ c : Config, run m 36843 blank = some c ∧ readSlot c = (5,false) := by
  open BB6Coverage.Agent50Zipper in
  have hz : (zrun table 36843 start).map project = some (Q 152) :=
    (run_project table 36843 start).trans firstHole
  cases h : zrun table 36843 start with
  | none => simp [h] at hz
  | some z =>
    have hp : project z = Q 152 := by simpa [h] using hz
    have hr := zrun_sound table m hm 36843 start z h
    rw [start_embed] at hr
    refine ⟨embed z,hr,?_⟩
    rw [read_embed]
    exact congrArg (fun v : Z0 => (v.q,v.l.headD false)) hp

theorem halterExact (m : Machine) (hm : compatible table m)
    (k : Nat) (hk : HaltsAfter m k) : k = 36843 := by
  cases ht : m (5,false) with
  | none =>
    obtain ⟨c,hc,hs⟩ := reached m hm
    have hn : HaltsAfter m 36843 := by
      constructor
      · simp [hc]
      · rw [run,hc]; simp only [Option.bind_some,rawStep,hs,ht,Option.map_none]
    exact halting_time_unique m k 36843 hk hn
  | some mv =>
    have h := movingNever mv m (fillCompatible (some mv) m hm ht) (k+1)
    rw [hk.2] at h
    exact False.elim (Bool.noConfusion h)

theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 24000000 m := by
  intro k d hk hd
  have he := halterExact m hm k hk
  obtain ⟨s,hp⟩ := (mem_delays_iff (firstOne_terminal table (by rfl) m hm)).mp hd
  have h5 := terminal_delay_le_five hp
  omega

theorem cover : Cover (WeightedBound 24000000) table := Cover.leaf table safe

#print axioms firstHole
#print axioms orbitStep
#print axioms advancePositive
#print axioms localGrowth
#print axioms rightNever
#print axioms localNever
#print axioms movingNever
#print axioms halterExact
#print axioms safe
#print axioms cover
end BB6.Agent32Raw30OneREZeroLBDouble
