import Raw56LEStutterCover

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent11Raw56.LE22934
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent4Raw56.LEStutter

/-- 1RB0RF_1RC1RB_0RD1RA_1LD1LE_1RC0LE_---0RD. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,true,2⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,true => some (some ⟨false,true,3⟩)
  | _,_ => none

abbrev p := table
abbrev one : List Bool := [true]
abbrev zero : List Bool := [false]
abbrev tri : List Bool := [true,true,true]
abbrev ztri : List Bool := [false,false,false]
abbrev O (n : Nat) := rep one n
abbrev Zs (n : Nat) := rep zero n
abbrev T (n : Nat) := rep tri n
abbrev U (n : Nat) := rep ztri n
abbrev P : List Bool := [true,false,true]

def atC (L R : List Bool) : Z0 := ⟨2,R.headD false :: L,R.tail⟩
def atB (L R : List Bool) : Z0 := ⟨1,R.headD false :: L,R.tail⟩
def c (L R : List Bool) : Z0 := ⟨2,true :: L,R⟩
def S : Nat → List Bool
  | 0 => tri
  | n+1 => true::true::false::S n

theorem rep_add (W : List Bool) (n m : Nat) : rep W (n+m) = rep W n ++ rep W m := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [Nat.succ_add]; simp only [rep,ih,List.append_assoc]

theorem triples (b : Bool) (n : Nat) : rep [b,b,b] n = rep [b] (3*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change [b,b,b] ++ rep [b,b,b] n = rep [b] (3*(n+1))
    rw [ih,show 3*(n+1)=3+3*n by omega,rep_add]
    rfl

theorem scan3 (L R : List Bool) : run0 p 5 (c L (tri++R)) = some (c (P++L) R) := by rfl

theorem scan (n : Nat) (R : List Bool) :
    run0 p (5*(n+1)) (c [true,true] (T (n+1)++R)) = some (c (true::false::S n) R) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (ih (tri++R)) (scan3 (true::false::S n) R)
    rw [show 5*(n+1+1)=5*(n+1)+5 by omega]
    rw [show T (n+1+1)=T (n+1)++tri by exact rep_add tri (n+1) 1]
    simpa only [List.append_assoc,P,S,List.cons_append,List.nil_append] using h

theorem bscan (m : Nat) (L R : List Bool) :
    run0 p (m+1) (atB L (O m++false::R)) = some (atC (O (m+1)++L) R) := by
  induction m generalizing L with
  | zero => rfl
  | succ m ih =>
    have h0 : run0 p 1 (atB L (O (m+1)++false::R)) = some (atB (true::L) (O m++false::R)) := by
      cases m <;> rfl
    have h := join0 h0 (ih (true::L))
    rw [show m+1+1=1+(m+1) by omega]
    have he : O (1+(m+1)) = O (m+1)++one := by
      change rep [true] (1+(m+1)) = rep [true] (m+1)++[true]
      rw [show 1+(m+1)=(m+1)+1 by omega,rep_add]; rfl
    rw [he]
    simpa only [List.append_assoc,one,List.cons_append,List.nil_append] using h

theorem crossToZero (m : Nat) (L R : List Bool) :
    run0 p (m+3) (c L (false::(O m++false::R))) = some (atC (O (m+3)++L) R) := by
  have h0 : run0 p 2 (c L (false::(O m++false::R))) = some (atB (true::true::L) (O m++false::R)) := by
    cases m <;> rfl
  have h := join0 h0 (bscan m (true::true::L) R)
  rw [show m+3=2+(m+1) by omega]
  have he : O (2+(m+1)) = O (m+1)++O 2 := by
    change rep [true] (2+(m+1)) = rep [true] (m+1)++rep [true] 2
    rw [show 2+(m+1)=(m+1)+2 by omega,rep_add]
  rw [he]
  simpa only [List.append_assoc,rep,List.cons_append,List.nil_append] using h

theorem erase (n : Nat) (L R : List Bool) :
    run0 p n ⟨4,O n++L,R⟩ = some ⟨4,L,Zs n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h0 : run0 p 1 ⟨4,O (n+1)++L,R⟩ = some ⟨4,O n++L,false::R⟩ := by rfl
    have h := join0 h0 (ih (false::R))
    have he : Zs (n+1) = Zs n++zero := by exact rep_add zero n 1
    rw [he]
    rw [show n+1=1+n by omega] at h0 ⊢
    rw [show 1+n=n+1 by omega]
    simpa only [List.append_assoc,zero,List.cons_append,List.nil_append,show 1+n=n+1 by omega] using h

theorem turn (a : Nat) (L R : List Bool) :
    run0 p (a+5) (atC (O (a+1)++false::L) (false::false::R)) =
      some (atC (true::L) (Zs a++tri++R)) := by
  have h0 : run0 p 4 (atC (O (a+1)++false::L) (false::false::R)) = some ⟨4,O a++false::L,tri++R⟩ := by rfl
  have h1 := erase a (false::L) (tri++R)
  have h2 : run0 p 1 ⟨4,false::L,Zs a++tri++R⟩ = some (atC (true::L) (Zs a++tri++R)) := by rfl
  have h := join0 (join0 h0 h1) (by simpa only [List.append_assoc] using h2)
  simpa only [List.append_assoc,show 4+a+1=a+5 by omega] using h

theorem turnEnd (a : Nat) (R : List Bool) :
    run0 p (a+5) (atC (O (a+1)) (false::false::R)) =
      some (atC [true] (Zs a++tri++R)) := by
  have h0 : run0 p 4 (atC (O (a+1)) (false::false::R)) = some ⟨4,O a,tri++R⟩ := by rfl
  have h1 : run0 p a ⟨4,O a,tri++R⟩ = some ⟨4,[],Zs a++(tri++R)⟩ := by
    simpa only [List.append_nil] using erase a [] (tri++R)
  have h2 : run0 p 1 ⟨4,[],Zs a++(tri++R)⟩ = some (atC [true] (Zs a++(tri++R))) := by rfl
  simpa only [List.append_assoc,show 4+a+1=a+5 by omega] using join0 (join0 h0 h1) h2

theorem bottom (R : List Bool) :
    run0 p 25 (atC (O 4) (false::false::R)) = some (c [true,true] (T 2++R)) := by
  exact join0 (turnEnd 3 R) (by rfl : run0 p 17 (atC [true] (Zs 3++tri++R)) = some (c [true,true] (T 2++R)))

theorem unwind (n : Nat) (R : List Bool) :
    run0 p (25+7*n) (atC (true::S n) (false::false::R)) = some (c [true,true] (T (n+2)++R)) := by
  induction n generalizing R with
  | zero => exact bottom R
  | succ n ih =>
    have h0 : run0 p 7 (atC (true::S (n+1)) (false::false::R)) = some (atC (true::S n) (false::false::(tri++R))) := by
      exact turn 2 (S n) R
    have h := join0 h0 (ih (tri++R))
    rw [show 25+7*(n+1)=7+(25+7*n) by omega]
    rw [show T (n+1+2)=T (n+2)++tri by
      change rep [true,true,true] (n+1+2) = rep [true,true,true] (n+2)++[true,true,true]
      rw [show n+1+2=(n+2)+1 by omega,rep_add]; rfl]
    simpa only [List.append_assoc] using h

theorem returnFrom (n u : Nat) (R : List Bool) :
    run0 p (u+8+(25+7*n)) (atC (O (u+4)++false::S n) (false::false::R)) =
      some (c [true,true] (T (n+2)++Zs (u+1)++tri++R)) := by
  have h0 := turn (u+3) (S n) R
  have h1 := unwind n (Zs (u+1)++tri++R)
  have hz : Zs (u+3) = false::false::Zs (u+1) := by
    change rep [false] (u+3) = false::false::rep [false] (u+1)
    rw [show u+3=2+(u+1) by omega,rep_add]; rfl
  rw [hz] at h0
  have h0' : run0 p (u+8) (atC (O (u+4)++false::S n) (false::false::R)) =
      some (atC (true::S n) (false::false::(Zs (u+1)++tri++R))) := by
    simpa only [List.cons_append,List.append_assoc,show u+3+5=u+8 by omega] using h0
  simpa only [List.append_assoc] using join0 h0' h1

/-- Start a counter increment: scan the growing leading run and carry through m one triples. -/
theorem carry (n m : Nat) (R : List Bool) :
    run0 p (5*(n+1)+(3*m+3)) (c [true,true] (T (n+1)++false::(T m++false::R))) =
      some (atC (O (3*m+4)++false::S n) R) := by
  have h0 := scan n (false::(T m++false::R))
  have h1 := crossToZero (3*m) (true::false::S n) R
  have hT : T m = O (3*m) := triples true m
  rw [← hT] at h1
  have hl : O (3*m+3)++true::false::S n = O (3*m+4)++false::S n := by
    have he : O (3*m+4) = O (3*m+3)++one := by exact rep_add one (3*m+3) 1
    rw [he]
    simp only [rep,List.append_assoc,List.append_nil,List.cons_append,List.nil_append]
  rw [hl] at h1
  exact join0 h0 h1

/-- Normal binary carry: 1^m 0 rest becomes 0^m 1 rest. -/
theorem increment (n m : Nat) (R : List Bool) :
    ∃ k, 0<k ∧ run0 p k (c [true,true] (T (n+1)++false::(T m++ztri++R))) =
      some (c [true,true] (T (n+2)++false::(U m++tri++R))) := by
  have h0 := carry n m (false::false::R)
  have h1 := returnFrom n (3*m) R
  have hz : Zs (3*m+1) = false::U m := by
    change rep [false] (3*m+1) = false::rep [false,false,false] m
    rw [show 3*m+1=1+3*m by omega,rep_add,← triples false m]; rfl
  rw [hz] at h1
  refine ⟨5*(n+1)+(3*m+3)+(3*m+8+(25+7*n)),by omega,?_⟩
  simpa only [List.cons_append,List.append_assoc,List.nil_append] using join0 h0 h1

/-- A single zero followed by one shifts C right and adds a one to its left. -/
theorem cross0 (L R : List Bool) :
    run0 p 3 (atC L (false::true::R)) = some (c (true::L) R) := by rfl

/-- Fixed suffix returns, independent of the uninspected left stack. -/
theorem end4 (L : List Bool) :
    run0 p 16 (atC L (O 4)) = some (atC (true::true::L) (Zs 3++tri)) := by rfl

theorem end7 (L : List Bool) :
    run0 p 28 (atC L (O 7)) = some (atC (true::true::L) (false::false::(tri++false::tri))) := by rfl

theorem bounce (a : Nat) (L R : List Bool) :
    run0 p (a+9) (atC (O (a+1)++false::L) (tri++false::R)) =
      some (atC (true::L) (Zs (a+1)++O 4++R)) := by
  have h0 : run0 p 7 (atC (O (a+1)++false::L) (tri++false::R)) =
      some ⟨4,O (a+1)++false::L,O 4++R⟩ := by rfl
  have h1 := erase (a+1) (false::L) (O 4++R)
  have h2 : run0 p 1 ⟨4,false::L,Zs (a+1)++(O 4++R)⟩ = some (atC (true::L) (Zs (a+1)++(O 4++R))) := by rfl
  simpa only [List.append_assoc,show 7+(a+1)+1=a+9 by omega] using join0 (join0 h0 h1) h2

theorem bounceEnd (a : Nat) (L : List Bool) :
    run0 p (a+9) (atC (O (a+1)++false::L) tri) =
      some (atC (true::L) (Zs (a+1)++O 4)) := by
  have h0 : run0 p 7 (atC (O (a+1)++false::L) tri) =
      some ⟨4,O (a+1)++false::L,O 4⟩ := by rfl
  have h1 := erase (a+1) (false::L) (O 4)
  have h2 : run0 p 1 ⟨4,false::L,Zs (a+1)++O 4⟩ = some (atC (true::L) (Zs (a+1)++O 4)) := by rfl
  simpa only [List.append_assoc,show 7+(a+1)+1=a+9 by omega] using join0 (join0 h0 h1) h2

/-- Fixed suffix types of the exact binary-counter invariant. -/
inductive Suffix where
  | a | b | c | d | e
  deriving DecidableEq, Repr

def suffix : Suffix → List Bool
  | .a => [false,false,true,true,true,true]
  | .b => [false,true,true,true]
  | .c => [false,true,true,true,true]
  | .d => [false,false,true,true,true,false,true,true,true]
  | .e => [false,false,true,true,true,true,true,true,true]

theorem zeros (m k : Nat) : Zs (3*m+(k+1)) = false::(U m++Zs k) := by
  change rep [false] (3*m+(k+1)) = false::(rep [false,false,false] m++rep [false] k)
  rw [show 3*m+(k+1)=1+(3*m+k) by omega,rep_add [false] 1 (3*m+k),rep_add [false] (3*m) k,←triples false m]
  rfl

theorem zeros2 (a : Nat) : Zs (a+2) = false::false::Zs a := by
  change rep [false] (a+2) = false::false::rep [false] a
  rw [show a+2=2+a by omega,rep_add]; rfl

/-- At overflow the five terminal words cycle, sometimes adding counter bits. -/
theorem overflow_b (n m : Nat) : ∃ k, 0<k ∧
    run0 p k (c [true,true] (T (n+1)++false::(T m++suffix .b))) =
      some (c [true,true] (T (n+2)++false::(U m++suffix .c))) := by
  have h0 := carry n m tri
  have h1 := bounceEnd (3*m+3) (S n)
  have h2 := unwind n (Zs (3*m+2)++O 4)
  have hz : Zs (3*m+3+1) = false::false::Zs (3*m+2) := by
    exact zeros2 (3*m+2)
  rw [hz] at h1
  have h1' : run0 p (3*m+3+9) (atC (O (3*m+4)++false::S n) tri) =
      some (atC (true::S n) (false::false::(Zs (3*m+2)++O 4))) := by
    simpa only [List.cons_append,List.append_assoc] using h1
  have h := join0 (join0 h0 h1') h2
  have hz' : Zs (3*m+2) = false::(U m++Zs 1) := zeros m 1
  rw [hz'] at h
  refine ⟨5*(n+1)+(3*m+3)+(3*m+3+9)+(25+7*n),?_,?_⟩
  · omega
  · simpa only [suffix,List.cons_append,List.append_assoc,List.nil_append,
      show Zs 1=[false] by rfl,show Zs 2=[false,false] by rfl,
      show O 4=[true,true,true,true] by rfl,show O 7=[true,true,true,true,true,true,true] by rfl,tri] using h

theorem overflow_c (n m : Nat) : ∃ k, 0<k ∧
    run0 p k (c [true,true] (T (n+1)++false::(T m++suffix .c))) =
      some (c [true,true] (T (n+2)++false::(U m++suffix .d))) := by
  have h0 := carry n m (O 4)
  have h1 := end4 (O (3*m+4)++false::S n)
  have h2 := returnFrom n (3*m+2) (false::tri)
  have he : true::true::(O (3*m+4)++false::S n) = O (3*m+2+4)++false::S n := by
    change rep [true] 2 ++ (rep [true] (3*m+4)++false::S n) = rep [true] (3*m+2+4)++false::S n
    rw [←List.append_assoc,←rep_add,show 2+(3*m+4)=3*m+2+4 by omega]
  rw [he] at h1
  have h := join0 (join0 h0 h1) h2
  rw [show Zs (3*m+2+1) = false::(U m++Zs 2) from zeros m 2] at h
  refine ⟨5*(n+1)+(3*m+3)+16+(3*m+2+8+(25+7*n)),?_,?_⟩
  · omega
  · simpa only [suffix,List.cons_append,List.append_assoc,List.nil_append,
      show Zs 1=[false] by rfl,show Zs 2=[false,false] by rfl,
      show O 4=[true,true,true,true] by rfl,show O 7=[true,true,true,true,true,true,true] by rfl,tri] using h

theorem overflow_a (n m : Nat) : ∃ k, 0<k ∧
    run0 p k (c [true,true] (T (n+1)++false::(T m++suffix .a))) =
      some (c [true,true] (T (n+2)++false::(U (m+1)++tri++suffix .b))) := by
  have h0 := carry n m (false::O 4)
  have h1 := cross0 (O (3*m+4)++false::S n) tri
  have h2 := end4 (true::(O (3*m+4)++false::S n))
  have h3 := returnFrom n (3*m+3) (false::tri)
  have he : true::true::true::(O (3*m+4)++false::S n) = O (3*m+3+4)++false::S n := by
    change rep [true] 3 ++ (rep [true] (3*m+4)++false::S n) = rep [true] (3*m+3+4)++false::S n
    rw [←List.append_assoc,←rep_add,show 3+(3*m+4)=3*m+3+4 by omega]
  have h1' : run0 p 3 (atC (O (3*m+4)++false::S n) (false::O 4)) =
      some (atC (true::(O (3*m+4)++false::S n)) (O 4)) := h1
  rw [he] at h2
  have h := join0 (join0 (join0 h0 h1') h2) h3
  have hz : Zs (3*m+3+1) = false::U (m+1) := by
    have h := zeros (m+1) 0
    rw [show 3*(m+1)+1=3*m+3+1 by omega] at h
    simpa only [rep,List.append_nil] using h
  rw [hz] at h
  refine ⟨5*(n+1)+(3*m+3)+3+16+(3*m+3+8+(25+7*n)),?_,?_⟩
  · omega
  · simpa only [suffix,List.cons_append,List.append_assoc,List.nil_append,
      show Zs 1=[false] by rfl,show Zs 2=[false,false] by rfl,
      show O 4=[true,true,true,true] by rfl,show O 7=[true,true,true,true,true,true,true] by rfl,tri] using h

theorem overflow_d (n m : Nat) : ∃ k, 0<k ∧
    run0 p k (c [true,true] (T (n+1)++false::(T m++suffix .d))) =
      some (c [true,true] (T (n+2)++false::(U m++suffix .e))) := by
  have h0 := carry n m (false::(tri++false::tri))
  have h1 := cross0 (O (3*m+4)++false::S n) (true::true::false::tri)
  have h2 := bounce (3*m+4) (S n) tri
  have h1' : run0 p 3 (atC (O (3*m+4)++false::S n) (false::(tri++false::tri))) =
      some (atC (O (3*m+5)++false::S n) (tri++false::tri)) := h1
  have hz : Zs (3*m+4+1) = false::false::Zs (3*m+3) := by exact zeros2 (3*m+3)
  rw [hz] at h2
  have h2' : run0 p (3*m+4+9) (atC (O (3*m+5)++false::S n) (tri++false::tri)) =
      some (atC (true::S n) (false::false::(Zs (3*m+3)++O 4++tri))) := by
    simpa only [List.cons_append,List.append_assoc] using h2
  have h3 := unwind n (Zs (3*m+3)++O 4++tri)
  have h := join0 (join0 (join0 h0 h1') h2') h3
  rw [show Zs (3*m+3)=false::(U m++Zs 2) from zeros m 2] at h
  refine ⟨5*(n+1)+(3*m+3)+3+(3*m+4+9)+(25+7*n),?_,?_⟩
  · omega
  · simpa only [suffix,List.cons_append,List.append_assoc,List.nil_append,
      show Zs 1=[false] by rfl,show Zs 2=[false,false] by rfl,
      show O 4=[true,true,true,true] by rfl,show O 7=[true,true,true,true,true,true,true] by rfl,tri] using h

theorem overflow_e (n m : Nat) : ∃ k, 0<k ∧
    run0 p k (c [true,true] (T (n+1)++false::(T m++suffix .e))) =
      some (c [true,true] (T (n+2)++false::(U (m+1)++tri++tri++suffix .b))) := by
  have h0 := carry n m (false::O 7)
  have h1 := cross0 (O (3*m+4)++false::S n) (O 6)
  have h2 := end7 (true::(O (3*m+4)++false::S n))
  have h3 := returnFrom n (3*m+3) (tri++false::tri)
  have he : true::true::true::(O (3*m+4)++false::S n) = O (3*m+3+4)++false::S n := by
    change rep [true] 3 ++ (rep [true] (3*m+4)++false::S n) = rep [true] (3*m+3+4)++false::S n
    rw [←List.append_assoc,←rep_add,show 3+(3*m+4)=3*m+3+4 by omega]
  have h1' : run0 p 3 (atC (O (3*m+4)++false::S n) (false::O 7)) =
      some (atC (true::(O (3*m+4)++false::S n)) (O 7)) := h1
  rw [he] at h2
  have h := join0 (join0 (join0 h0 h1') h2) h3
  have hz : Zs (3*m+3+1) = false::U (m+1) := by
    have h := zeros (m+1) 0
    rw [show 3*(m+1)+1=3*m+3+1 by omega] at h
    simpa only [rep,List.append_nil] using h
  rw [hz] at h
  refine ⟨5*(n+1)+(3*m+3)+3+28+(3*m+3+8+(25+7*n)),?_,?_⟩
  · omega
  · simpa only [suffix,List.cons_append,List.append_assoc,List.nil_append,
      show Zs 1=[false] by rfl,show Zs 2=[false,false] by rfl,
      show O 4=[true,true,true,true] by rfl,show O 7=[true,true,true,true,true,true,true] by rfl,tri] using h

/-- Triple-cell encoding of an arbitrary binary word, low bit first. -/
def encode : List Bool → List Bool
  | [] => []
  | b::bs => b::b::b::encode bs

theorem encode_append (a b : List Bool) : encode (a++b) = encode a++encode b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,encode,ih]

theorem encode_ones (m : Nat) : encode (O m) = T m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change true::true::true::encode (O m) = tri++T m
    rw [ih]; rfl

theorem encode_zeros (m : Nat) : encode (Zs m) = U m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change false::false::false::encode (Zs m) = ztri++U m
    rw [ih]; rfl

theorem splitBits (bs : List Bool) :
    (∃ m rest, bs = O m++false::rest) ∨ (∃ m, bs=O m) := by
  induction bs with
  | nil => exact Or.inr ⟨0,rfl⟩
  | cons x xs ih =>
    cases x with
    | false => exact Or.inl ⟨0,xs,rfl⟩
    | true =>
      rcases ih with ⟨m,rest,h⟩ | ⟨m,h⟩
      · exact Or.inl ⟨m+1,rest,by rw [h]; rfl⟩
      · exact Or.inr ⟨m+1,by rw [h]; rfl⟩

/-- An arbitrary binary word with one of five terminal suffixes and a
    positive leading run of triples. No upper bound on word length is used. -/
def Epoch (z : Z0) : Prop := ∃ n bits s,
  z = c [true,true] (T (n+1)++false::(encode bits++suffix s))

theorem epochStep (z : Z0) (hz : Epoch z) : ∃ k w, 0<k ∧ run0 p k z = some w ∧ Epoch w := by
  obtain ⟨n,bits,s,rfl⟩ := hz
  rcases splitBits bits with ⟨m,rest,rfl⟩ | ⟨m,rfl⟩
  · have henc : encode (O m++false::rest) = T m++ztri++encode rest := by
      rw [encode_append,encode_ones]
      simp only [encode,ztri,List.cons_append,List.append_assoc,List.nil_append]
    rw [henc]
    obtain ⟨k,hk,h⟩ := increment n m (encode rest++suffix s)
    refine ⟨k,c [true,true] (T (n+2)++false::(U m++tri++(encode rest++suffix s))),hk,?_,?_⟩
    · simpa only [List.append_assoc] using h
    · refine ⟨n+1,Zs m++true::rest,s,?_⟩
      rw [encode_append,encode_zeros]
      simp only [encode,tri,List.cons_append,List.append_assoc,List.nil_append]
  · rw [encode_ones]
    cases s with
    | a =>
      obtain ⟨k,hk,h⟩ := overflow_a n m
      refine ⟨k,_,hk,h,⟨n+1,Zs (m+1)++[true],.b,?_⟩⟩
      rw [encode_append,encode_zeros]
      simp only [encode,tri,List.cons_append,List.append_assoc,List.nil_append]
    | b =>
      obtain ⟨k,hk,h⟩ := overflow_b n m
      exact ⟨k,_,hk,h,⟨n+1,Zs m,.c,by rw [encode_zeros]⟩⟩
    | c =>
      obtain ⟨k,hk,h⟩ := overflow_c n m
      exact ⟨k,_,hk,h,⟨n+1,Zs m,.d,by rw [encode_zeros]⟩⟩
    | d =>
      obtain ⟨k,hk,h⟩ := overflow_d n m
      exact ⟨k,_,hk,h,⟨n+1,Zs m,.e,by rw [encode_zeros]⟩⟩
    | e =>
      obtain ⟨k,hk,h⟩ := overflow_e n m
      refine ⟨k,_,hk,h,⟨n+1,Zs (m+1)++[true,true],.b,?_⟩⟩
      rw [encode_append,encode_zeros]
      simp only [encode,tri,List.cons_append,List.append_assoc,List.nil_append]

def entryConf := c [true,true] (T 5++false::(encode [false,true,true,false,false]++suffix .a))
theorem entry : run0 p 564 ⟨0,[],[]⟩ = some entryConf := by decide +kernel
theorem entryEpoch : Epoch entryConf := ⟨4,[false,true,true,false,false],.a,rfl⟩

theorem unbounded (k : Nat) : ∃ n z, k≤n ∧ run0 p n ⟨0,[],[]⟩ = some z ∧ Epoch z := by
  induction k with
  | zero => exact ⟨564,entryConf,by omega,entry,entryEpoch⟩
  | succ k ih =>
    obtain ⟨n,z,hn,hz,he⟩ := ih
    obtain ⟨l,w,hl,hw,hwe⟩ := epochStep z he
    exact ⟨n+l,w,by omega,join0 hz hw,hwe⟩

theorem live_all : Live p := by
  apply live_of_long
  intro k
  obtain ⟨n,z,hn,hz,_⟩ := unbounded k
  exact ⟨n,z,hn,hz⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := live_never p live_all m hm

#print axioms epochStep
#print axioms unbounded
#print axioms never
end BB6.Agent11Raw56.LE22934
