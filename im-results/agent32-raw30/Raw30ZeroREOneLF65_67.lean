import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent32Raw30ZeroREOneLF65_67
open BB6Coverage BB6Coverage.Agent31Pump

def table (v : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some (if v then ⟨false,true,5⟩ else ⟨true,true,2⟩))
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,false,0⟩)
  | 5,false => some (some ⟨false,false,1⟩)
  | 5,true => none
  | _,_ => none
def O (n : Nat) := rep [true] n
def P : List Bool := [false,true,false]
def Q : List Bool := [false,false,true]
def cfg (m : Nat) (L R : List Bool) : Z0 := ⟨4,false::false::(O m ++ L),R⟩
def Reach (v : Bool) (a b : Z0) : Prop := ∃ k, run0 (table v) k a = some b
def Live (v : Bool) (a b : Z0) : Prop := ∃ k, 0 < k ∧ run0 (table v) k a = some b
theorem reach {v k a b} (h : run0 (table v) k a = some b) : Reach v a b := ⟨k,h⟩
theorem live {v k a b} (h : run0 (table v) (k+1) a = some b) : Live v a b := ⟨k+1,by omega,h⟩
theorem comp {v a b c} (h : Reach v a b) (g : Reach v b c) : Reach v a c := by
  obtain ⟨n,h⟩ := h
  obtain ⟨k,g⟩ := g
  exact ⟨n+k,join0 h g⟩
theorem extend {v a b c} (h : Live v a b) (g : Reach v b c) : Live v a c := by
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨k,g⟩ := g
  exact ⟨n+k,by omega,join0 h g⟩

theorem appendO (m n : Nat) : O m ++ O n = O (m+n) := by
  induction m with
  | zero => simp [O,rep]
  | succ m ih =>
    rw [Nat.succ_add]
    change true::(O m ++ O n) = true::O (m+n)
    rw [ih]
theorem threeO (n : Nat) : rep [true,true,true] n = O (3*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,ih]
    change O 3 ++ O (3*n) = _
    rw [appendO,show 3+3*n=3*(n+1) by omega]
theorem twoO (n : Nat) : rep [true,true] n = O (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,ih]
    change O 2 ++ O (2*n) = _
    rw [appendO,show 2+2*n=2*(n+1) by omega]
theorem rot (n : Nat) (R : List Bool) :
    false::(rep P n ++ false::false::true::R) =
      rep Q n ++ false::false::false::true::R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false::false::true::(false::(rep P n ++ false::false::true::R)) =
      false::false::true::(rep Q n ++ false::false::false::true::R)
    rw [ih]

-- Transfer one triple leftward; the remainder is unrestricted.
theorem startPass (v : Bool) (n j : Nat) (L R : List Bool) :
    Live v (cfg (3*n+j+1) L R)
      ⟨4,O j ++ L,rep P n ++ false::false::true::R⟩ := by
  have a : run0 (table v) 3 (cfg (3*n+j+1) L R) =
      some ⟨4,O (3*n+j) ++ L,false::false::true::R⟩ := by cases v <;> rfl
  have b := sweepL (table v) 4 [] [] [true,true,true] P 3
    (by intro L R; cases v <;> rfl) n (O j ++ L) (false::false::true::R)
  have b' : run0 (table v) (3*n)
      ⟨4,O (3*n+j) ++ L,false::false::true::R⟩ =
      some ⟨4,O j ++ L,rep P n ++ false::false::true::R⟩ := by
    simpa only [List.nil_append,threeO,← List.append_assoc,appendO] using b
  exact extend (live a) (reach b')

def cCost (v : Bool) := if v then 8 else 6
def dCost (v : Bool) := if v then 4 else 2
theorem cEnter (v : Bool) (L R : List Bool) :
    run0 (table v) (cCost v) ⟨2,false::true::L,true::false::false::true::R⟩ =
      some ⟨4,true::false::true::true::false::true::L,R⟩ := by cases v <;> rfl
theorem cEnd (v : Bool) (L R : List Bool) :
    run0 (table v) (cCost v) ⟨2,false::true::L,true::false::false::false::true::R⟩ =
      some (cfg 2 (false::true::L) (true::R)) := by cases v <;> rfl
theorem cScan (v : Bool) (n : Nat) (L R : List Bool) :
    Reach v ⟨2,false::true::L,true::(rep Q n ++ false::false::false::true::R)⟩
      (cfg (3*n+2) (false::true::L) (true::R)) := by
  cases n with
  | zero => exact reach (cEnd v L R)
  | succ n =>
    have a := cEnter v L (rep Q n ++ false::false::false::true::R)
    have b := sweepR (table v) 4 [true,false] [] Q [true,true,true] 7
      (by intro L R; cases v <;> rfl) n
      (true::true::false::true::L) (false::false::false::true::R)
    have b' : run0 (table v) (7*n)
        ⟨4,true::false::true::true::false::true::L,rep Q n ++ false::false::false::true::R⟩ =
        some ⟨4,true::false::(O (3*n) ++ true::true::false::true::L),false::false::false::true::R⟩ := by
      simpa only [List.nil_append,List.cons_append,threeO] using b
    have c : run0 (table v) 7
        ⟨4,true::false::(O (3*n) ++ true::true::false::true::L),false::false::false::true::R⟩ =
        some ⟨4,false::false::true::true::true::(O (3*n) ++ true::true::false::true::L),true::R⟩ := by cases v <;> rfl
    have e : true::true::true::(O (3*n) ++ true::true::false::true::L) =
        O (3*(n+1)+2) ++ false::true::L := by
      change O 3 ++ (O (3*n) ++ (O 2 ++ false::true::L)) = _
      rw [← List.append_assoc (O (3*n)) (O 2),appendO,← List.append_assoc,appendO]
      rw [show 3+(3*n+2)=3*(n+1)+2 by omega]
    rw [e] at c
    exact reach (join0 (join0 a b') c)

theorem enterC (v : Bool) (n : Nat) (L R : List Bool) :
    Reach v ⟨4,true::false::L,rep P (n+1) ++ false::false::true::R⟩
      ⟨2,false::true::true::L,true::(rep Q n ++ false::false::false::true::R)⟩ := by
  have a : run0 (table v) 3
      ⟨4,true::false::L,rep P (n+1) ++ false::false::true::R⟩ =
      some ⟨2,false::true::true::L,true::false::(rep P n ++ false::false::true::R)⟩ := by cases v <;> rfl
  rw [rot] at a
  exact reach a
theorem enterCblank (v : Bool) (n : Nat) (R : List Bool) :
    Reach v ⟨4,[true],rep P (n+1) ++ false::false::true::R⟩
      ⟨2,[false,true,true],true::(rep Q n ++ false::false::false::true::R)⟩ := by
  have a : run0 (table v) 3
      ⟨4,[true],rep P (n+1) ++ false::false::true::R⟩ =
      some ⟨2,[false,true,true],true::false::(rep P n ++ false::false::true::R)⟩ := by cases v <;> rfl
  rw [rot] at a
  exact reach a

theorem descend (v : Bool) (n : Nat) (L R : List Bool) :
    Reach v (cfg (3*(n+1)+2) (false::L) R)
      (cfg (3*n+2) (false::true::true::L) (true::R)) := by
  have a := startPass v (n+1) 1 (false::L) R
  obtain ⟨k,_,a⟩ := a
  have b := enterC v n L R
  have c := cScan v n (true::L) R
  exact comp (reach a) (comp b c)

theorem reduce (v : Bool) (n : Nat) (L R : List Bool) :
    Reach v (cfg (3*n+2) (false::L) R)
      (cfg 2 (false::(O (2*n) ++ L)) (O n ++ R)) := by
  induction n generalizing L R with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    have a := descend v n L R
    have b := ih (true::true::L) (true::R)
    have c := comp a b
    have hl : O (2*n) ++ true::true::L = O (2*(n+1)) ++ L := by
      change O (2*n) ++ (O 2 ++ L) = _
      rw [← List.append_assoc,appendO,show 2*n+2=2*(n+1) by omega]
    have hr : O n ++ true::R = O (n+1) ++ R := by
      change O n ++ (O 1 ++ R) = _
      rw [← List.append_assoc,appendO]
    simpa only [hl,hr] using c

theorem finishEven (v : Bool) (s : Nat) (L : List Bool) :
    Reach v (cfg 2 (false::L) (O (2*s)))
      (cfg (2*s+6) L []) := by
  have a : run0 (table v) 10 (cfg 2 (false::L) (O (2*s))) =
      some ⟨4,true::false::true::true::true::L,O (2*s)⟩ := by cases v <;> rfl
  have b := sweepR (table v) 4 [true,false] [] [true,true] [true,true] 4
    (by intro L R; cases v <;> rfl) s (true::true::true::L) []
  have b' : run0 (table v) (4*s)
      ⟨4,true::false::true::true::true::L,O (2*s)⟩ =
      some ⟨4,true::false::(O (2*s) ++ true::true::true::L),[]⟩ := by
    simpa only [List.nil_append,List.append_nil,List.cons_append,twoO] using b
  have c : run0 (table v) 7
      ⟨4,true::false::(O (2*s) ++ true::true::true::L),[]⟩ =
      some ⟨4,false::false::true::true::true::(O (2*s) ++ true::true::true::L),[]⟩ := by cases v <;> rfl
  have h : true::true::true::(O (2*s) ++ true::true::true::L) = O (2*s+6) ++ L := by
    change O 3 ++ (O (2*s) ++ (O 3 ++ L)) = _
    rw [← List.append_assoc (O (2*s)) (O 3),appendO,← List.append_assoc,appendO]
    rw [show 3+(2*s+3)=2*s+6 by omega]
  rw [h] at c
  exact reach (join0 (join0 a b') c)

theorem finishOdd (v : Bool) (s : Nat) (L : List Bool) :
    Reach v (cfg 2 (false::L) (O (2*s+1)))
      (cfg (2*s+5) L []) := by
  have a : run0 (table v) 10 (cfg 2 (false::L) (O (2*s+1))) =
      some ⟨4,true::false::true::true::true::L,O (2*s+1)⟩ := by cases v <;> rfl
  have b := sweepR (table v) 4 [true,false] [] [true,true] [true,true] 4
    (by intro L R; cases v <;> rfl) s (true::true::true::L) [true]
  have b' : run0 (table v) (4*s)
      ⟨4,true::false::true::true::true::L,O (2*s+1)⟩ =
      some ⟨4,true::false::(O (2*s) ++ true::true::true::L),[true]⟩ := by
    simp only [List.nil_append,List.cons_append,twoO] at b
    have h : O (2*s) ++ [true] = O (2*s+1) := appendO (2*s) 1
    rw [h] at b
    exact b
  have c : run0 (table v) 4
      ⟨4,true::false::(O (2*s) ++ true::true::true::L),[true]⟩ =
      some ⟨4,false::false::true::true::(O (2*s) ++ true::true::true::L),[]⟩ := by cases v <;> rfl
  have h : true::true::(O (2*s) ++ true::true::true::L) = O (2*s+5) ++ L := by
    change O 2 ++ (O (2*s) ++ (O 3 ++ L)) = _
    rw [← List.append_assoc (O (2*s)) (O 3),appendO,← List.append_assoc,appendO]
    rw [show 2+(2*s+3)=2*s+5 by omega]
  rw [h] at c
  exact reach (join0 (join0 a b') c)

-- Reduce the arbitrary-length inner loop, then merge the two unary runs.
theorem closeEven (v : Bool) (n k r s : Nat) (L : List Bool) (h : n+r=2*s) :
    Reach v (cfg (3*n+2) (false::(O k ++ L)) (O r))
      (cfg (2*n+k+2*s+6) L []) := by
  have a := reduce v n (O k ++ L) (O r)
  have a' : Reach v (cfg (3*n+2) (false::(O k ++ L)) (O r))
      (cfg 2 (false::(O (2*n+k) ++ L)) (O (2*s))) := by
    simpa only [← List.append_assoc,appendO,h] using a
  have b := finishEven v s (O (2*n+k) ++ L)
  have c := comp a' b
  have e : O (2*s+6) ++ (O (2*n+k) ++ L) = O (2*n+k+2*s+6) ++ L := by
    rw [← List.append_assoc,appendO,show 2*s+6+(2*n+k)=2*n+k+2*s+6 by omega]
  simpa only [cfg,e] using c

theorem closeOdd (v : Bool) (n k r s : Nat) (L : List Bool) (h : n+r=2*s+1) :
    Reach v (cfg (3*n+2) (false::(O k ++ L)) (O r))
      (cfg (2*n+k+2*s+5) L []) := by
  have a := reduce v n (O k ++ L) (O r)
  have a' : Reach v (cfg (3*n+2) (false::(O k ++ L)) (O r))
      (cfg 2 (false::(O (2*n+k) ++ L)) (O (2*s+1))) := by
    simpa only [← List.append_assoc,appendO,h] using a
  have b := finishOdd v s (O (2*n+k) ++ L)
  have c := comp a' b
  have e : O (2*s+5) ++ (O (2*n+k) ++ L) = O (2*n+k+2*s+5) ++ L := by
    rw [← List.append_assoc,appendO,show 2*s+5+(2*n+k)=2*n+k+2*s+5 by omega]
  simpa only [cfg,e] using c

-- Four entry cases; all return to the same inner loop.
theorem entry1 (v : Bool) (n : Nat) :
    Live v (cfg (3*n+4) [] []) (cfg (3*n+2) [false,true,false,true] [true]) := by
  have a := startPass v (n+1) 0 [] []
  have b : run0 (table v) 3
      ⟨4,[],rep P (n+1) ++ [false,false,true]⟩ =
      some ⟨2,[false,true],true::(rep P (n+1) ++ [false,false,true])⟩ := by cases v <;> rfl
  have c : run0 (table v) (dCost v)
      ⟨2,[false,true],true::(rep P (n+1) ++ [false,false,true])⟩ =
      some ⟨2,[false,true,false,true],true::false::(rep P n ++ [false,false,true])⟩ := by cases v <;> rfl
  have er := rot n []
  rw [show [false,false,true] = false::false::true::[] by rfl,er] at c
  have d := cScan v n [false,true] []
  have a' : Live v (cfg (3*n+4) [] []) ⟨4,[],rep P (n+1) ++ [false,false,true]⟩ := by
    simpa only [show O 0 ++ [] = [] by rfl,show 3*(n+1)+0+1=3*n+4 by omega] using a
  exact extend (extend (extend a' (reach b)) (reach c)) d

theorem entry2 (v : Bool) (n : Nat) :
    Live v (cfg (3*n+5) [] []) (cfg (3*n+2) [false,true,true] [true]) := by
  have a := startPass v (n+1) 1 [] []
  have b := enterCblank v n []
  have c := cScan v n [true] []
  have a' : Live v (cfg (3*n+5) [] []) ⟨4,[true],rep P (n+1) ++ [false,false,true]⟩ := by
    simpa only [show O 1 ++ [] = [true] by rfl,show 3*(n+1)+1+1=3*n+5 by omega] using a
  exact extend (extend a' b) c

theorem entry3 (v : Bool) (n : Nat) :
    Live v (cfg (3*n+6) [] []) (cfg (3*n+2) [false,true,true,true,true,false,true] [true]) := by
  have a := startPass v (n+1) 2 [] []
  have b : run0 (table v) 10
      ⟨4,[true,true],rep P (n+1) ++ [false,false,true]⟩ =
      some ⟨2,[false,true],true::false::false::true::(rep P (n+1) ++ [false,false,true])⟩ := by cases v <;> rfl
  have c := cEnter v [] (rep P (n+1) ++ [false,false,true])
  have d := enterC v n [true,true,false,true] []
  have e := cScan v n [true,true,true,false,true] []
  have a' : Live v (cfg (3*n+6) [] []) ⟨4,[true,true],rep P (n+1) ++ [false,false,true]⟩ := by
    simpa only [show O 2 ++ [] = [true,true] by rfl,show O 2 ++ [false,true] = [true,true,false,true] by rfl,show 3*(n+1)+2+1=3*n+6 by omega] using a
  exact extend (extend (extend (extend a' (reach b)) (reach c)) d) e

theorem entry3Tail (v : Bool) (n : Nat) :
    Live v (cfg (3*n+6) [false,true] []) (cfg (3*n+2) [false,true,true,true,true,true] [true]) := by
  have a := startPass v (n+1) 2 [false,true] []
  have b : run0 (table v) 4
      ⟨4,[true,true,false,true],rep P (n+1) ++ [false,false,true]⟩ =
      some ⟨4,[false,false,true,true],rep P (n+1) ++ [false,false,true]⟩ := by cases v <;> rfl
  have c : run0 (table v) 10
      ⟨4,[false,false,true,true],rep P (n+1) ++ [false,false,true]⟩ =
      some ⟨4,[true,false,true,true,true],rep P (n+1) ++ [false,false,true]⟩ := by cases v <;> rfl
  have d := enterC v n [true,true,true] []
  have e := cScan v n [true,true,true,true] []
  have a' : Live v (cfg (3*n+6) [false,true] []) ⟨4,[true,true,false,true],rep P (n+1) ++ [false,false,true]⟩ := by
    simpa only [show O 2 ++ [] = [true,true] by rfl,show O 2 ++ [false,true] = [true,true,false,true] by rfl,show 3*(n+1)+2+1=3*n+6 by omega] using a
  exact extend (extend (extend (extend a' (reach b)) (reach c)) d) e

-- A complete 30-one increment consists of seven return phases.
-- Start at 30*j+8 with 01 tail; all entry indices are nonnegative.
def family (j : Nat) := cfg (30*j+8) [false,true] []
theorem growthReach (v : Bool) (j : Nat) : Reach v (family j) (family (j+1)) := by
  have a := closeEven v (10*j+2) 1 0 (5*j+1) [] (by omega)
  have a' : Reach v (family j) (cfg (30*j+13) [] []) := by
    simpa only [family,show O 1 ++ [] = [true] by rfl,show O 0=[] by rfl,show 3*(10*j+2)+2=30*j+8 by omega,
      show 2*(10*j+2)+1+2*(5*j+1)+6=30*j+13 by omega] using a
  have b := entry1 v (10*j+3)
  have c := closeEven v (10*j+3) 1 1 (5*j+2) [false,true] (by omega)
  have bc := extend b c
  obtain ⟨t,_,bc⟩ := bc
  have bc' : Reach v (cfg (30*j+13) [] []) (cfg (30*j+17) [false,true] []) := by
    apply reach
    simpa only [show 3*(10*j+3)+4=30*j+13 by omega,
      show 2*(10*j+3)+1+2*(5*j+2)+6=30*j+17 by omega] using bc
  have d := closeOdd v (10*j+5) 1 0 (5*j+2) [] (by omega)
  have d' : Reach v (cfg (30*j+17) [false,true] []) (cfg (30*j+20) [] []) := by
    simpa only [show O 1 ++ [] = [true] by rfl,show O 0=[] by rfl,show 3*(10*j+5)+2=30*j+17 by omega,
      show 2*(10*j+5)+1+2*(5*j+2)+5=30*j+20 by omega] using d
  have e := entry2 v (10*j+5)
  have f := closeEven v (10*j+5) 2 1 (5*j+3) [] (by omega)
  have ef := extend e f
  obtain ⟨t',_,ef⟩ := ef
  have ef' : Reach v (cfg (30*j+20) [] []) (cfg (30*j+24) [] []) := by
    apply reach
    simpa only [show 3*(10*j+5)+5=30*j+20 by omega,
      show 2*(10*j+5)+2+2*(5*j+3)+6=30*j+24 by omega] using ef
  have g := entry3 v (10*j+6)
  have h := closeOdd v (10*j+6) 4 1 (5*j+3) [false,true] (by omega)
  have gh := extend g h
  obtain ⟨t'',_,gh⟩ := gh
  have gh' : Reach v (cfg (30*j+24) [] []) (cfg (30*j+27) [false,true] []) := by
    apply reach
    simpa only [show 3*(10*j+6)+6=30*j+24 by omega,
      show 2*(10*j+6)+4+2*(5*j+3)+5=30*j+27 by omega] using gh
  have i := entry3Tail v (10*j+7)
  have k := closeEven v (10*j+7) 5 1 (5*j+4) [] (by omega)
  have ik := extend i k
  obtain ⟨t''',_,ik⟩ := ik
  have ik' : Reach v (cfg (30*j+27) [false,true] []) (cfg (30*j+33) [] []) := by
    apply reach
    simpa only [show 3*(10*j+7)+6=30*j+27 by omega,
      show 2*(10*j+7)+5+2*(5*j+4)+6=30*j+33 by omega] using ik
  have l := entry3 v (10*j+9)
  have m := closeEven v (10*j+9) 4 1 (5*j+5) [false,true] (by omega)
  have lm := extend l m
  obtain ⟨t4,_,lm⟩ := lm
  have lm' : Reach v (cfg (30*j+33) [] []) (family (j+1)) := by
    apply reach
    simpa only [family,show 3*(10*j+9)+6=30*j+33 by omega,
      show 2*(10*j+9)+4+2*(5*j+5)+6=30*(j+1)+8 by omega] using lm
  exact comp a' (comp bc' (comp d' (comp ef' (comp gh' (comp ik' lm')))))

theorem growth (v : Bool) (j : Nat) : Live v (family j) (family (j+1)) := by
  obtain ⟨k,h⟩ := growthReach v j
  cases k with
  | zero =>
    have he : family j = family (j+1) := Option.some.inj h
    have hl := congrArg (fun z : Z0 => z.l.length) he
    have lenO : ∀ n, (O n).length = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp only [O,rep,List.singleton_append,List.length_cons] at *; omega
    simp only [family,cfg,List.length_cons,List.length_append,lenO] at hl
    omega
  | succ k => exact ⟨k+1,by omega,h⟩

theorem seed (v : Bool) :
    run0 (table v) (if v then 41 else 39) ⟨0,[],[]⟩ = some (family 0) := by cases v <;> rfl

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t, k ≤ t ∧ run0 (table v) t ⟨0,[],[]⟩ = some (family k) := by
    intro k
    induction k with
    | zero => exact ⟨_,Nat.zero_le _,seed v⟩
    | succ k ih =>
      obtain ⟨t,ht,hr⟩ := ih
      obtain ⟨s,hs,h⟩ := growth v k
      exact ⟨t+s,by omega,join0 hr h⟩
  intro n
  obtain ⟨t,ht,hr⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun (table v) t start).map project = some (family n) :=
    (run_project (table v) t start).trans hr
  cases h : Agent50Zipper.zrun (table v) t start with
  | none => simp [h] at hz
  | some z =>
    have H := Agent50Zipper.zrun_sound (table v) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

namespace LF65
abbrev table := BB6.Agent32Raw30ZeroREOneLF65_67.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREOneLF65_67.never false m hm
#print axioms never
end LF65
namespace LF67
abbrev table := BB6.Agent32Raw30ZeroREOneLF65_67.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREOneLF65_67.never true m hm
#print axioms never
end LF67
end BB6.Agent32Raw30ZeroREOneLF65_67
