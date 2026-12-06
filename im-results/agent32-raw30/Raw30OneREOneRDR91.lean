import SweepPumping
namespace BB6.Agent32Raw30OneREOneRDR91
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,1⟩)
  | 4,false => some (some ⟨true,true,3⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨true,false,3⟩)
  | _,_ => none

def o : Nat → List Bool
  | 0 => []
  | n+1 => true :: o n

theorem o_add (a b : Nat) : o (a+b) = o a ++ o b := by
  induction a with
  | zero => simp [o]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega, o, o, ih]
    rfl

def P : Nat → List Bool
  | 0 => []
  | n+1 => false :: true :: true :: P n

theorem P_snoc (n : Nat) : P (n+1) = P n ++ P 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false::true::true::P (n+1) = false::true::true::(P n ++ P 1)
    rw [ih]

theorem o_snoc (n : Nat) : o n ++ [true] = o (n+1) := by
  change o n ++ o 1 = o (n+1)
  exact (o_add n 1).symm

theorem o_comm (n : Nat) (L : List Bool) :
    o n ++ true::L = true::(o n ++ L) := by
  change o n ++ ([true] ++ L) = true::(o n ++ L)
  rw [← List.append_assoc, o_snoc]
  rfl

def B (L R : List Bool) : Z0 := ⟨1,L,R⟩
def C (L R : List Bool) : Z0 := ⟨2,R.headD false :: L,R.tail⟩

theorem enter (L R : List Bool) :
    run0 table 1 (B (false::L) R) = some (C (true::L) R) := rfl

theorem forward (n : Nat) (L R : List Bool) :
    run0 table (3*n) (C L (o (3*n) ++ R)) =
      some (C (P n ++ L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [show 3*(n+1)=3+3*n by omega, o_add]
    have h : run0 table 3 (C L (o 3 ++ (o (3*n) ++ R))) =
      some (C (false::true::true::L) (o (3*n) ++ R)) := by
      cases o (3*n) ++ R <;> rfl
    have hh := join0 h (ih (false::true::true::L))
    rw [P_snoc, List.append_assoc (P n) (P 1) L]
    exact hh

theorem back (n : Nat) (L R : List Bool) :
    run0 table (3*n) (B (o (3*n) ++ L) R) =
      some (B L (P n ++ R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [show 3*(n+1)=3+3*n by omega, o_add, List.append_assoc]
    have h : run0 table 3 (B (o 3 ++ (o (3*n) ++ L)) R) =
      some (B (o (3*n) ++ L) (P 1 ++ R)) := rfl
    have hh := join0 h (ih (P 1 ++ R))
    rw [P_snoc]
    exact (by simpa only [List.append_assoc] using hh)

theorem cross (L R : List Bool) :
    run0 table 3 (B (true::true::false::L) R) =
      some (B L (o 3 ++ R)) := rfl

theorem drain (n : Nat) (L R : List Bool) :
    run0 table (3*n) (B (false::L) (false::(o n ++ R))) =
      some (B (false::(o n ++ L)) (false::R)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [show 3*(n+1)=3+3*n by omega, o]
    have h : run0 table 3 (B (false::L) (false::true::(o n ++ R))) =
      some (B (false::true::L) (false::(o n ++ R))) := rfl
    have hh := join0 h (ih (true::L))
    rw [o_comm] at hh
    exact hh

theorem sep (L R : List Bool) :
    run0 table 3 (B (false::L) (false::false::R)) =
      some (B (false::true::L) (true::R)) := rfl

theorem endDrain (L : List Bool) :
    run0 table 3 (B (false::L) [false]) =
      some (B (false::true::L) [true]) := rfl

theorem turnMore (L R : List Bool) :
    run0 table 2 (C L (false::true::R)) =
      some (B (false::L) (false::R)) := rfl

theorem turnLast (L : List Bool) :
    run0 table 3 (C L [true]) =
      some (B (true::true::L) [true]) := rfl

theorem crossP (n : Nat) (L R : List Bool) :
    run0 table (3*n) (B (true::true::(P n ++ L)) R) =
      some (B (true::true::L) (o (3*n) ++ R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [show 3*(n+1)=3+3*n by omega]
    have h : run0 table 3 (B (true::true::(P (n+1) ++ L)) R) =
      some (B (true::true::(P n ++ L)) (o 3 ++ R)) := rfl
    have hh := join0 h (ih (o 3 ++ R))
    rw [show 3+3*n=3*n+3 by omega,o_add,List.append_assoc]
    rw [show 3+3*n=3*n+3 by omega] at hh
    exact hh

-- Nonterminal unary runs are 3n+2; the final run is 3n+3.
inductive Stack where
  | last (n : Nat)
  | more (n : Nat) (s : Stack)
  deriving Repr

def enc : Stack → List Bool
  | .last n => o (3*n+3)
  | .more n s => o (3*n+2) ++ false::enc s

def add (k : Nat) : Stack → Stack
  | .last n => .last (k+n)
  | .more n s => .more (k+n) s

theorem enc_add (k : Nat) (s : Stack) :
    enc (add k s) = o (3*k) ++ enc s := by
  cases s with
  | last n =>
    simp only [enc,add]; rw [show 3*(k+n)+3=3*k+(3*n+3) by omega,o_add]
  | more n s =>
    simp only [enc,add]; rw [show 3*(k+n)+2=3*k+(3*n+2) by omega,o_add,List.append_assoc]

def twos : Nat → Stack → Stack
  | 0,s => s
  | n+1,s => .more 0 (twos n s)

theorem enc_twos (n : Nat) (s : Stack) :
    false::enc (twos n s) = P n ++ false::enc s := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [twos,enc,P,List.cons_append,o]; rw [← ih]; rfl

inductive Right where
  | last (n : Nat)
  | more (n : Nat) (s : Stack)

def right : Right → List Bool
  | .last n => o (3*n+1)
  | .more n s => o (3*n+3) ++ false::enc s

def rightOf : Stack → Right
  | .last n => .last (n+1)
  | .more n s => .more n s

theorem rightOf_eq (s : Stack) : right (rightOf s) = true::enc s := by
  cases s with
  | last n => simp only [rightOf,right,enc]; rw [show 3*(n+1)+1=(3*n+3)+1 by omega]; rfl
  | more n s => rfl

-- One or more packets preceding any right phase form a valid run list.
def merged : Right → Stack
  | .last n => .last n
  | .more n s => .more (n+1) s

theorem packet (r : Right) : P 1 ++ right r = false::enc (merged r) := by
  cases r with
  | last n =>
    simp only [P,right,merged,enc,List.cons_append,List.nil_append]
    rw [show 3*n+3=(3*n+1)+1+1 by omega]; rfl
  | more n s =>
    simp only [P,right,merged,enc,List.cons_append,List.nil_append]
    rw [show 3*(n+1)+2=(3*n+3)+1+1 by omega]; rfl

theorem packets (n : Nat) (r : Right) :
    P (n+1) ++ right r = false::enc (twos n (merged r)) := by
  rw [P_snoc, List.append_assoc, packet, enc_twos]

def bump : Right → Right
  | .last n => .last (n+1)
  | .more n s => .more (n+1) s

theorem right_bump (r : Right) : right (bump r) = o 3 ++ right r := by
  cases r with
  | last n =>
    simp only [bump,right]; rw [show 3*(n+1)+1=3+(3*n+1) by omega,o_add]
  | more n s =>
    simp only [bump,right]; rw [show 3*(n+1)+3=3+(3*n+3) by omega,o_add,List.append_assoc]

-- Extra 0 before a left stack or the empty tape.
def leftOpt : Option Stack → List Bool
  | none => []
  | some s => false::enc s

def optAdd (n : Nat) : Option Stack → Stack
  | none => .last n
  | some s => add (n+1) s

theorem drainOpt (n : Nat) (s : Stack) (l : Option Stack) :
    run0 table (3*(3*n+2)+3) (B (leftOpt l) (false::enc (.more n s))) =
      some (B (false::enc (optAdd n l)) (right (rightOf s))) := by
  cases l with
  | none =>
    have h : run0 table 3 (B [] (false::enc (.more n s))) =
      some (B [false,true] (false::(o (3*n+1) ++ false::enc s))) := by
      simp only [enc]; rw [show 3*n+2=(3*n+1)+1 by omega,o]; rfl
    have hh := join0 (join0 h (drain (3*n+1) [true] (false::enc s))) (sep (o (3*n+1) ++ [true]) (enc s))
    rw [show 3*(3*n+2)+3=3+3*(3*n+1)+3 by omega]
    rw [rightOf_eq]
    simp only [optAdd,enc,leftOpt]
    rw [o_snoc] at hh
    exact hh
  | some l =>
    have h := join0 (drain (3*n+2) (enc l) (false::enc s)) (sep (o (3*n+2) ++ enc l) (enc s))
    rw [rightOf_eq]
    simp only [leftOpt,enc,optAdd,enc_add]
    rw [show 3*(n+1)=(3*n+2)+1 by omega,o]
    exact h

theorem frontPackets (n : Nat) (s : Stack) :
    P (n+1) ++ true::enc s = false::enc (twos n (add 1 s)) := by
  rw [P_snoc, List.append_assoc, enc_twos, enc_add]
  rfl

theorem terminalTurn (k : Nat) (L : List Bool) :
    run0 table (1+3*k+3+3*k) (B (false::L) (right (.last k))) =
      some (B (o 3++L) (right (.last k))) := by
  have e : right (.last k) = o (3*k) ++ [true] := by
    change o (3*k+1) = o (3*k) ++ [true]
    rw [o_snoc]
  have h := join0 (enter L (o (3*k)++[true])) (forward k (true::L) [true])
  have h := join0 h (turnLast (P k++true::L))
  have h := join0 h (crossP k (true::L) [true])
  rw [e]
  exact h

theorem pivotPrep (n a : Nat) (l : Stack) (R : List Bool) :
    run0 table (1+3*(n+1)+2+3*a)
      (B (false::enc l) (o (3*(n+1))++false::true::(o a++R))) =
    some (B (false::(o a++false::enc (twos n (add 1 l)))) (false::R)) := by
  have h := join0 (enter (enc l) (o (3*(n+1))++false::true::(o a++R)))
    (forward (n+1) (true::enc l) (false::true::(o a++R)))
  have h := join0 h (turnMore (P (n+1)++true::enc l) (o a++R))
  have h := join0 h (drain a (P (n+1)++true::enc l) R)
  rw [frontPackets] at h
  exact h

inductive Phase where
  | pivot (l : Stack) (r : Right)
  | terminal (n : Nat) (s : Stack) (k : Nat)
  | sweep (s : Stack) (n : Nat) (t : Stack)
  | draining (l : Option Stack) (n : Nat) (s : Stack)

def cfg : Phase → Z0
  | .pivot l r => B (false::enc l) (right r)
  | .terminal n s k => B (false::enc (.last n)++false::enc s) (right (.last k))
  | .sweep s n t => B (enc s) (right (.more n t))
  | .draining l n s => B (leftOpt l) (false::enc (.more n s))

structure Transition (p : Phase) where
  cost : Nat
  next : Phase
  live : run0 table cost (cfg p) = some (cfg next)
  pos : 0 < cost

def transition (p : Phase) : Transition p := by
  cases p with
  | pivot l r =>
    cases r with
    | more n s =>
      cases s with
      | more m s =>
        refine ⟨1+3*(n+1)+2+3*(3*m+1)+3,
          .pivot (.more m (twos n (add 1 l))) (rightOf s), ?_, by omega⟩
        have h := pivotPrep n (3*m+1) l (false::enc s)
        have h := join0 h (sep (o (3*m+1)++false::enc (twos n (add 1 l))) (enc s))
        change run0 table _ (B (false::enc l) (right (.more n (.more m s)))) = some (B (false::enc (.more m (twos n (add 1 l)))) (right (rightOf s)))
        rw [rightOf_eq]
        simp only [right,enc]
        rw [show 3*(n+1)=3*n+3 by omega] at h
        rw [show 3*m+2=(3*m+1)+1 by omega,o]
        exact h
      | last m =>
        refine ⟨1+3*(n+1)+2+3*(3*m+2)+3,
          .terminal m (twos n (add 1 l)) 0, ?_, by omega⟩
        have h := pivotPrep n (3*m+2) l []
        have h := join0 h (endDrain (o (3*m+2)++false::enc (twos n (add 1 l))))
        simp only [cfg,right,enc,List.append_nil] at *
        rw [show 3*(n+1)=3*n+3 by omega] at h
        rw [show 3*m+3=(3*m+2)+1 by omega,o]
        exact h
    | last k =>
      cases l with
      | last n =>
        refine ⟨1+3*k+3+3*k+3*(n+2),.draining none 0 (twos n (.last k)),?_,by omega⟩
        have h := terminalTurn k (enc (.last n))
        have h2 := back (n+2) [] (right (.last k))
        rw [List.append_nil,show 3*(n+2)=3+(3*n+3) by omega,o_add] at h2
        have h := join0 h h2
        rw [show n+2=(n+1)+1 by omega,packets] at h
        rw [show 3*(n+2)=3+(3*n+3) by omega]
        exact h
      | more n s =>
        refine ⟨1+3*k+3+3*k+3*(n+1)+3,.sweep s 0 (twos n (.last k)),?_,by omega⟩
        have h := terminalTurn k (enc (.more n s))
        have h2 := back (n+1) (true::true::false::enc s) (right (.last k))
        have e : o 3 ++ enc (.more n s) = o (3*(n+1)) ++ true::true::false::enc s := by
          simp only [enc]; rw [show 3*n+2=3*n+2 by omega,o_add,show 3*(n+1)=3+3*n by omega,o_add]
          simp only [List.append_assoc]; rfl
        rw [← e] at h2
        have h := join0 (join0 h h2) (cross (enc s) (P (n+1)++right (.last k)))
        rw [packets] at h
        exact h
  | terminal n s k =>
    refine ⟨1+3*k+3+3*k+3*(n+2),.draining (some s) 0 (twos n (.last k)),?_,by omega⟩
    have h := terminalTurn k (enc (.last n)++false::enc s)
    have h2 := back (n+2) (false::enc s) (right (.last k))
    rw [show 3*(n+2)=3+(3*n+3) by omega,o_add,List.append_assoc] at h2
    have h := join0 h h2
    rw [show n+2=(n+1)+1 by omega,packets] at h
    rw [show 3*(n+2)=3+(3*n+3) by omega]
    exact h
  | sweep s n t =>
    cases s with
    | last m =>
      cases m with
      | zero =>
        refine ⟨3,.draining none (n+1) t,?_,by omega⟩
        have h := back 1 [] (right (.more n t))
        rw [packet] at h
        exact h
      | succ m =>
        refine ⟨3*(m+2),.draining none 0 (twos m (.more (n+1) t)),?_,by omega⟩
        have h := back (m+2) [] (right (.more n t))
        rw [show m+2=(m+1)+1 by omega,packets] at h
        change run0 table _ (B (o (3*(m+1)+3)) (right (.more n t))) = _
        rw [show 3*(m+1)+3=3*(m+2) by omega, show m+2=(m+1)+1 by omega]
        rw [List.append_nil] at h
        exact h
    | more m s =>
      cases m with
      | zero =>
        refine ⟨3,.sweep s (n+1) t,?_,by omega⟩
        have h := cross (enc s) (right (.more n t))
        rw [← right_bump] at h
        exact h
      | succ m =>
        refine ⟨3*(m+1)+3,.sweep s 0 (twos m (.more (n+1) t)),?_,by omega⟩
        have h := back (m+1) (true::true::false::enc s) (right (.more n t))
        have h := join0 h (cross (enc s) (P (m+1)++right (.more n t)))
        rw [packets] at h
        change run0 table _ (B (enc (.more (m+1) s)) (right (.more n t))) = some (B (enc s) (right (.more 0 (twos m (.more (n+1) t)))))
        simp only [enc,right]
        rw [o_add,List.append_assoc]
        exact h
  | draining l n s =>
    exact ⟨3*(3*n+2)+3,.pivot (optAdd n l) (rightOf s),drainOpt n s l,by omega⟩

def phases : Nat → Phase
  | 0 => .pivot (.last 0) (.more 0 (.more 0 (.more 0 (.more 0 (.last 1)))))
  | n+1 => (transition (phases n)).next

def family (n : Nat) : Z0 := cfg (phases n)
def cost (n : Nat) : Nat := (transition (phases n)).cost

theorem seed : run0 table 193 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) :=
  (transition (phases n)).live

theorem positive (n : Nat) : 0 < cost n := (transition (phases n)).pos

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 193 cost seed positive growth m hm

#print axioms growth
#print axioms never
end BB6.Agent32Raw30OneREOneRDR91
