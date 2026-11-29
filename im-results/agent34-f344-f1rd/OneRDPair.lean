import SweepPumping
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent34F344F1.OneRDPair
open BB6Coverage BB6Coverage.Agent31Pump

def table (long : Bool) : PartialMachine :=
  FAR.fromCodes [7,9,0,24,14,9,18,3,23,16,if long then 14 else 9,15]
def E (L R : List Bool) : Z0 := ⟨4,L,R⟩
def C (L R : List Bool) : Z0 := ⟨2,R.headD false::L,R.tail⟩
def z (n : Nat) := List.replicate n false
def o (n : Nat) := List.replicate n true
def two : List Bool := [true,true]
def four : List Bool := [true,true,true,true]
def block : List Bool := [false,true,true]
def Exec (long : Bool) (a b : Z0) : Prop := ∃ k, 0<k ∧ run0 (table long) k a = some b

theorem Exec.of {long k a b} (hk : 0<k) (h : run0 (table long) k a = some b) : Exec long a b := ⟨k,hk,h⟩
theorem Exec.trans {long a b c} (h : Exec long a b) (g : Exec long b c) : Exec long a c := by
  obtain ⟨k,hk,hr⟩ := h
  obtain ⟨j,hj,hs⟩ := g
  exact ⟨k+j,by omega,join0 hr hs⟩
theorem Exec.prefix {long a b c k} (h : run0 (table long) k a = some b) (g : Exec long b c) : Exec long a c := by
  obtain ⟨j,hj,hs⟩ := g
  exact ⟨k+j,by omega,join0 h hs⟩

theorem rep_add (b : Bool) (m n : Nat) : List.replicate (m+n) b = List.replicate m b ++ List.replicate n b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m+1+n=m+n+1 by omega]
    simp only [List.replicate_succ,List.cons_append,ih]
theorem rep_cons (b : Bool) (n : Nat) (L : List Bool) : List.replicate n b ++ b::L = b::List.replicate n b ++ L := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.cons_append,ih]
theorem z_add (m n : Nat) : z (m+n) = z m ++ z n := rep_add false m n
theorem o_add (m n : Nat) : o (m+n) = o m ++ o n := rep_add true m n

theorem erase (long : Bool) (k : Nat) (L R : List Bool) :
    run0 (table long) k (E (o k ++ L) R) = some (E L (z k ++ R)) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h : run0 (table long) 1 (E (o (k+1) ++ L) R) = some (E (o k ++ L) (false::R)) := rfl
    have H := join0 h (ih (false::R))
    have he : z k ++ false::R = z (k+1) ++ R := rep_cons false k R
    rw [he] at H
    simpa only [Nat.add_comm 1 k] using H

theorem erase1 (long : Bool) (L R : List Bool) : Exec long (E (true::L) R) (E L (false::R)) := Exec.of (by decide : 0<1) rfl

theorem scanC (long : Bool) (n : Nat) (L S : List Bool) :
    run0 (table long) n (C L (o n ++ false::S)) = some (C (z n ++ L) (false::S)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h : run0 (table long) 1 (C L (o (n+1) ++ false::S)) = some (C (false::L) (o n ++ false::S)) := by cases n <;> rfl
    have H := join0 h (ih (false::L))
    rw [show z n ++ false::L = z (n+1) ++ L from rep_cons false n L] at H
    simpa only [Nat.add_comm 1 n] using H

theorem load_start (long : Bool) (L R : List Bool) :
    Exec long (E (false::L) (false::R)) (C (false::true::L) R) := by
  cases long
  · exact Exec.of (by decide : 0<2) rfl
  · exact Exec.of (by decide : 0<4) rfl

theorem load_start_nil (long : Bool) (R : List Bool) :
    Exec long (E [] (false::R)) (C [false,true] R) := by
  cases long
  · exact Exec.of (by decide : 0<2) rfl
  · exact Exec.of (by decide : 0<4) rfl

theorem load_end (long : Bool) (n : Nat) (L S : List Bool) :
    run0 (table long) 2 (C (z n ++ false::true::L) (false::S)) = some (E (z n ++ true::L) (two++S)) := by
  rw [show z n ++ false::true::L = false::(z n ++ true::L) from rep_cons false n (true::L)]
  rfl

theorem load (long : Bool) (n : Nat) (L S : List Bool) :
    Exec long (E (false::L) (false::(o n ++ false::S))) (E (z n ++ true::L) (two++S)) := by
  have a := load_start long L (o n ++ false::S)
  have b := scanC long n (false::true::L) S
  have c := load_end long n L S
  exact a.trans (Exec.prefix b (Exec.of (by decide : 0<2) c))

theorem load_nil (long : Bool) (n : Nat) (S : List Bool) :
    Exec long (E [] (false::(o n ++ false::S))) (E (z n ++ [true]) (two++S)) := by
  have a := load_start_nil long (o n ++ false::S)
  have b := scanC long n [false,true] S
  have c := load_end long n [] S
  exact a.trans (Exec.prefix b (Exec.of (by decide : 0<2) c))

theorem turn (long : Bool) (L S : List Bool) :
    run0 (table long) 8 (E (false::L) (two++false::false::S)) = some (E (o 3 ++ L) (two++S)) := rfl

theorem turn_nil (long : Bool) (L : List Bool) :
    run0 (table long) 8 (E (false::L) two) = some (E (o 3 ++ L) two) := rfl

theorem scan4 (long : Bool) (L S : List Bool) :
    run0 (table long) 7 (E (false::L) (four++false::S)) = some (E (false::(o 3 ++ L)) (two++S)) := rfl

theorem scan4_nil (long : Bool) (L : List Bool) :
    run0 (table long) 7 (E (false::L) four) = some (E (false::(o 3 ++ L)) two) := rfl

theorem repeat_scan (long : Bool) (j : Nat) (L S : List Bool) :
    run0 (table long) (7*j) (E (false::L) (four++rep block j++S)) =
      some (E (false::(o (3*j)++L)) (four++S)) := by
  induction j generalizing L with
  | zero => rfl
  | succ j ih =>
    have h := scan4 long L (two++rep block j++S)
    have h' : run0 (table long) 7 (E (false::L) (four++rep block (j+1)++S)) =
        some (E (false::(o 3++L)) (four++rep block j++S)) := by
      simpa only [rep,block,two,four,List.append_assoc,List.cons_append,List.nil_append] using h
    have H := join0 h' (ih (o 3++L))
    rw [show 7*(j+1)=7+7*j by omega]
    rw [show 3*(j+1)=3*j+3 by omega,o_add,List.append_assoc]
    simpa only [List.append_assoc] using H

theorem finish_pair (long : Bool) (n : Nat) (L R : List Bool) :
    Exec long (E (true::false::L) (false::(o n++R)))
      (E L (false::(o (n+2)++R))) := by
  have a := erase1 long (false::L) (false::(o n++R))
  have b := load long 0 L (o n++R)
  have c := erase1 long L (two++o n++R)
  have H := a.trans (b.trans c)
  rw [show n+2=2+n by omega,o_add]
  simpa only [show o 2 = two by rfl,List.append_assoc] using H

-- P consumes a pair stack with a sufficient zero gap.
def P (long : Bool) (n : Nat) : Prop := ∀ L S : List Bool,
  Exec long (E (z (2*(n+1))++L) (two++z (3*n+2)++S))
    (E L (false::(o (2*(n+1))++z (3*n+1)++two++S)))

-- Q handles the two-ones terminal with repeated 011 blocks, followed by 000.
def Q (long : Bool) (n : Nat) : Prop := ∀ (j : Nat) (L S : List Bool),
  Exec long (E (z (2*(n+1))++L) (two++z (3*n)++two++rep block j++z 3++S))
    (E L (false::(o (2*(n+1))++z (3*n+4+3*j)++two++S)))

-- Qnil is the same transformation when the tail consists of implicit blanks.
def Qnil (long : Bool) (n : Nat) : Prop := ∀ (j : Nat) (L : List Bool),
  Exec long (E (z (2*(n+1))++L) (two++z (3*n)++two++rep block j))
    (E L (false::(o (2*(n+1))++z (3*n+4+3*j)++two)))

theorem p0 (long : Bool) : P long 0 := by
  intro L S
  have a := turn long (false::L) S
  have b := erase long 3 (false::L) (two++S)
  have c := load long 0 L (false::(two++S))
  have d := erase1 long L (two++false::(two++S))
  exact Exec.prefix (join0 a b) (c.trans d)

-- Final Q-base frame after all repeated 011 blocks have been scanned.
theorem qbase_finish (long : Bool) (j : Nat) (L S : List Bool) :
    Exec long (E (o (3*(j+2))++false::L) (two++S))
      (E L (false::(two++z (4+3*j)++two++S))) := by
  have a := erase long (3*(j+2)) (false::L) (two++S)
  have b := load long 0 L (z (4+3*j)++two++S)
  have c := erase1 long L (two++z (4+3*j)++two++S)
  have H := b.trans c
  apply Exec.prefix a
  rw [show 3*(j+2)=2+(4+3*j) by omega,z_add]
  simpa only [show z 2 = [false,false] by rfl,show o 0 = [] by rfl,List.cons_append,List.nil_append,List.append_assoc] using H

theorem q0 (long : Bool) : Q long 0 := by
  intro j L S
  have a := repeat_scan long j (false::L) (z 3++S)
  have b := scan4 long (o (3*j)++false::L) (false::false::S)
  have c := turn long (o 3++o (3*j)++false::L) S
  have H := join0 (join0 a b) c
  -- normalize both repeated groups at the endpoint
  have he' : o 3 ++ (o 3 ++ (o (3*j) ++ false::L)) = o (3*(j+2)) ++ false::L := by
    rw [show 3*(j+2)=3+(3+3*j) by omega,o_add 3 (3+3*j),o_add 3 (3*j)]
    simp only [List.append_assoc]
  simp only [List.append_assoc,he'] at H
  have d := qbase_finish long j L S
  have H' : run0 (table long) (7*j+7+8) (E (false::false::L) (two++z 0++two++rep block j++z 3++S)) = some (E (o (3*(j+2))++false::L) (two++S)) := by
    simpa only [show z 0 = [] by rfl,List.append_nil,show two++two = four by rfl,List.append_assoc] using H
  exact Exec.prefix H' d

theorem qnil0 (long : Bool) : Qnil long 0 := by
  intro j L
  have a := repeat_scan long j (false::L) []
  have b := scan4_nil long (o (3*j)++false::L)
  have c := turn_nil long (o 3++o (3*j)++false::L)
  simp only [List.append_nil] at a
  have H := join0 (join0 a b) c
  have he' : o 3 ++ (o 3 ++ (o (3*j) ++ false::L)) = o (3*(j+2)) ++ false::L := by
    rw [show 3*(j+2)=3+(3+3*j) by omega,o_add 3 (3+3*j),o_add 3 (3*j)]
    simp only [List.append_assoc]
  simp only [List.append_assoc,he'] at H
  have d := qbase_finish long j L []
  simp only [List.append_nil] at d
  exact Exec.prefix H d

-- One induction step shared by P, Q and Qnil. P consumes the first n+1
-- pairs; reloading those pairs turns the remaining obligation into Q.
theorem advance (long : Bool) (n : Nat) (h : P long n) (L S T : List Bool)
    (hq : Exec long
      (E (z (2*(n+1))++true::false::L) (two++z (3*n)++two++S))
      (E (true::false::L) (false::(o (2*(n+1))++T)))) :
    Exec long (E (z (2*(n+2))++L) (two++z (3*n+2)++S))
      (E L (false::(o (2*(n+2))++T))) := by
  have a := h (false::false::L) S
  have b := load long (2*(n+1)) (false::L) (z (3*n)++two++S)
  have a' : Exec long (E (z (2*(n+2))++L) (two++z (3*n+2)++S))
      (E (false::false::L) (false::(o (2*(n+1))++false::(z (3*n)++two++S)))) := by
    rw [show 2*(n+2)=2*(n+1)+2 by omega,z_add]
    simpa only [show z 2 = [false,false] by rfl,show z (3*n+1)=false::z (3*n) by rfl,
      List.append_assoc,List.cons_append,List.nil_append] using a
  have b' : Exec long
      (E (false::false::L) (false::(o (2*(n+1))++false::(z (3*n)++two++S))))
      (E (z (2*(n+1))++true::false::L) (two++z (3*n)++two++S)) := by
    simpa only [List.append_assoc] using b
  have d := finish_pair long (2*(n+1)) L T
  rw [show 2*(n+1)+2=2*(n+2) by omega] at d
  exact a'.trans (b'.trans (hq.trans d))

theorem p_succ (long : Bool) (n : Nat) (hp : P long n) (hq : Q long n) : P long (n+1) := by
  intro L S
  have b := hq 0 (true::false::L) S
  have b' : Exec long
      (E (z (2*(n+1))++true::false::L) (two++z (3*n)++two++(z 3++S)))
      (E (true::false::L) (false::(o (2*(n+1))++(z (3*n+4)++two++S)))) := by
    simpa only [rep,List.append_nil,Nat.mul_zero,Nat.add_zero,List.append_assoc] using b
  have H := advance long n hp L (z 3++S) (z (3*n+4)++two++S) b'
  rw [show 3*(n+1)+2=(3*n+2)+3 by omega,z_add]
  rw [show 3*(n+1)+1=3*n+4 by omega]
  simpa only [List.append_assoc] using H

theorem q_succ (long : Bool) (n : Nat) (hp : P long n) (hq : Q long n) : Q long (n+1) := by
  intro j L S
  let U := block++rep block j++z 3++S
  let T := z (3*n+4+3*(j+1))++two++S
  have b := hq (j+1) (true::false::L) S
  have b' : Exec long
      (E (z (2*(n+1))++true::false::L) (two++z (3*n)++two++U))
      (E (true::false::L) (false::(o (2*(n+1))++T))) := by
    simpa only [U,T,rep,List.append_assoc] using b
  have H := advance long n hp L U T b'
  rw [show 3*(n+1)=3*n+2+1 by omega,z_add]
  rw [show 3*n+2+1+4+3*j=3*n+4+3*(j+1) by omega]
  simpa only [U,T,show z 1++two=block by rfl,List.append_assoc] using H

theorem qnil_succ (long : Bool) (n : Nat) (hp : P long n) (hq : Qnil long n) : Qnil long (n+1) := by
  intro j L
  let U := block++rep block j
  let T := z (3*n+4+3*(j+1))++two
  have b := hq (j+1) (true::false::L)
  have b' : Exec long
      (E (z (2*(n+1))++true::false::L) (two++z (3*n)++two++U))
      (E (true::false::L) (false::(o (2*(n+1))++T))) := by
    simpa only [U,T,rep,List.append_assoc] using b
  have H := advance long n hp L U T b'
  rw [show 3*(n+1)=3*n+2+1 by omega,z_add]
  rw [show 3*n+2+1+4+3*j=3*n+4+3*(j+1) by omega]
  simpa only [U,T,show z 1++two=block by rfl,List.append_assoc] using H

theorem all_frames (long : Bool) (n : Nat) : P long n ∧ Q long n ∧ Qnil long n := by
  induction n with
  | zero => exact ⟨p0 long,q0 long,qnil0 long⟩
  | succ n ih => exact ⟨p_succ long n ih.1 ih.2.1,q_succ long n ih.1 ih.2.1,qnil_succ long n ih.1 ih.2.2⟩

def seed (n : Nat) : Z0 := E [] (false::(o (2*(n+1))++z (3*n+1)++two))

theorem seed_return (long : Bool) (n : Nat) : Exec long (seed n) (seed (n+1)) := by
  have a := load_nil long (2*(n+1)) (z (3*n)++two)
  have b := (all_frames long n).2.2 0 [true]
  have c := erase1 long [] (false::(o (2*(n+1))++z (3*n+4)++two))
  have d := load_nil long 0 (o (2*(n+1))++z (3*n+4)++two)
  have e := erase1 long [] (two++o (2*(n+1))++z (3*n+4)++two)
  have b' : Exec long (E (z (2*(n+1))++[true]) (two++(z (3*n)++two)))
      (E [true] (false::(o (2*(n+1))++z (3*n+4)++two))) := by
    simpa only [rep,List.append_nil,Nat.mul_zero,Nat.add_zero,List.append_assoc] using b
  have d' : Exec long (E [] (false::false::(o (2*(n+1))++z (3*n+4)++two)))
      (E [true] (two++o (2*(n+1))++z (3*n+4)++two)) := by
    simpa only [show o 0=[] by rfl,show z 0=[] by rfl,List.nil_append,List.append_assoc] using d
  have H := a.trans (b'.trans (c.trans (d'.trans e)))
  unfold seed
  rw [show 2*(n+1+1)=2+2*(n+1) by omega,o_add]
  rw [show 3*(n+1)+1=3*n+4 by omega]
  simpa only [seed,rep,List.append_nil,Nat.mul_zero,Nat.add_zero,
    show z (3*n+1)=false::z (3*n) by rfl,show o 0=[] by rfl,
    show o 2=two by rfl,List.nil_append,List.append_assoc,List.cons_append] using H

def entry (long : Bool) : Nat := if long then 23 else 21

theorem first (long : Bool) : run0 (table long) (entry long) ⟨0,[],[]⟩ = some (seed 0) := by cases long <;> rfl

theorem live (long : Bool) (n : Nat) : ∃ t k, n≤t ∧ run0 (table long) t ⟨0,[],[]⟩ = some (seed k) := by
  induction n with
  | zero => exact ⟨entry long,0,by omega,first long⟩
  | succ n ih =>
    obtain ⟨t,k,ht,h⟩ := ih
    obtain ⟨d,hd,hs⟩ := seed_return long k
    exact ⟨t+d,k+1,by omega,join0 h hs⟩

/-- Original raw-machine transfer: arbitrary positive live prefixes preclude
    a halting transition for every compatible completion. -/
theorem never (long : Bool) (m : Machine) (hm : compatible (table long) m) : NeverHalts m := by
  intro n
  obtain ⟨t,k,ht,hr⟩ := live long n
  have hz : (BB6Coverage.Agent50Zipper.zrun (table long) t start).map project = some (seed k) :=
    (run_project (table long) t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun (table long) t start with
  | none => simp [h] at hz
  | some a =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound (table long) m hm t start a h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

theorem never471 (m : Machine) (hm : compatible (table false) m) : NeverHalts m := never false m hm
theorem never472 (m : Machine) (hm : compatible (table true) m) : NeverHalts m := never true m hm

#print axioms all_frames
#print axioms seed_return
#print axioms live
#print axioms never471
#print axioms never472
end BB6.Agent34F344F1.OneRDPair
