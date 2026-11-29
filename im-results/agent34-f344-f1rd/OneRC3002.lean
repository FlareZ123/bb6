import SweepPumping
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent34F344F1.OneRC3002
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := FAR.fromCodes [7,9,0,5,14,19,18,24,23,16,5,11]
def E (L R : List Bool) : Z0 := ⟨4,L,R⟩
def B (L R : List Bool) : Z0 := ⟨1,R.headD false::L,R.tail⟩
def z (n : Nat) := List.replicate n false
def o (n : Nat) := List.replicate n true
def two : List Bool := [true,true]
def four : List Bool := [true,true,true,true]
def block : List Bool := [false,true,true]
def Exec (a b : Z0) : Prop := ∃ k, 0<k ∧ run0 (table) k a = some b

theorem Exec.of {k a b} (hk : 0<k) (h : run0 (table) k a = some b) : Exec a b := ⟨k,hk,h⟩
theorem Exec.trans {a b c} (h : Exec a b) (g : Exec b c) : Exec a c := by
  obtain ⟨k,hk,hr⟩ := h
  obtain ⟨j,hj,hs⟩ := g
  exact ⟨k+j,by omega,join0 hr hs⟩
theorem Exec.prefix {a b c k} (h : run0 (table) k a = some b) (g : Exec b c) : Exec a c := by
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

theorem erase (k : Nat) (L R : List Bool) :
    run0 (table) k (E (o k ++ L) R) = some (E L (z k ++ R)) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h : run0 (table) 1 (E (o (k+1) ++ L) R) = some (E (o k ++ L) (false::R)) := rfl
    have H := join0 h (ih (false::R))
    have he : z k ++ false::R = z (k+1) ++ R := rep_cons false k R
    rw [he] at H
    simpa only [Nat.add_comm 1 k] using H

theorem erase1 (L R : List Bool) : Exec (E (true::L) R) (E L (false::R)) := Exec.of (by decide : 0<1) rfl

theorem scanB (n : Nat) (L S : List Bool) :
    run0 (table) n (B L (o n ++ false::S)) = some (B (z n ++ L) (false::S)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h : run0 (table) 1 (B L (o (n+1) ++ false::S)) = some (B (false::L) (o n ++ false::S)) := by cases n <;> rfl
    have H := join0 h (ih (false::L))
    rw [show z n ++ false::L = z (n+1) ++ L from rep_cons false n L] at H
    simpa only [Nat.add_comm 1 n] using H

theorem load_start (L R : List Bool) :
    Exec (E (false::L) (false::R)) (B (false::true::L) R) := Exec.of (by decide : 0<2) rfl

theorem load_start_nil (R : List Bool) :
    Exec (E [] (false::R)) (B [false,true] R) := Exec.of (by decide : 0<2) rfl

theorem load_end (n : Nat) (L S : List Bool) :
    run0 table 6 (B (z n ++ false::true::L) (false::S)) = some (E (z n ++ true::L) (two++S)) := by
  rw [show z n ++ false::true::L = false::(z n ++ true::L) from rep_cons false n (true::L)]
  rfl

theorem load (n : Nat) (L S : List Bool) :
    Exec (E (false::L) (false::(o n ++ false::S))) (E (z n ++ true::L) (two++S)) := by
  have a := load_start L (o n ++ false::S)
  have b := scanB n (false::true::L) S
  have c := load_end n L S
  exact a.trans (Exec.prefix b (Exec.of (by decide : 0<6) c))

theorem load_nil (n : Nat) (S : List Bool) :
    Exec (E [] (false::(o n ++ false::S))) (E (z n ++ [true]) (two++S)) := by
  have a := load_start_nil (o n ++ false::S)
  have b := scanB n [false,true] S
  have c := load_end n [] S
  exact a.trans (Exec.prefix b (Exec.of (by decide : 0<6) c))

theorem turn (L S : List Bool) :
    run0 table 8 (E (false::L) (false::false::S)) = some (E (true::L) (two++S)) := rfl

theorem turn_nil (L : List Bool) :
    run0 table 8 (E (false::L) []) = some (E (true::L) two) := rfl

theorem scan (L S : List Bool) :
    run0 table 3 (E (false::L) (two++false::S)) = some (E (false::(o 3 ++ L)) S) := rfl

theorem scan_nil (L : List Bool) :
    run0 table 3 (E (false::L) two) = some (E (false::(o 3 ++ L)) []) := rfl

def blockR : List Bool := [true,true,false]

theorem repeat_scan (j : Nat) (L S : List Bool) :
    run0 table (3*j) (E (false::L) (rep blockR j++S)) =
      some (E (false::(o (3*j)++L)) S) := by
  induction j generalizing L with
  | zero => rfl
  | succ j ih =>
    have h := scan L (rep blockR j++S)
    have H := join0 h (ih (o 3++L))
    rw [show 3*(j+1)=3+3*j by omega]
    rw [show 3+3*j=3*j+3 by omega,o_add,List.append_assoc]
    rw [show 3*j+3=3+3*j by omega]
    exact H

theorem rotate (j : Nat) (S : List Bool) : two++rep block j++S=rep blockR j++two++S := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [rep,List.append_assoc] at *
    rw [← List.append_assoc two block,show two++block=blockR++two by rfl,List.append_assoc,ih]

theorem finish_pair (n : Nat) (L R : List Bool) :
    Exec (E (true::false::L) (false::(o n++R)))
      (E L (false::(o (n+2)++R))) := by
  have a := erase1 (false::L) (false::(o n++R))
  have b := turn L (o n++R)
  have c := erase1 L (two++o n++R)
  have H := a.trans (Exec.prefix b c)
  rw [show n+2=2+n by omega,o_add]
  simpa only [show o 2 = two by rfl,List.append_assoc] using H

-- P consumes a pair stack with a sufficient zero gap.
def P (n : Nat) : Prop := ∀ L S : List Bool,
  Exec (E (z (2*(n+1))++L) (two++z (3*n+3)++S))
    (E L (false::(o (2*(n+1))++z (3*n+2)++two++S)))

-- Q handles the two-ones terminal with repeated 011 blocks, followed by 000.
def Q (n : Nat) : Prop := ∀ (j : Nat) (L S : List Bool),
  Exec (E (z (2*(n+1))++L) (two++z (3*n+1)++two++rep block j++z 3++S))
    (E L (false::(o (2*(n+1))++z (3*n+5+3*j)++two++S)))

-- Qnil is the same transformation when the tail consists of implicit blanks.
def Qnil (n : Nat) : Prop := ∀ (j : Nat) (L : List Bool),
  Exec (E (z (2*(n+1))++L) (two++z (3*n+1)++two++rep block j))
    (E L (false::(o (2*(n+1))++z (3*n+5+3*j)++two)))

theorem p0 : P 0 := by
  intro L S
  have a := scan (false::L) (false::false::S)
  have b := turn (o 3++false::L) S
  have c := erase 4 (false::L) (two++S)
  have d := turn L (false::false::two++S)
  have e := erase1 L (two++false::false::two++S)
  exact Exec.prefix (join0 (join0 (join0 a b) c) d) e

-- Final Q-base frame after all repeated 011 blocks have been scanned.
theorem qbase_finish (j : Nat) (L S : List Bool) :
    Exec (E (o (3*(j+2)+1)++false::L) (two++S))
      (E L (false::(two++z (5+3*j)++two++S))) := by
  have a := erase (3*(j+2)+1) (false::L) (two++S)
  have b := turn L (z (5+3*j)++two++S)
  have c := erase1 L (two++z (5+3*j)++two++S)
  apply Exec.prefix a
  rw [show 3*(j+2)+1=2+(5+3*j) by omega,z_add]
  simpa only [show z 2 = [false,false] by rfl,List.cons_append,List.nil_append,List.append_assoc] using Exec.prefix b c

theorem q0 : Q 0 := by
  intro j L S
  have a := repeat_scan (j+1) (false::L) (two++z 3++S)
  have b := scan (o (3*(j+1))++false::L) (false::false::S)
  have c := turn (o 3++o (3*(j+1))++false::L) S
  have H := join0 (join0 a b) c
  have he : true::(o 3++(o (3*(j+1))++false::L)) = o (3*(j+2)+1) ++ false::L := by
    rw [show 3*(j+2)+1=1+(3+3*(j+1)) by omega,o_add 1 _,o_add 3 _]
    rfl
  simp only [List.append_assoc,he] at H
  have H' : run0 table (3*(j+1)+3+8) (E (false::false::L) (two++z 1++two++rep block j++z 3++S)) = some (E (o (3*(j+2)+1)++false::L) (two++S)) := by
    rw [show two++z 1=blockR by rfl]
    simp only [List.append_assoc]
    have hrot := rotate j (z 3++S)
    simp only [List.append_assoc] at hrot
    rw [hrot]
    simpa only [List.append_assoc,rep] using H
  exact Exec.prefix H' (qbase_finish j L S)

theorem qnil0 : Qnil 0 := by
  intro j L
  have a := repeat_scan (j+1) (false::L) two
  have b := scan_nil (o (3*(j+1))++false::L)
  have c := turn_nil (o 3++o (3*(j+1))++false::L)
  have H := join0 (join0 a b) c
  have he : true::(o 3++(o (3*(j+1))++false::L)) = o (3*(j+2)+1) ++ false::L := by
    rw [show 3*(j+2)+1=1+(3+3*(j+1)) by omega,o_add 1 _,o_add 3 _]
    rfl
  simp only [List.append_assoc,he] at H
  have d := qbase_finish j L []
  simp only [List.append_nil] at d
  have H' : run0 table (3*(j+1)+3+8) (E (false::false::L) (two++z 1++two++rep block j)) = some (E (o (3*(j+2)+1)++false::L) two) := by
    rw [show two++z 1=blockR by rfl]
    have hrot := rotate j []
    simp only [List.append_nil] at hrot
    rw [List.append_assoc,hrot]
    simpa only [rep,List.append_assoc] using H
  exact Exec.prefix H' d

-- One induction step shared by P, Q and Qnil. P consumes the first n+1
-- pairs; reloading those pairs turns the remaining obligation into Q.
theorem advance (n : Nat) (h : P n) (L S T : List Bool)
    (hq : Exec
      (E (z (2*(n+1))++true::false::L) (two++z (3*n+1)++two++S))
      (E (true::false::L) (false::(o (2*(n+1))++T)))) :
    Exec (E (z (2*(n+2))++L) (two++z (3*n+3)++S))
      (E L (false::(o (2*(n+2))++T))) := by
  have a := h (false::false::L) S
  have b := load (2*(n+1)) (false::L) (z (3*n+1)++two++S)
  have a' : Exec (E (z (2*(n+2))++L) (two++z (3*n+3)++S))
      (E (false::false::L) (false::(o (2*(n+1))++false::(z (3*n+1)++two++S)))) := by
    rw [show 2*(n+2)=2*(n+1)+2 by omega,z_add]
    simpa only [show z 2 = [false,false] by rfl,show z (3*n+2)=false::z (3*n+1) by rfl,
      List.append_assoc,List.cons_append,List.nil_append] using a
  have b' : Exec
      (E (false::false::L) (false::(o (2*(n+1))++false::(z (3*n+1)++two++S))))
      (E (z (2*(n+1))++true::false::L) (two++z (3*n+1)++two++S)) := by
    simpa only [List.append_assoc] using b
  have d := finish_pair (2*(n+1)) L T
  rw [show 2*(n+1)+2=2*(n+2) by omega] at d
  exact a'.trans (b'.trans (hq.trans d))

theorem p_succ (n : Nat) (hp : P n) (hq : Q n) : P (n+1) := by
  intro L S
  have b := hq 0 (true::false::L) S
  have b' : Exec
      (E (z (2*(n+1))++true::false::L) (two++z (3*n+1)++two++(z 3++S)))
      (E (true::false::L) (false::(o (2*(n+1))++(z (3*n+5)++two++S)))) := by
    simpa only [rep,List.append_nil,Nat.mul_zero,Nat.add_zero,List.append_assoc] using b
  have H := advance n hp L (z 3++S) (z (3*n+5)++two++S) b'
  rw [show 3*(n+1)+3=(3*n+3)+3 by omega,z_add]
  rw [show 3*(n+1)+2=3*n+5 by omega]
  simpa only [List.append_assoc] using H

theorem q_succ (n : Nat) (hp : P n) (hq : Q n) : Q (n+1) := by
  intro j L S
  let U := block++rep block j++z 3++S
  let T := z (3*n+5+3*(j+1))++two++S
  have b := hq (j+1) (true::false::L) S
  have b' : Exec
      (E (z (2*(n+1))++true::false::L) (two++z (3*n+1)++two++U))
      (E (true::false::L) (false::(o (2*(n+1))++T))) := by
    simpa only [U,T,rep,List.append_assoc] using b
  have H := advance n hp L U T b'
  rw [show 3*(n+1)+1=3*n+3+1 by omega,z_add]
  rw [show 3*(n+1)+5+3*j=3*n+5+3*(j+1) by omega]
  simpa only [U,T,show z 1++two=block by rfl,List.append_assoc] using H

theorem qnil_succ (n : Nat) (hp : P n) (hq : Qnil n) : Qnil (n+1) := by
  intro j L
  let U := block++rep block j
  let T := z (3*n+5+3*(j+1))++two
  have b := hq (j+1) (true::false::L)
  have b' : Exec
      (E (z (2*(n+1))++true::false::L) (two++z (3*n+1)++two++U))
      (E (true::false::L) (false::(o (2*(n+1))++T))) := by
    simpa only [U,T,rep,List.append_assoc] using b
  have H := advance n hp L U T b'
  rw [show 3*(n+1)+1=3*n+3+1 by omega,z_add]
  rw [show 3*(n+1)+5+3*j=3*n+5+3*(j+1) by omega]
  simpa only [U,T,show z 1++two=block by rfl,List.append_assoc] using H

theorem all_frames (n : Nat) : P n ∧ Q n ∧ Qnil n := by
  induction n with
  | zero => exact ⟨p0,q0,qnil0⟩
  | succ n ih => exact ⟨p_succ n ih.1 ih.2.1,q_succ n ih.1 ih.2.1,qnil_succ n ih.1 ih.2.2⟩

def seed (n : Nat) : Z0 := E [] (false::(o (2*(n+1))++z (3*n+2)++two))

theorem seed_return (n : Nat) : Exec (seed n) (seed (n+1)) := by
  have a := load_nil (2*(n+1)) (z (3*n+1)++two)
  have b := (all_frames n).2.2 0 [true]
  have c := erase1 [] (false::(o (2*(n+1))++z (3*n+5)++two))
  have d := load_nil 0 (o (2*(n+1))++z (3*n+5)++two)
  have e := erase1 [] (two++o (2*(n+1))++z (3*n+5)++two)
  have b' : Exec (E (z (2*(n+1))++[true]) (two++(z (3*n+1)++two)))
      (E [true] (false::(o (2*(n+1))++z (3*n+5)++two))) := by
    simpa only [rep,List.append_nil,Nat.mul_zero,Nat.add_zero,List.append_assoc] using b
  have d' : Exec (E [] (false::false::(o (2*(n+1))++z (3*n+5)++two)))
      (E [true] (two++o (2*(n+1))++z (3*n+5)++two)) := by
    simpa only [show o 0=[] by rfl,show z 0=[] by rfl,List.nil_append,List.append_assoc] using d
  have H := a.trans (b'.trans (c.trans (d'.trans e)))
  unfold seed
  rw [show 2*(n+1+1)=2+2*(n+1) by omega,o_add]
  rw [show 3*(n+1)+2=3*n+5 by omega]
  simpa only [seed,rep,List.append_nil,Nat.mul_zero,Nat.add_zero,
    show z (3*n+2)=false::z (3*n+1) by rfl,show o 0=[] by rfl,
    show o 2=two by rfl,List.nil_append,List.append_assoc,List.cons_append] using H

theorem first : run0 table 29 ⟨0,[],[]⟩ = some (seed 0) := rfl

theorem live (n : Nat) : ∃ t k, n≤t ∧ run0 table t ⟨0,[],[]⟩ = some (seed k) := by
  induction n with
  | zero => exact ⟨29,0,by omega,first⟩
  | succ n ih =>
    obtain ⟨t,k,ht,h⟩ := ih
    obtain ⟨d,hd,hs⟩ := seed_return k
    exact ⟨t+d,k+1,by omega,join0 h hs⟩

#print axioms all_frames
#print axioms seed_return
#print axioms live
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,k,ht,hr⟩ := live n
  have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some (seed k) :=
    (run_project table t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some a =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm t start a h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms never
end BB6.Agent34F344F1.OneRC3002
