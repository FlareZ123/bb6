import OneRDPair
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent34F344F1.OneRDAlt
open BB6Coverage BB6Coverage.Agent31Pump
open OneRDPair (E C z o two block rep_add rep_cons z_add o_add)

def table (rightE : Bool) : PartialMachine := FAR.fromCodes [7,9,0,24,14,1,18,if rightE then 19 else 15,23,16,9,15]
def Exec (v : Bool) (a b : Z0) : Prop := ∃ k, 0<k ∧ run0 (table v) k a = some b

theorem Exec.of {v k a b} (hk : 0<k) (h : run0 (table v) k a = some b) : Exec v a b := ⟨k,hk,h⟩
theorem Exec.trans {v a b c} (h : Exec v a b) (g : Exec v b c) : Exec v a c := by
  obtain ⟨k,hk,hr⟩ := h
  obtain ⟨j,hj,hs⟩ := g
  exact ⟨k+j,by omega,join0 hr hs⟩
theorem Exec.prefix {v a b c k} (h : run0 (table v) k a = some b) (g : Exec v b c) : Exec v a c := by
  obtain ⟨j,hj,hs⟩ := g
  exact ⟨k+j,by omega,join0 h hs⟩

theorem erase (v : Bool) (k : Nat) (L R : List Bool) :
    run0 (table v) k (E (o k ++ L) R) = some (E L (z k ++ R)) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h : run0 (table v) 1 (E (o (k+1) ++ L) R) = some (E (o k ++ L) (false::R)) := rfl
    have H := join0 h (ih (false::R))
    rw [show z k ++ false::R = z (k+1) ++ R from rep_cons false k R] at H
    simpa only [Nat.add_comm 1 k] using H

theorem erase1 (v : Bool) (L R : List Bool) : Exec v (E (true::L) R) (E L (false::R)) := Exec.of (by decide : 0<1) rfl

theorem scanC (v : Bool) (n : Nat) (L S : List Bool) :
    run0 (table v) (2*n) (C L (o (2*n) ++ false::S)) = some (C (z (2*n) ++ L) (false::S)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h : run0 (table v) 2 (C L (o (2*(n+1)) ++ false::S)) = some (C (false::false::L) (o (2*n) ++ false::S)) := by cases n <;> rfl
    have H := join0 h (ih (false::false::L))
    rw [show z (2*n) ++ false::false::L = z (2*(n+1)) ++ L by rw [show 2*(n+1)=2*n+2 by omega,z_add,List.append_assoc]; rfl] at H
    rw [show 2*(n+1)=2+2*n by omega] at H ⊢
    exact H

theorem load_end (v : Bool) (n : Nat) (L S : List Bool) :
    run0 (table v) 2 (C (z n ++ false::true::L) (false::S)) = some (E (z n ++ true::L) (two++S)) := by
  rw [show z n ++ false::true::L = false::(z n ++ true::L) from rep_cons false n (true::L)]
  rfl

theorem load (v : Bool) (n : Nat) (L S : List Bool) :
    Exec v (E (false::L) (false::(o (2*n) ++ false::S))) (E (z (2*n) ++ true::L) (two++S)) := by
  have a : run0 (table v) 2 (E (false::L) (false::(o (2*n) ++ false::S))) = some (C (false::true::L) (o (2*n)++false::S)) := by cases n <;> rfl
  exact Exec.prefix (join0 a (scanC v n (false::true::L) S)) (Exec.of (by decide : 0<2) (load_end v (2*n) L S))

theorem load_nil (v : Bool) (n : Nat) (S : List Bool) :
    Exec v (E [] (false::(o (2*n) ++ false::S))) (E (z (2*n) ++ [true]) (two++S)) := by
  have a : run0 (table v) 2 (E [] (false::(o (2*n) ++ false::S))) = some (C [false,true] (o (2*n)++false::S)) := by cases n <;> rfl
  exact Exec.prefix (join0 a (scanC v n [false,true] S)) (Exec.of (by decide : 0<2) (load_end v (2*n) [] S))

theorem finish_pair (v : Bool) (n : Nat) (L R : List Bool) :
    Exec v (E (true::false::L) (false::(o n++R)))
      (E L (false::(o (n+2)++R))) := by
  have a := erase1 v (false::L) (false::(o n++R))
  have b := load v 0 L (o n++R)
  have c := erase1 v L (two++o n++R)
  have H := a.trans (b.trans c)
  rw [show n+2=2+n by omega,o_add]
  simpa only [show o 2 = two by rfl,List.append_assoc] using H

namespace RightD

def D (L R : List Bool) : Z0 := ⟨3,L,R⟩

theorem sweep (k : Nat) (L S : List Bool) :
    run0 (table false) k (D (true::L) (o k++false::S)) = some (D (o (k+1)++L) (false::S)) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have a : run0 (table false) 1 (D (true::L) (o (k+1)++false::S)) = some (D (true::true::L) (o k++false::S)) := rfl
    have h := join0 a (ih (true::L))
    rw [show o (k+1)++true::L = o (k+2)++L from rep_cons true (k+1) L] at h
    simpa only [Nat.add_comm 1 k] using h

theorem sweep_nil (k : Nat) (L : List Bool) :
    run0 (table false) k (D (true::L) (o k)) = some (D (o (k+1)++L) []) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have a : run0 (table false) 1 (D (true::L) (o (k+1))) = some (D (true::true::L) (o k)) := rfl
    have h := join0 a (ih (true::L))
    rw [show o (k+1)++true::L = o (k+2)++L from rep_cons true (k+1) L] at h
    simpa only [Nat.add_comm 1 k] using h

theorem turn (k : Nat) (L S : List Bool) :
    Exec false (E (false::L) (two++o k++false::S)) (E L (z (k+3)++true::S)) := by
  have a : run0 (table false) 2 (E (false::L) (two++o k++false::S)) = some (D (true::true::true::L) (o k++false::S)) := rfl
  have b := sweep k (true::true::L) S
  have c : run0 (table false) 2 (D (o (k+3)++L) (false::S)) = some (E (o (k+3)++L) (true::S)) := rfl
  have b' : run0 (table false) k (D (true::true::true::L) (o k++false::S)) = some (D (o (k+3)++L) (false::S)) := by
    rw [show k+3=k+1+2 by omega,o_add,List.append_assoc]; exact b
  exact Exec.prefix (join0 (join0 a b') c) (Exec.of (by omega) (erase false (k+3) L (true::S)))

theorem turn_nil (k : Nat) (L : List Bool) :
    Exec false (E (false::L) (two++o k)) (E L (z (k+3)++[true])) := by
  have a : run0 (table false) 2 (E (false::L) (two++o k)) = some (D (true::true::true::L) (o k)) := rfl
  have b := sweep_nil k (true::true::L)
  have c : run0 (table false) 2 (D (o (k+3)++L) []) = some (E (o (k+3)++L) [true]) := rfl
  have b' : run0 (table false) k (D (true::true::true::L) (o k)) = some (D (o (k+3)++L) []) := by
    rw [show k+3=k+1+2 by omega,o_add,List.append_assoc]; exact b
  exact Exec.prefix (join0 (join0 a b') c) (Exec.of (by omega) (erase false (k+3) L [true]))

def P (n : Nat) : Prop := ∀ L S : List Bool,
  Exec false (E (z (2*(n+1))++L) (two++z (n+1)++S))
    (E L (false::(o (2*(n+1))++z (n+1)++true::S)))

def Q (n : Nat) : Prop := ∀ (j : Nat) (L S : List Bool),
  Exec false (E (z (2*(n+1))++L) (two++z n++o (j+1)++false::S))
    (E L (false::(o (2*(n+1))++z (n+j+2)++true::S)))

def Qnil (n : Nat) : Prop := ∀ (j : Nat) (L : List Bool),
  Exec false (E (z (2*(n+1))++L) (two++z n++o (j+1)))
    (E L (false::(o (2*(n+1))++z (n+j+2)++[true])))

theorem p0 : P 0 := by
  intro L S
  have a := turn 0 (false::L) S
  have b := load false 0 L (false::true::S)
  have c := erase1 false L (two++false::true::S)
  exact a.trans (b.trans c)

theorem q0 : Q 0 := by
  intro j L S
  have a := turn (j+1) (false::L) S
  have b := load false 0 L (z (j+2)++true::S)
  have c := erase1 false L (two++z (j+2)++true::S)
  have h := b.trans c
  have H := a.trans h
  simpa only [show z 0 = [] by rfl,List.append_nil,show o 2 = two by rfl,show z (2*1)=[false,false] by rfl,List.cons_append,List.nil_append,Nat.zero_add] using H

theorem qnil0 : Qnil 0 := by
  intro j L
  have a := turn_nil (j+1) (false::L)
  have b := load false 0 L (z (j+2)++[true])
  have c := erase1 false L (two++z (j+2)++[true])
  have h := b.trans c
  have H := a.trans h
  simpa only [show z 0 = [] by rfl,List.append_nil,show o 2 = two by rfl,show z (2*1)=[false,false] by rfl,List.cons_append,List.nil_append,Nat.zero_add] using H

theorem advance (n : Nat) (hp : P n) (L S T : List Bool)
    (hq : Exec false (E (z (2*(n+1))++true::false::L) (two++z n++true::S))
      (E (true::false::L) (false::(o (2*(n+1))++T)))) :
    Exec false (E (z (2*(n+2))++L) (two++z (n+1)++S))
      (E L (false::(o (2*(n+2))++T))) := by
  have a := hp (false::false::L) S
  have b := load false (n+1) (false::L) (z n++true::S)
  have a' : Exec false (E (z (2*(n+2))++L) (two++z (n+1)++S))
      (E (false::false::L) (false::(o (2*(n+1))++false::(z n++true::S)))) := by
    rw [show 2*(n+2)=2*(n+1)+2 by omega,z_add]
    simpa only [show z 2 = [false,false] by rfl,show z (n+1)=false::z n by rfl,List.append_assoc,List.cons_append,List.nil_append] using a
  have b' : Exec false
      (E (false::false::L) (false::(o (2*(n+1))++false::(z n++true::S))))
      (E (z (2*(n+1))++true::false::L) (two++z n++true::S)) := by
    simpa only [List.append_assoc] using b
  have d := finish_pair false (2*(n+1)) L T
  rw [show 2*(n+1)+2=2*(n+2) by omega] at d
  exact a'.trans (b'.trans (hq.trans d))

theorem p_succ (n : Nat) (hp : P n) (hq : Q n) : P (n+1) := by
  intro L S
  have h := hq 0 (true::false::L) S
  have h' : Exec false (E (z (2*(n+1))++true::false::L) (two++z n++true::false::S))
      (E (true::false::L) (false::(o (2*(n+1))++(z (n+2)++true::S)))) := by
    simpa only [show o 1 = [true] by rfl,Nat.add_zero,List.append_assoc,List.cons_append,List.nil_append] using h
  have H := advance n hp L (false::S) (z (n+2)++true::S) h'
  have hz : z (n+2) = z (n+1)++[false] := by rw [show n+2=n+1+1 by omega,z_add]; rfl
  rw [hz] at H
  rw [hz]
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using H

theorem q_succ (n : Nat) (hp : P n) (hq : Q n) : Q (n+1) := by
  intro j L S
  have h := hq (j+1) (true::false::L) S
  have h' : Exec false (E (z (2*(n+1))++true::false::L) (two++z n++true::(o (j+1)++false::S)))
      (E (true::false::L) (false::(o (2*(n+1))++(z (n+(j+1)+2)++true::S)))) := by
    simpa only [show o (j+1+1)=true::o (j+1) by rfl,List.append_assoc,List.cons_append] using h
  have H := advance n hp L (o (j+1)++false::S) (z (n+(j+1)+2)++true::S) h'
  rw [show n+1+j+2=n+(j+1)+2 by omega]
  simpa only [List.append_assoc] using H

theorem qnil_succ (n : Nat) (hp : P n) (hq : Qnil n) : Qnil (n+1) := by
  intro j L
  have h := hq (j+1) (true::false::L)
  have h' : Exec false (E (z (2*(n+1))++true::false::L) (two++z n++true::o (j+1)))
      (E (true::false::L) (false::(o (2*(n+1))++(z (n+(j+1)+2)++[true])))) := by
    simpa only [show o (j+1+1)=true::o (j+1) by rfl,List.append_assoc,List.cons_append] using h
  have H := advance n hp L (o (j+1)) (z (n+(j+1)+2)++[true]) h'
  rw [show n+1+j+2=n+(j+1)+2 by omega]
  simpa only [List.append_assoc] using H

theorem all_frames (n : Nat) : P n ∧ Q n ∧ Qnil n := by
  induction n with
  | zero => exact ⟨p0,q0,qnil0⟩
  | succ n ih => exact ⟨p_succ n ih.1 ih.2.1,q_succ n ih.1 ih.2.1,qnil_succ n ih.1 ih.2.2⟩

def seed (n : Nat) : Z0 := E [] (false::(o (2*(n+1))++z (n+1)++[true]))

theorem seed_return (n : Nat) : Exec false (seed n) (seed (n+1)) := by
  have a := load_nil false (n+1) (z n++[true])
  have b := (all_frames n).2.2 0 [true]
  have c := erase1 false [] (false::(o (2*(n+1))++z (n+2)++[true]))
  have d := load_nil false 0 (o (2*(n+1))++z (n+2)++[true])
  have e := erase1 false [] (two++o (2*(n+1))++z (n+2)++[true])
  have b' : Exec false (E (z (2*(n+1))++[true]) (two++(z n++[true])))
      (E [true] (false::(o (2*(n+1))++z (n+2)++[true]))) := by
    simpa only [show o 1=[true] by rfl,Nat.add_zero,List.append_assoc] using b
  have H := a.trans (b'.trans (c.trans (d.trans e)))
  unfold seed
  rw [show 2*(n+1+1)=2+2*(n+1) by omega,o_add]
  simpa only [show z (n+1)=false::z n by rfl,show o 2=two by rfl,List.append_assoc,List.cons_append] using H

theorem first : run0 (table false) 17 ⟨0,[],[]⟩ = some (seed 0) := rfl

theorem live (n : Nat) : ∃ t k, n≤t ∧ run0 (table false) t ⟨0,[],[]⟩ = some (seed k) := by
  induction n with
  | zero => exact ⟨17,0,by omega,first⟩
  | succ n ih =>
    obtain ⟨t,k,ht,h⟩ := ih
    obtain ⟨d,hd,hs⟩ := seed_return k
    exact ⟨t+d,k+1,by omega,join0 h hs⟩
#print axioms live
end RightD
namespace RightE

theorem scan (L S : List Bool) :
    run0 (table true) 3 (E (false::L) (two++false::S)) = some (E (false::(o 3++L)) S) := rfl

theorem scan_nil (L : List Bool) :
    run0 (table true) 3 (E (false::L) two) = some (E (false::(o 3++L)) []) := rfl

theorem repeat_scan (j : Nat) (L S : List Bool) :
    run0 (table true) (3*j) (E (false::L) (two++rep block j++S)) =
      some (E (false::(o (3*j)++L)) (two++S)) := by
  induction j generalizing L with
  | zero => rfl
  | succ j ih =>
    have h := scan L (two++rep block j++S)
    have h' : run0 (table true) 3 (E (false::L) (two++rep block (j+1)++S)) =
        some (E (false::(o 3++L)) (two++rep block j++S)) := by
      simpa only [rep,block,two,List.append_assoc,List.cons_append,List.nil_append] using h
    have H := join0 h' (ih (o 3++L))
    rw [show 3*(j+1)=3+3*j by omega]
    have hsum : o (3+3*j) = o (3*j)++o 3 := by rw [show 3+3*j=3*j+3 by omega,o_add]
    rw [hsum,List.append_assoc]
    simpa only [List.append_assoc] using H

theorem load_nilR (L : List Bool) : run0 (table true) 4 (E (false::L) []) = some (E (true::L) two) := rfl

def P (n : Nat) : Prop := ∀ L S : List Bool,
  Exec true (E (z (2*(n+1))++L) (two++z (3*n+3)++S))
    (E L (false::(o (2*(n+1))++z (3*n+2)++two++S)))

def Q (n : Nat) : Prop := ∀ (j : Nat) (L S : List Bool),
  Exec true (E (z (2*(n+1))++L) (two++z (3*n+1)++two++rep block j++z 3++S))
    (E L (false::(o (2*(n+1))++z (3*n+5+3*j)++two++S)))

def Qnil (n : Nat) : Prop := ∀ (j : Nat) (L : List Bool),
  Exec true (E (z (2*(n+1))++L) (two++z (3*n+1)++two++rep block j))
    (E L (false::(o (2*(n+1))++z (3*n+5+3*j)++two)))

theorem p0 : P 0 := by
  intro L S
  have a := scan (false::L) (false::false::S)
  have b := load true 0 (o 3++false::L) S
  have c := erase true 4 (false::L) (two++S)
  have d := load true 0 L (false::false::two++S)
  have e := erase1 true L (two++false::false::two++S)
  exact Exec.prefix a (b.trans (Exec.prefix c (d.trans e)))

theorem qbase_finish (j : Nat) (L S : List Bool) :
    Exec true (E (o (3*(j+2)+1)++false::L) (two++S))
      (E L (false::(two++z (5+3*j)++two++S))) := by
  have a := erase true (3*(j+2)+1) (false::L) (two++S)
  have b := load true 0 L (z (5+3*j)++two++S)
  have c := erase1 true L (two++z (5+3*j)++two++S)
  have H := b.trans c
  apply Exec.prefix a
  rw [show 3*(j+2)+1=2+(5+3*j) by omega,z_add]
  simpa only [show z 2 = [false,false] by rfl,show o 0 = [] by rfl,List.cons_append,List.nil_append,List.append_assoc] using H

theorem q0 : Q 0 := by
  intro j L S
  have a := scan (false::L) (two++rep block j++z 3++S)
  have b := repeat_scan j (o 3++false::L) (z 3++S)
  have c := scan (o (3*j)++o 3++false::L) (false::false::S)
  have b' : run0 (table true) (3*j) (E (false::(o 3++false::L)) (two++rep block j++z 3++S)) =
    some (E (false::(o (3*j)++o 3++false::L)) (two++z 3++S)) := by
    simpa only [List.append_assoc] using b
  have c' : run0 (table true) 3 (E (false::(o (3*j)++o 3++false::L)) (two++z 3++S)) =
    some (E (false::(o (3*(j+2))++false::L)) (false::false::S)) := by
    have hz : o (3*(j+2)) = o 3++o (3*j)++o 3 := by
      rw [show 3*(j+2)=3+3*j+3 by omega,o_add,o_add]
    rw [hz]
    simpa only [List.append_assoc,show z 3=[false,false,false] by rfl,List.cons_append,List.nil_append] using c
  have d := load true 0 (o (3*(j+2))++false::L) S
  have d' : Exec true (E (false::(o (3*(j+2))++false::L)) (false::false::S))
    (E (o (3*(j+2)+1)++false::L) (two++S)) := by
    rw [show 3*(j+2)+1=1+3*(j+2) by omega,o_add]
    exact d
  have H := Exec.prefix (join0 (join0 a b') c') (d'.trans (qbase_finish j L S))
  simpa only [show z (2*(0+1))=[false,false] by rfl,show z (3*0+1)=[false] by rfl,show o (2*(0+1))=two by rfl,
    show 3*0+5=5 by rfl,List.cons_append,List.nil_append,List.append_assoc] using H

theorem qnil0 : Qnil 0 := by
  intro j L
  have a := scan (false::L) (two++rep block j)
  have b := repeat_scan j (o 3++false::L) []
  have c := scan_nil (o (3*j)++o 3++false::L)
  have b' : run0 (table true) (3*j) (E (false::(o 3++false::L)) (two++rep block j)) =
    some (E (false::(o (3*j)++o 3++false::L)) two) := by
    simpa only [List.append_assoc,List.append_nil] using b
  have c' : run0 (table true) 3 (E (false::(o (3*j)++o 3++false::L)) two) =
    some (E (false::(o (3*(j+2))++false::L)) []) := by
    have hz : o (3*(j+2)) = o 3++o (3*j)++o 3 := by rw [show 3*(j+2)=3+3*j+3 by omega,o_add,o_add]
    rw [hz]
    simpa only [List.append_assoc] using c
  have d := load_nilR (o (3*(j+2))++false::L)
  have d' : run0 (table true) 4 (E (false::(o (3*(j+2))++false::L)) []) =
    some (E (o (3*(j+2)+1)++false::L) two) := by
    rw [show 3*(j+2)+1=1+3*(j+2) by omega,o_add]
    exact d
  have e := qbase_finish j L []
  simp only [List.append_nil] at e
  have H := Exec.prefix (join0 (join0 (join0 a b') c') d') e
  simpa only [show z (2*(0+1))=[false,false] by rfl,show z (3*0+1)=[false] by rfl,show o (2*(0+1))=two by rfl,
    show 3*0+5=5 by rfl,List.cons_append,List.nil_append,List.append_assoc] using H

theorem advance (n : Nat) (hp : P n) (L S T : List Bool)
    (hq : Exec true
      (E (z (2*(n+1))++true::false::L) (two++z (3*n+1)++two++S))
      (E (true::false::L) (false::(o (2*(n+1))++T)))) :
    Exec true (E (z (2*(n+2))++L) (two++z (3*n+3)++S))
      (E L (false::(o (2*(n+2))++T))) := by
  have a := hp (false::false::L) S
  have b := load true (n+1) (false::L) (z (3*n+1)++two++S)
  have a' : Exec true (E (z (2*(n+2))++L) (two++z (3*n+3)++S))
      (E (false::false::L) (false::(o (2*(n+1))++false::(z (3*n+1)++two++S)))) := by
    rw [show 2*(n+2)=2*(n+1)+2 by omega,z_add]
    simpa only [show z 2 = [false,false] by rfl,show z (3*n+2)=false::z (3*n+1) by rfl,
      List.append_assoc,List.cons_append,List.nil_append] using a
  have b' : Exec true
      (E (false::false::L) (false::(o (2*(n+1))++false::(z (3*n+1)++two++S))))
      (E (z (2*(n+1))++true::false::L) (two++z (3*n+1)++two++S)) := by
    simpa only [List.append_assoc] using b
  have d := finish_pair true (2*(n+1)) L T
  rw [show 2*(n+1)+2=2*(n+2) by omega] at d
  exact a'.trans (b'.trans (hq.trans d))

theorem p_succ (n : Nat) (hp : P n) (hq : Q n) : P (n+1) := by
  intro L S
  have b := hq 0 (true::false::L) S
  have b' : Exec true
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
  have b' : Exec true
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
  have b' : Exec true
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

theorem seed_return (n : Nat) : Exec true (seed n) (seed (n+1)) := by
  have a := load_nil true (n+1) (z (3*n+1)++two)
  have b := (all_frames n).2.2 0 [true]
  have c := erase1 true [] (false::(o (2*(n+1))++z (3*n+5)++two))
  have d := load_nil true 0 (o (2*(n+1))++z (3*n+5)++two)
  have e := erase1 true [] (two++o (2*(n+1))++z (3*n+5)++two)
  have b' : Exec true (E (z (2*(n+1))++[true]) (two++(z (3*n+1)++two)))
      (E [true] (false::(o (2*(n+1))++z (3*n+5)++two))) := by
    simpa only [rep,List.append_nil,Nat.mul_zero,Nat.add_zero,List.append_assoc] using b
  have H := a.trans (b'.trans (c.trans (d.trans e)))
  unfold seed
  rw [show 2*(n+1+1)=2+2*(n+1) by omega,o_add]
  rw [show 3*(n+1)+2=3*n+5 by omega]
  simpa only [show z (3*n+2)=false::z (3*n+1) by rfl,show o 2=two by rfl,List.append_assoc,List.cons_append] using H

theorem first : run0 (table true) 21 ⟨0,[],[]⟩ = some (seed 0) := rfl

theorem live (n : Nat) : ∃ t k, n≤t ∧ run0 (table true) t ⟨0,[],[]⟩ = some (seed k) := by
  induction n with
  | zero => exact ⟨21,0,by omega,first⟩
  | succ n ih =>
    obtain ⟨t,k,ht,h⟩ := ih
    obtain ⟨d,hd,hs⟩ := seed_return k
    exact ⟨t+d,k+1,by omega,join0 h hs⟩
#print axioms live
end RightE
/-- Transport the unbounded exact zipper executions to arbitrary completions. -/
theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro n
  have Hlive : ∃ t c, n≤t ∧ run0 (table v) t ⟨0,[],[]⟩ = some c := by
    cases v
    · obtain ⟨t,k,ht,h⟩ := RightD.live n
      exact ⟨t,_,ht,h⟩
    · obtain ⟨t,k,ht,h⟩ := RightE.live n
      exact ⟨t,_,ht,h⟩
  obtain ⟨t,c,ht,hr⟩ := Hlive
  have hz : (BB6Coverage.Agent50Zipper.zrun (table v) t start).map project = some c :=
    (run_project (table v) t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun (table v) t start with
  | none => simp [h] at hz
  | some a =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound (table v) m hm t start a h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

theorem never2579 (m : Machine) (hm : compatible (table false) m) : NeverHalts m := never false m hm
theorem never3008 (m : Machine) (hm : compatible (table true) m) : NeverHalts m := never true m hm
#print axioms never2579
#print axioms never3008
end BB6.Agent34F344F1.OneRDAlt
