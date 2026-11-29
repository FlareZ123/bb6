import SweepPumping
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent34F344F1.OneRC3001
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := FAR.fromCodes [7,9,0,1,14,19,18,24,23,16,5,11]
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

theorem qbase_finish (j : Nat) (L S : List Bool) :
    Exec (E (o (3*(j+2)+1)++false::L) (two++S))
      (E L (false::(two++z (5+3*j)++two++S))) := by
  have a := erase (3*(j+2)+1) (false::L) (two++S)
  have b := turn L (z (5+3*j)++two++S)
  have c := erase1 L (two++z (5+3*j)++two++S)
  apply Exec.prefix a
  rw [show 3*(j+2)+1=2+(5+3*j) by omega,z_add]
  simpa only [show z 2 = [false,false] by rfl,List.cons_append,List.nil_append,List.append_assoc] using Exec.prefix b c

def pair : List Bool := [true,false]

theorem rep_snoc (W : List Bool) (n : Nat) : rep W n ++ W = rep W (n+1) := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp only [rep,List.append_assoc,ih]

theorem load_step (L R : List Bool) :
    run0 table 16 (E (false::L) (false::true::true::true::true::R)) =
      some (E (false::false::true::L) (false::true::true::R)) := rfl

theorem load_base (L S : List Bool) :
    run0 table 6 (E (false::L) (false::true::true::false::S)) =
      some (E (false::false::true::L) (two++S)) := rfl

theorem load (n : Nat) (L S : List Bool) :
    Exec (E (false::L) (false::(o (2*(n+1))++false::S)))
      (E (false::false::(rep pair n++true::L)) (two++S)) := by
  induction n generalizing L with
  | zero => exact Exec.of (by decide : 0<6) (load_base L S)
  | succ n ih =>
    have h := load_step L (o (2*n)++false::S)
    have H := ih (false::true::L)
    have h' : run0 table 16 (E (false::L) (false::(o (2*(n+2))++false::S))) =
        some (E (false::false::true::L) (false::(o (2*(n+1))++false::S))) := by
      rw [show 2*(n+2)=4+2*n by omega,o_add,show 2*(n+1)=2+2*n by omega,o_add]
      exact h
    have res := Exec.prefix h' H
    have he : rep pair n ++ true::false::true::L = rep pair (n+1)++true::L := by
      rw [← rep_snoc]; simp [pair,List.append_assoc]
    simpa only [he] using res

theorem load_nil (n : Nat) (S : List Bool) :
    Exec (E [] (false::(o (2*(n+1))++false::S)))
      (E (false::false::(rep pair n++[true])) (two++S)) := by
  cases n with
  | zero => exact Exec.of (by decide : 0<6) rfl
  | succ n =>
    have h : run0 table 16 (E [] (false::true::true::true::true::(o (2*n)++false::S))) =
        some (E [false,false,true] (false::true::true::(o (2*n)++false::S))) := rfl
    have h' : run0 table 16 (E [] (false::(o (2*(n+2))++false::S))) =
        some (E [false,false,true] (false::(o (2*(n+1))++false::S))) := by
      rw [show 2*(n+2)=4+2*n by omega,o_add,show 2*(n+1)=2+2*n by omega,o_add]
      exact h
    have res := Exec.prefix h' (load n [false,true] S)
    have he : rep pair n ++ [true,false,true] = rep pair (n+1)++[true] := by
      rw [← rep_snoc]; simp [pair,List.append_assoc]
    simpa only [he] using res

theorem baseZero (j : Nat) (L S : List Bool) :
    Exec (E (false::false::L) (rep blockR (j+1)++z 3++S))
      (E L (false::(two++z (3*j+2)++two++false::S))) := by
  have a := repeat_scan (j+1) (false::L) (z 3++S)
  have b := turn (o (3*(j+1))++false::L) (false::S)
  have he : true::(o (3*(j+1))++false::L) = o (3*(j+1)+1)++false::L := by
    rw [show 3*(j+1)+1=1+3*(j+1) by omega,o_add]; rfl
  have H := join0 a b
  rw [he] at H
  have c := erase (3*(j+1)+1) (false::L) (two++false::S)
  have d := turn L (z (3*j+2)++two++false::S)
  have e := erase1 L (two++z (3*j+2)++two++false::S)
  simp only [List.append_assoc] at H ⊢
  apply Exec.prefix H
  apply Exec.prefix c
  rw [show 3*(j+1)+1=2+(3*j+2) by omega,z_add]
  simpa only [show z 2=[false,false] by rfl,List.append_assoc,List.cons_append,List.nil_append] using Exec.prefix d e

theorem baseNil (j : Nat) (L : List Bool) :
    Exec (E (false::false::L) (rep blockR (j+1)++two))
      (E L (false::(two++z (3*j+5)++two))) := by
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
  rw [show 3*j+5=5+3*j by omega]
  exact Exec.prefix H d

def enc : List Bool → List Bool
  | [] => []
  | b::W => (if b then blockR else z 3) ++ enc W

theorem enc_ones (j : Nat) (W : List Bool) : enc (o j++W)=rep blockR j++enc W := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [o,List.replicate_succ,List.cons_append,enc,ite_true,rep,List.append_assoc]; rw [← show o j=List.replicate j true by rfl,ih]

theorem enc_zeros (j : Nat) (W : List Bool) : enc (z j++W)=z (3*j)++enc W := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change z 3++enc (z j++W)=z (3*(j+1))++enc W
    rw [ih,show 3*(j+1)=3+3*j by omega,z_add,List.append_assoc]

theorem first_zero (W : List Bool) : (∃ j, W=o j) ∨ ∃ j T, W=o j++false::T := by
  induction W with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons b W ih =>
    cases b with
    | false => exact Or.inr ⟨0,W,rfl⟩
    | true =>
      rcases ih with ⟨j,h⟩ | ⟨j,T,h⟩
      · exact Or.inl ⟨j+1,by rw [h]; rfl⟩
      · exact Or.inr ⟨j+1,T,by rw [h]; rfl⟩

theorem base (W L : List Bool) : ∃ W',
    Exec (E (false::false::L) (blockR++enc W++two))
      (E L (false::(two++z 2++enc W'++two))) := by
  rcases first_zero W with ⟨j,h⟩ | ⟨j,T,h⟩
  · refine ⟨z (j+1),?_⟩
    rw [h,show o j=o j++[] by simp,enc_ones,show enc []=[] by rfl,List.append_nil,
      show blockR++rep blockR j=rep blockR (j+1) by rfl,
      show z (j+1)=z (j+1)++[] by simp,enc_zeros,show enc []=[] by rfl,List.append_nil]
    rw [List.append_assoc two (z 2), ← z_add,show 2+3*(j+1)=3*j+5 by omega]
    exact baseNil j L
  · refine ⟨z j++true::T,?_⟩
    rw [h,enc_ones,enc_zeros]
    change Exec (E (false::false::L) (blockR++(rep blockR j++(z 3++enc T))++two))
      (E L (false::(two++z 2++(z (3*j)++(blockR++enc T))++two)))
    have H := baseZero j L (enc T++two)
    rw [show 3*j+2=2+3*j by omega,z_add] at H
    rw [show rep blockR (j+1)=blockR++rep blockR j by rfl] at H
    simpa only [List.append_assoc,blockR,two,List.cons_append,List.nil_append] using H

theorem unload (n k : Nat) (L R : List Bool) :
    ∃ t, run0 table t (E (rep pair n++L) (false::(o k++R))) =
      some (E L (false::(o (k+2*n)++R))) := by
  induction n generalizing k with
  | zero => exact ⟨0,by simp [rep,run0]⟩
  | succ n ih =>
    obtain ⟨j,_,h⟩ := finish_pair k (rep pair n++L) R
    obtain ⟨t,ht⟩ := ih (k+2)
    refine ⟨j+t,?_⟩
    rw [show k+2*(n+1)=k+2+2*n by omega]
    exact join0 h ht

def seed (n : Nat) (W : List Bool) : Z0 := E [] (false::(o (2*(n+1))++z 2++enc W++two))

theorem seed_return (n : Nat) (W : List Bool) : ∃ W', Exec (seed n W) (seed (n+1) W') := by
  have a := load_nil n (false::(enc W++two))
  obtain ⟨W',b⟩ := base W (rep pair n++[true])
  have b' : Exec (E (false::false::(rep pair n++[true])) (two++false::(enc W++two)))
      (E (rep pair n++[true]) (false::(two++z 2++enc W'++two))) := by
    simpa only [blockR,two,List.append_assoc,List.cons_append,List.nil_append] using b
  obtain ⟨t,c⟩ := unload n 2 [true] (z 2++enc W'++two)
  have d := erase1 [] (false::(o (2+2*n)++(z 2++enc W'++two)))
  have f : run0 table 8 (E [] (false::false::(o (2+2*n)++(z 2++enc W'++two)))) =
      some (E [true] (two++o (2+2*n)++(z 2++enc W'++two))) := rfl
  have g := erase1 [] (two++o (2+2*n)++(z 2++enc W'++two))
  have h := d.trans (Exec.prefix f g)
  refine ⟨W',?_⟩
  have h' := Exec.prefix c h
  have H := a.trans (b'.trans h')
  unfold seed
  rw [show 2*(n+2)=2+(2+2*n) by omega,o_add]
  simpa only [show z 2=[false,false] by rfl,show o 2=two by rfl,List.append_assoc,List.cons_append,List.nil_append] using H

theorem first : run0 table 29 ⟨0,[],[]⟩ = some (seed 0 []) := rfl

theorem live (n : Nat) : ∃ t k W, n≤t ∧ run0 table t ⟨0,[],[]⟩ = some (seed k W) := by
  induction n with
  | zero => exact ⟨29,0,[],by omega,first⟩
  | succ n ih =>
    obtain ⟨t,k,W,ht,h⟩ := ih
    obtain ⟨W',d,hd,hs⟩ := seed_return k W
    exact ⟨t+d,k+1,W',by omega,join0 h hs⟩
#print axioms live
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,k,S,ht,hr⟩ := live n
  have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some (seed k S) :=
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
end BB6.Agent34F344F1.OneRC3001
