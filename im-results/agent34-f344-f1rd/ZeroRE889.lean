import SweepPumping
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent34F344F1.ZeroRE889
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := FAR.fromCodes [7,9,0,24,14,11,18,12,23,12,3,17]
-- Codes: C1=1RC (11), F1=0RE (17), E1=0LD (12).
def E (L R : List Bool) : Z0 := ⟨4,L,R⟩
def D (L R : List Bool) : Z0 := ⟨3,L,R⟩
def C (L R : List Bool) : Z0 := ⟨2,R.headD false::L,R.tail⟩
def z (n : Nat) := List.replicate n false
def o (n : Nat) := List.replicate n true
def p : List Bool := [true,false]
def q : List Bool := [false,true]
def Exec (a b : Z0) : Prop := ∃ k, 0<k ∧ run0 table k a = some b

theorem Exec.of {k a b} (hk : 0<k) (h : run0 table k a = some b) : Exec a b := ⟨k,hk,h⟩
theorem Exec.trans {a b c} (h : Exec a b) (g : Exec b c) : Exec a c := by
  obtain ⟨k,hk,hr⟩ := h
  obtain ⟨j,hj,hs⟩ := g
  exact ⟨k+j,by omega,join0 hr hs⟩
theorem Exec.prefix {a b c k} (h : run0 table k a = some b) (g : Exec b c) : Exec a c := by
  obtain ⟨j,hj,hs⟩ := g
  exact ⟨k+j,by omega,join0 h hs⟩

theorem rep_cons (b : Bool) (n : Nat) (L : List Bool) : List.replicate n b ++ b::L = b::List.replicate n b ++ L := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.cons_append,ih]

theorem rep_snoc (W : List Bool) (n : Nat) (L : List Bool) : rep W n ++ W ++ L = rep W (n+1) ++ L := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simpa only [rep,List.append_assoc] using congrArg (W ++ ·) ih

theorem scan (L S : List Bool) : run0 table 2 (E (false::L) (p++S)) = some (E (false::(q++L)) S) := rfl

theorem scanMany (n : Nat) (L S : List Bool) :
    run0 table (2*n) (E (false::L) (rep p n++S)) = some (E (false::(rep q n++L)) S) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := scan L (rep p n++S)
    have H := join0 h (ih (q++L))
    rw [show 2*(n+1)=2+2*n by omega]
    have hq := rep_snoc q n L
    rw [← hq]
    simpa only [rep,List.append_assoc] using H

theorem scanNil (n : Nat) (S : List Bool) :
    run0 table (2*(n+1)) (E [] (rep p (n+1)++S)) = some (E (false::rep q (n+1)) S) := by
  have h : run0 table 2 (E [] (p++rep p n++S)) = some (E (false::q) (rep p n++S)) := rfl
  have H := join0 h (scanMany n q S)
  have hq := rep_snoc q n []
  simp only [List.append_nil] at hq
  rw [hq] at H
  rw [show 2*(n+1)=2+2*n by omega]
  simpa only [rep,List.append_assoc] using H

theorem sweepC (k : Nat) (L R : List Bool) :
    run0 table k (C L (o k++R)) = some (C (o k++L) R) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h : run0 table 1 (C L (o (k+1)++R)) = some (C (true::L) (o k++R)) := rfl
    have H := join0 h (ih (true::L))
    rw [show o k++true::L=o (k+1)++L from rep_cons true k L] at H
    simpa only [Nat.add_comm 1 k] using H

theorem sweepD (k : Nat) (L R : List Bool) :
    run0 table k (D (o k++L) R) = some (D L (z k++R)) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h : run0 table 1 (D (o (k+1)++L) R) = some (D (o k++L) (false::R)) := rfl
    have H := join0 h (ih (false::R))
    rw [show z k++false::R=z (k+1)++R from rep_cons false k R] at H
    simpa only [Nat.add_comm 1 k] using H

theorem firstZero (S : List Bool) : ∃ k, S=o k ∨ ∃ T, S=o k++false::T := by
  induction S with
  | nil => exact ⟨0,Or.inl rfl⟩
  | cons b S ih =>
    cases b
    · exact ⟨0,Or.inr ⟨S,rfl⟩⟩
    · obtain ⟨k,h|⟨T,h⟩⟩ := ih
      · exact ⟨k+1,Or.inl (by rw [h];rfl)⟩
      · exact ⟨k+1,Or.inr ⟨T,by rw [h];rfl⟩⟩

theorem carry (L S : List Bool) : ∃ T, Exec (C (false::true::true::L) S) (E (true::true::L) (true::T)) := by
  obtain ⟨k,h|⟨T,h⟩⟩ := firstZero S
  · subst S
    have a := sweepC k (false::true::true::L) []
    simp only [List.append_nil] at a
    have b : run0 table 1 (C (o k++false::true::true::L) []) = some (D (o k++false::true::true::L) [true]) := rfl
    have c := sweepD k (false::true::true::L) [true]
    have d : run0 table 1 (D (false::true::true::L) (z k++[true])) = some (E (true::true::L) (true::(z k++[true]))) := rfl
    exact ⟨z k++[true],Exec.prefix (join0 (join0 a b) c) (Exec.of (by decide : 0<1) d)⟩
  · subst S
    have a := sweepC k (false::true::true::L) (false::T)
    have b : run0 table 1 (C (o k++false::true::true::L) (false::T)) = some (D (o k++false::true::true::L) (true::T)) := rfl
    have c := sweepD k (false::true::true::L) (true::T)
    have d : run0 table 1 (D (false::true::true::L) (z k++true::T)) = some (E (true::true::L) (true::(z k++true::T))) := rfl
    exact ⟨z k++true::T,Exec.prefix (join0 (join0 a b) c) (Exec.of (by decide : 0<1) d)⟩

theorem drain (n : Nat) (R : List Bool) :
    run0 table (2*(n+1)) (E (true::rep q n) R) = some (E [] (rep p (n+1)++R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have a : run0 table 2 (E (true::rep q (n+1)) R) = some (E (true::rep q n) (p++R)) := rfl
    have H := join0 a (ih (p++R))
    rw [show 2*(n+1+1)=2+2*(n+1) by omega]
    rw [← rep_snoc p (n+1) R]
    simpa only [List.append_assoc] using H

def seed (n : Nat) (S : List Bool) : Z0 := E [] (rep p (n+1)++false::true::S)

theorem seed_return (n : Nat) (S : List Bool) : ∃ T, Exec (seed n S) (seed (n+1) T) := by
  have a := scanNil n (false::true::S)
  have b : run0 table 3 (E (false::rep q (n+1)) (false::true::S)) = some (C (false::true::true::rep q (n+1)) S) := rfl
  obtain ⟨T,c⟩ := carry (rep q (n+1)) S
  have d : run0 table 3 (E (true::true::rep q (n+1)) (true::T)) = some (E (true::rep q n) (true::false::false::true::T)) := rfl
  have e := drain n (true::false::false::true::T)
  have h := join0 d e
  have h' : Exec (E (true::true::rep q (n+1)) (true::T)) (seed (n+1) T) := by
    apply Exec.of (by omega : 0<3+2*(n+1))
    unfold seed
    rw [← rep_snoc p (n+1) (false::true::T)]
    simpa only [List.append_assoc,p,List.cons_append,List.nil_append] using h
  exact ⟨T,Exec.prefix (join0 a b) (c.trans h')⟩

theorem first : run0 table 29 ⟨0,[],[]⟩ = some (seed 2 [true]) := rfl

theorem live (n : Nat) : ∃ t k S, n≤t ∧ run0 table t ⟨0,[],[]⟩ = some (seed k S) := by
  induction n with
  | zero => exact ⟨29,2,[true],by omega,first⟩
  | succ n ih =>
    obtain ⟨t,k,S,ht,h⟩ := ih
    obtain ⟨T,d,hd,hs⟩ := seed_return k S
    exact ⟨t+d,k+1,T,by omega,join0 h hs⟩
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
end BB6.Agent34F344F1.ZeroRE889
