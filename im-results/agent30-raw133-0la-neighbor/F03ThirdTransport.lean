import F03PairTransport
import F03ThirdCalc

namespace BB6.Agent30F03ThirdTransport
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent30F03ThirdCalc
open BB6.Agent30F03Segment (word)
open BB6.Agent30F03Transport (A ones zeros ones_rep ones_add enc endIn endOut)
open BB6.Agent19HardRoot BB6.Agent13BlankDelay BB6.Agent47WeightedHalt

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def parent : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,true,1⟩, some ⟨true,false,4⟩, some ⟨false,true,4⟩, some ⟨false,false,0⟩, some ⟨true,false,2⟩, some ⟨false,false,2⟩, some ⟨false,false,3⟩])

def Pos (a c : Z0) : Prop := ∃ k, 0<k ∧ run0 parent k a = some c
theorem pos_of {a c : Z0} {k : Nat} (hk : 0<k) (h : run0 parent k a=some c) :
    Pos a c := ⟨k,hk,h⟩
theorem pos_join {a c d : Z0} (h : Pos a c) (g : Pos c d) : Pos a d := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨j,hj,g⟩ := g
  exact ⟨k+j,by omega,join0 h g⟩

theorem incr10 (L R : List Bool) :
    run0 parent 7 (A ([true,false,true]++L) (false::R)) =
      some (A ([true,false]++L) (false::true::R)) := rfl
theorem incr11 (L R : List Bool) :
    run0 parent 9 (A ([true,true,true]++L) (false::R)) =
      some (A ([true,true]++L) (false::true::R)) := rfl
theorem pop100 (L R : List Bool) :
    run0 parent 5 (A ([true,false,false]++L) (false::R)) =
      some (A L ([false,true,false,false]++R)) := rfl
theorem pop1100 (L R : List Bool) :
    run0 parent 4 (A ([true,true,false,false]++L) (false::R)) =
      some (A L ([false,true,false,false,false]++R)) := rfl
theorem pop11010 (L R : List Bool) :
    run0 parent 19 (A ([true,true,false,true,false]++L) (false::R)) =
      some (A L ([false,true,false,false,false,true]++R)) := rfl

theorem group10 (j m : Nat) (L R : List Bool) :
    Pos (A ([true,false]++ones j++false::L) (false::ones m++R))
      (A L ([false,true,false,false]++ones (m+j)++R)) := by
  have hh := sweepL parent 0 [true,false] [false] [true] [true] 7 incr10 j (false::L) (ones m++R)
  have h1 : run0 parent (7*j) (A ([true,false]++ones j++false::L) (false::ones m++R)) =
      some (A ([true,false,false]++L) (false::ones j++(ones m++R))) := by
    simpa only [A,ones_rep,List.append_assoc,List.cons_append,List.nil_append] using hh
  have h2 := pop100 L (ones j++(ones m++R))
  have h := join0 h1 h2
  rw [← List.append_assoc (ones j) (ones m) R,← ones_add,Nat.add_comm j m] at h
  exact ⟨7*j+5,by omega,by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h⟩

theorem incs11 (j m : Nat) (L R : List Bool) :
    run0 parent (9*j) (A ([true,true]++ones j++L) (false::ones m++R)) =
      some (A ([true,true]++L) (false::ones (m+j)++R)) := by
  have h := sweepL parent 0 [true,true] [false] [true] [true] 9 incr11 j L (ones m++R)
  rw [ones_rep] at h
  simp only [List.append_assoc] at h
  rw [← List.append_assoc (ones j) (ones m) R] at h
  rw [← ones_add,Nat.add_comm j m] at h
  simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using h

theorem group11zero (j m : Nat) (L R : List Bool) :
    Pos (A ([true,true]++ones j++[false,false]++L) (false::ones m++R))
      (A L ([false,true,false,false,false]++ones (m+j)++R)) := by
  have h1 := incs11 j m ([false,false]++L) R
  have h2 := pop1100 L (ones (m+j)++R)
  have h := join0 h1 h2
  exact ⟨9*j+4,by omega,by simpa only [List.append_assoc] using h⟩

theorem group11one (j m : Nat) (L R : List Bool) :
    Pos (A ([true,true]++ones j++[false,true,false]++L) (false::ones m++R))
      (A L ([false,true,false,false,false]++ones (m+j+1)++R)) := by
  have h1 := incs11 j m ([false,true,false]++L) R
  have h2 := pop11010 L (ones (m+j)++R)
  have h := join0 h1 h2
  exact ⟨9*j+19,by omega,by
    simp only [ones,List.replicate_succ,List.cons_append,List.append_assoc,List.nil_append] at *
    exact h⟩

def Dphase (L R : List Bool) : Z0 := ⟨3,true::L,R⟩
theorem loopD (L R : List Bool) :
    run0 parent 3 (Dphase L (true::R)) = some (Dphase (false::L) R) := rfl

theorem loopsD (n : Nat) (L R : List Bool) :
    run0 parent (3*n) (Dphase L (ones n++R)) = some (Dphase (zeros n++L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 := loopD L (ones n++R)
    have h2 := ih (false::L)
    have h := join0 h1 h2
    rw [Nat.mul_succ,Nat.add_comm (3*n) 3]
    rw [show zeros (n+1)++L = zeros n++false::L by
      rw [zeros,zeros,List.replicate_succ',List.append_assoc]; rfl]
    simpa only [ones,List.replicate_succ,List.cons_append] using h

def normR (R : List Bool) : List Bool := R.headD false :: R.tail
theorem endD (L R : List Bool) (h : R.headD false = false) :
    run0 parent 2 (Dphase L R) = some (A (false::L) (normR R)) := by
  cases R with
  | nil => rfl
  | cons b R =>
    have hb : b=false := h
    subst b
    rfl

theorem scan2start (L R : List Bool) :
    run0 parent 3 (A (false::L) ([false,false,true]++R)) =
      some (Dphase ([false,true,true]++L) R) := rfl
theorem scan4start (L R : List Bool) :
    run0 parent 5 (A (false::L) ([false,true,false,false,true]++R)) =
      some (Dphase ([false,true,false,true,true]++L) R) := rfl

theorem scan2 (n : Nat) (L R : List Bool) (hn : 0<n) (hr : R.headD false=false) :
    Pos (A (false::L) ([false,false]++ones n++R))
      (A (zeros (n+1)++[true,true]++L) (normR R)) := by
  obtain ⟨j,rfl⟩ : ∃ j,n=j+1 := ⟨n-1,by omega⟩
  have h1 := scan2start L (ones j++R)
  have h2 := loopsD j ([false,true,true]++L) R
  have h3 := endD (zeros j++([false,true,true]++L)) R hr
  have h := join0 (join0 h1 h2) h3
  exact ⟨3+3*j+2,by omega,by
    have e : zeros (j+1+1)++[true,true]++L = false::(zeros j++([false,true,true]++L)) := by
      rw [zeros,List.replicate_succ,zeros,List.replicate_succ']
      simp only [List.cons_append,List.append_assoc]
      rfl
    rw [e]
    simpa only [ones,List.replicate_succ,List.cons_append,List.append_assoc,List.nil_append] using h⟩

theorem scan4 (n : Nat) (L R : List Bool) (hn : 0<n) (hr : R.headD false=false) :
    Pos (A (false::L) ([false,true,false,false]++ones n++R))
      (A (zeros (n+1)++[true,false,true,true]++L) (normR R)) := by
  obtain ⟨j,rfl⟩ : ∃ j,n=j+1 := ⟨n-1,by omega⟩
  have h1 := scan4start L (ones j++R)
  have h2 := loopsD j ([false,true,false,true,true]++L) R
  have h3 := endD (zeros j++([false,true,false,true,true]++L)) R hr
  have h := join0 (join0 h1 h2) h3
  exact ⟨5+3*j+2,by omega,by
    have e : zeros (j+1+1)++[true,false,true,true]++L = false::(zeros j++([false,true,false,true,true]++L)) := by
      rw [zeros,List.replicate_succ,zeros,List.replicate_succ']
      simp only [List.cons_append,List.append_assoc]
      rfl
    rw [e]
    simpa only [ones,List.replicate_succ,List.cons_append,List.append_assoc,List.nil_append] using h⟩

def ex : List Nat → List Bool → List Bool
  | [],L => L
  | n::ns,L => ex ns (B n++L)

theorem enc_zero (ns : List Nat) (d : Option (List Bool)) :
    (enc ns (endIn d)).headD false = false := by
  cases ns with
  | nil => cases d <;> rfl
  | cons n ns => rfl

theorem scanEnd2 (L : List Bool) (d : Option (List Bool)) :
    Pos (A (false::L) (normR (endIn d))) (A ([true,true]++L) (endOut d)) := by
  cases d <;> exact ⟨5,by omega,rfl⟩
theorem scanEnd4 (L : List Bool) (d : Option (List Bool)) :
    Pos (A (false::L) ([false,true]++endIn d)) (A ([true,false,true,true]++L) (endOut d)) := by
  cases d <;> exact ⟨7,by omega,rfl⟩

theorem scanAll (ns : List Nat) (L : List Bool) (d : Option (List Bool))
    (hp : ∀ n ∈ ns,0<n) :
    Pos (A (false::L) (normR (enc ns (endIn d)))) (A (ex ns ([true,true]++L)) (endOut d)) := by
  induction ns generalizing L with
  | nil => exact scanEnd2 L d
  | cons n ns ih =>
    have h1 := scan2 n L (enc ns (endIn d)) (hp n (by simp)) (enc_zero ns d)
    have h2 := ih (zeros n++([true,true]++L)) (by intro j hj; exact hp j (by simp [hj]))
    have h2' : Pos (A (zeros (n+1)++[true,true]++L) (normR (enc ns (endIn d))))
        (A (ex (n::ns) ([true,true]++L)) (endOut d)) := by
      simpa only [ex,B,zeros,List.replicate_succ,List.cons_append,List.append_assoc] using h2
    exact pos_join h1 h2'

def sect (m : Nat) (ns : List Nat) (d : Option (List Bool)) (W : List Bool) : Z0 :=
  A W (false::ones m++enc ns (endIn d))

theorem baseScan (ns : List Nat) (d : Option (List Bool)) (L : List Bool)
    (hp : ∀ n ∈ ns,0<n) :
    Pos (sect 1 ns d (false::L)) (A (ex ns ([true,false,true,true]++L)) (endOut d)) := by
  cases ns with
  | nil => exact scanEnd4 L d
  | cons n ns =>
    have h1 := scan4 n L (enc ns (endIn d)) (hp n (by simp)) (enc_zero ns d)
    have h2 := scanAll ns (zeros n++([true,false,true,true]++L)) d (by intro j hj; exact hp j (by simp [hj]))
    have h2' : Pos (A (zeros (n+1)++[true,false,true,true]++L) (normR (enc ns (endIn d))))
        (A (ex (n::ns) ([true,false,true,true]++L)) (endOut d)) := by
      simpa only [ex,B,zeros,List.replicate_succ,List.cons_append,List.append_assoc] using h2
    exact pos_join h1 h2'

theorem eval_run {m : Nat} {W V : List Bool} (h : Eval m W V)
    (hm : 0<m) (ns : List Nat) (d : Option (List Bool))
    (hp : ∀ n ∈ ns,0<n) :
    Pos (sect m ns d W) (A (ex ns V) (endOut d)) := by
  induction h generalizing ns d with
  | base X => exact baseScan ns d X hp
  | ten m j X V h ih =>
    have h1 := group10 j m X (enc ns (endIn d))
    have h2 := ih (by omega : 0<1) ((m+j)::ns) d (by
      intro n hn
      rcases List.mem_cons.mp hn with rfl|hn
      · omega
      · exact hp n hn)
    exact pos_join h1 h2
  | nest0 m j X V W h g ih1 ih2 =>
    have h1 := group11zero j m X (enc ns (endIn d))
    have h2 := ih1 (by omega : 0<1) [] (some (ones (m+j)++enc ns (endIn d))) (by simp)
    have h3 := ih2 (by omega : 0<m+j+1) ns d hp
    have h2' : Pos (sect 1 [] (some (ones (m+j)++enc ns (endIn d))) X)
        (sect (m+j+1) ns d V) := by
      simpa only [sect,A,endOut,ex,ones,List.replicate_succ,List.cons_append,List.nil_append,List.append_assoc] using h2
    exact pos_join (pos_join h1 h2') h3
  | nest1 m j X V W h g ih1 ih2 =>
    have h1 := group11one j m X (enc ns (endIn d))
    have h2 := ih1 (by omega : 0<1) [] (some (ones (m+j+1)++enc ns (endIn d))) (by simp)
    have h3 := ih2 (by omega : 0<m+j+2) ns d hp
    have h2' : Pos (sect 1 [] (some (ones (m+j+1)++enc ns (endIn d))) X)
        (sect (m+j+2) ns d V) := by
      simpa only [sect,A,endOut,ex,ones,List.replicate_succ,List.cons_append,List.nil_append,List.append_assoc] using h2
    exact pos_join (pos_join h1 h2') h3

theorem path_run {n : Nat} {W : List Bool} (h : Path n W) :
    ∃ t V,n≤t ∧ run0 parent t (A W [false,true])=some (A V [false,true]) := by
  induction h with
  | zero X => exact ⟨0,X,by omega,rfl⟩
  | @succ n X V h hp ih =>
    obtain ⟨s,hs,h1⟩ := eval_run h (by omega : 0<1) [] none (by simp)
    obtain ⟨t,Z,ht,h2⟩ := ih
    exact ⟨s+t,Z,by omega,join0 h1 h2⟩

def padded (n : Nat) : Z0 := ⟨0,zeros 22 ++ pad n,[]⟩

theorem entry_run (n : Nat) :
    run0 parent 5 (padded n) = some (A (seedWord n) [false,true]) := rfl

theorem padded_live (n : Nat) :
    ∃ t z,n≤t ∧ run0 parent t (padded n)=some z := by
  obtain ⟨t,V,ht,h⟩ := path_run (seed_live n)
  exact ⟨5+t,A V [false,true],by omega,join0 (entry_run n) h⟩

open BB6Coverage.Agent50Zipper

theorem zeros_add (m n : Nat) : zeros (m+n) = zeros m ++ zeros n := by
  induction m with
  | zero => simp [zeros]
  | succ m ih =>
    rw [show m+1+n=m+n+1 by omega]
    simp only [zeros,List.replicate_succ,List.cons_append] at *
    rw [ih]

theorem pad_eq (n : Nat) : pad n = zeros (14*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pad,ih]
    change zeros 14 ++ zeros (14*n) = _
    rw [← zeros_add]
    congr 1
    omega

def paddedZ (n : Nat) : Z := ⟨0,0,zeros 22 ++ pad n,[]⟩

theorem padded_embed (n : Nat) : embed (paddedZ n) = blank := by
  unfold embed paddedZ blank
  congr 1
  funext x
  rw [pad_eq,← zeros_add]
  simp only [atCell,zeros,List.getD_eq_getElem?_getD,List.getElem?_replicate]
  split <;> simp <;> split <;> rfl

theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m := by
  intro n
  obtain ⟨t,z,ht,hr⟩ := padded_live n
  have hz : (zrun parent t (paddedZ n)).map project = some z :=
    (run_project parent t (paddedZ n)).trans hr
  cases h : zrun parent t (paddedZ n) with
  | none => simp [h] at hz
  | some z' =>
    have H := zrun_sound parent m hm t (paddedZ n) z' h
    rw [padded_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    change (run m n (emptyAt 0)).isSome = true
    cases he : run m n (emptyAt 0) with
    | none => simp [he] at H
    | some c => rfl

theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms eval_run
#print axioms padded_live
#print axioms never
#print axioms cover
end BB6.Agent30F03ThirdTransport
