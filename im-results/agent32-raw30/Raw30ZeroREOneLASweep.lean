import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30ZeroREOneLASweep
open BB6Coverage BB6Coverage.Agent31Pump

inductive Variant where
  | viaE | direct | viaB

def table (v : Variant) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => match v with
    | .viaE => some (some ⟨false,false,5⟩)
    | _ => some (some ⟨true,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,3⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,false,1⟩)
  | 5,true => match v with
    | .viaE => some (some ⟨false,true,4⟩)
    | .direct => some (some ⟨false,false,1⟩)
    | .viaB => some (some ⟨true,true,1⟩)
  | _,_ => none

def I : List Bool := [true,true]
def P : List Bool := [false,true]
def frame (n : Nat) (V : List Bool) : Z0 :=
  ⟨0,false::(rep I (n+1) ++ true::V),[true]⟩

def Reach (v : Variant) (a b : Z0) : Prop :=
  ∃ k, run0 (table v) k a = some b
def Positive (v : Variant) (a b : Z0) : Prop :=
  ∃ k, 0 < k ∧ run0 (table v) k a = some b

theorem reach {v a b k} (h : run0 (table v) k a = some b) : Reach v a b := ⟨k,h⟩
theorem join {v a b c} (h : Reach v a b) (g : Reach v b c) : Reach v a c := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := g
  exact ⟨n+m,join0 hn hm⟩
theorem posJoin {v a b c} (h : Positive v a b) (g : Reach v b c) : Positive v a c := by
  obtain ⟨n,hn,hr⟩ := h
  obtain ⟨m,hm⟩ := g
  exact ⟨n+m,by omega,join0 hr hm⟩

theorem pushRep (W : List Bool) (n : Nat) (L : List Bool) :
    rep W n ++ (W ++ L) = rep W (n+1) ++ L := by
  rw [← List.append_assoc,rep_snoc]
  rfl

theorem pushTrue (n : Nat) (L : List Bool) :
    true::(rep I n ++ true::L) = rep I (n+1) ++ L := by
  have H := congrArg (fun w : List Bool => w ++ true::L) (rotate true [true] n)
  have H' : true::(rep I n ++ true::L) = rep I n ++ I ++ L := by
    simpa only [I,List.append_assoc,List.cons_append,List.nil_append] using H
  rw [H',List.append_assoc,pushRep]

theorem bSweep (v : Variant) (n : Nat) (L R : List Bool) :
    Reach v ⟨1,rep I n ++ L,R⟩ ⟨1,L,rep P n ++ R⟩ := by
  apply reach (k:=2*n)
  exact sweepL (table v) 1 [] [] I P 2 (by intro L R; rfl) n L R

theorem bOdd (v : Variant) (L R : List Bool) (h : L.headD false = false) :
    Reach v ⟨1,true::L,R⟩ ⟨0,L.tail,I++R⟩ := by
  apply reach (k:=2)
  cases L with
  | nil => rfl
  | cons b L =>
    cases b with
    | false => rfl
    | true => contradiction

theorem aZero (v : Variant) (L R : List Bool) (h : L.headD false = false) :
    Reach v ⟨0,L,I++R⟩ ⟨1,L.tail,false::(I++R)⟩ := by
  apply reach (k:=3)
  cases L with
  | nil => rfl
  | cons b L =>
    cases b with
    | false => rfl
    | true => contradiction

def aPairCost : Variant → Nat
  | .viaE => 6
  | .direct => 2
  | .viaB => 4

theorem aPair (v : Variant) (L R : List Bool) :
    Reach v ⟨0,I++L,I++R⟩ ⟨1,L,P++(I++R)⟩ := by
  apply reach (k:=aPairCost v)
  cases v <;> rfl

theorem startSweep (v : Variant) (n : Nat) (V : List Bool)
    (h : V.headD false = false) :
    Positive v (frame n V) ⟨0,V.tail,I++rep P (n+2)⟩ := by
  have h1 : Positive v (frame n V) ⟨1,rep I (n+1) ++ true::V,P⟩ :=
    ⟨3,by decide,by rfl⟩
  have h2 := bSweep v (n+1) (true::V) P
  have hp : rep P (n+1) ++ P = rep P (n+2) := by rw [rep_snoc]; rfl
  rw [hp] at h2
  exact posJoin (posJoin h1 h2) (bOdd v V (rep P (n+2)) h)

/-- The rightward scanner consumes one zero-delimited run. k is at most 3
    in the invariant, and the arbitrary left tail is never inspected. -/
theorem restoreBlock (v : Variant) (k : Nat) (hk : k < 4)
    (l R : List Bool) (h : l.headD false = false) :
    Reach v ⟨1,l,false::(rep [true] k ++ false::true::R)⟩
      ⟨1,false::true::(rep [false] k ++ true::l.tail),false::R⟩ := by
  apply reach (k:=k+6)
  have H : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  cases l with
  | nil => rcases H with rfl|rfl|rfl|rfl <;> rfl
  | cons b L =>
    cases b with
    | false => rcases H with rfl|rfl|rfl|rfl <;> rfl
    | true => contradiction

theorem restoreZeros (v : Variant) (n : Nat) (L R : List Bool) :
    Reach v ⟨1,false::L,false::(rep P n ++ R)⟩
      ⟨1,false::(rep I n ++ L),false::R⟩ := by
  apply reach (k:=6*n)
  exact sweepR (table v) 1 [false] [false] P I 6 (by intro L R; rfl) n L R

theorem finish (v : Variant) (m : Nat) (L : List Bool) :
    Reach v ⟨1,false::L,false::rep P m⟩
      ⟨0,false::(rep I (m+1)++L),[true]⟩ := by
  have h := restoreZeros v m L []
  simp only [List.append_nil] at h
  have h2 : run0 (table v) 6 ⟨1,false::(rep I m++L),[false]⟩ =
      some ⟨0,false::(rep I (m+1)++L),[true]⟩ := rfl
  exact join h (reach h2)

theorem finishK (v : Variant) (k m : Nat) (hk : k < 4)
    (l : List Bool) (h : l.headD false = false) :
    Reach v ⟨1,l,false::(rep [true] k ++ rep P (m+1))⟩
      (frame m (rep [false] k ++ true::l.tail)) := by
  have H := restoreBlock v k hk l (rep P m) h
  exact join H (finish v m (true::(rep [false] k ++ true::l.tail)))

theorem consumePairs (v : Variant) (k : Nat) (l R : List Bool)
    (h : l.headD false = false) :
    Reach v ⟨1,l,rep P (k+2)++R⟩
      ⟨1,false::(rep I k++true::false::true::l.tail),false::R⟩ := by
  have H := restoreBlock v 1 (by decide) l (rep P k++R) h
  exact join H (restoreZeros v k (true::false::true::l.tail) R)

/-- An all-blank counter prefix starts the first unary digit. -/
theorem epochEmpty (v : Variant) (n : Nat) :
    Positive v (frame n []) (frame (n+1) [false,false,true]) := by
  have h1 := startSweep v n [] rfl
  have h2 := aZero v [] (rep P (n+2)) rfl
  have h3 := finishK v 2 (n+1) (by decide) [] rfl
  exact posJoin (posJoin h1 h2) h3

theorem epochThree (v : Variant) (n : Nat) (L : List Bool) :
    Positive v (frame n (false::false::false::L))
      (frame (n+1) (false::false::true::L)) := by
  have h1 := startSweep v n (false::false::false::L) rfl
  have h2 := aZero v (false::false::L) (rep P (n+2)) rfl
  have h3 := finishK v 2 (n+1) (by decide) (false::L) rfl
  exact posJoin (posJoin h1 h2) h3

theorem epochTwoEven (v : Variant) (n k : Nat) (X : List Bool)
    (h : X.headD false = false) :
    Positive v (frame n (false::false::(rep I (k+1)++X)))
      (frame (n+1) (false::(rep I (k+1)++false::true::X.tail))) := by
  have h1 := startSweep v n (false::false::(rep I (k+1)++X)) rfl
  have h2 := aZero v (false::(rep I (k+1)++X)) (rep P (n+2)) rfl
  have h3 := bSweep v (k+1) X (false::(I++rep P (n+2)))
  have he : rep P (k+1) ++ false::(I++rep P (n+2)) =
      rep P (k+2) ++ true::rep P (n+2) := by
    change rep P (k+1) ++ (P ++ true::rep P (n+2)) = _
    rw [pushRep]
  rw [he] at h3
  have h4 := consumePairs v k X (true::rep P (n+2)) h
  have h5 := finishK v 1 (n+1) (by decide)
    (false::(rep I k++true::false::true::X.tail)) rfl
  have H := posJoin (posJoin (posJoin (posJoin h1 h2) h3) h4) h5
  change Positive v _ (frame (n+1) (false::true::(rep I k++true::false::true::X.tail))) at H
  rw [pushTrue] at H
  exact H

theorem epochOneEven (v : Variant) (n k : Nat) (X : List Bool)
    (h : X.headD false = false) :
    Positive v (frame n (false::(rep I (k+1)++X)))
      (frame (n+1)
        (if k=0 then false::false::false::true::X.tail
         else false::false::(rep I k++false::true::X.tail))) := by
  have h1 := startSweep v n (false::(rep I (k+1)++X)) rfl
  have h2 := aPair v (rep I k++X) (rep P (n+2))
  have h3 := bSweep v k X (P++(I++rep P (n+2)))
  rw [pushRep] at h3
  have H := posJoin (posJoin h1 h2) h3
  cases k with
  | zero =>
    have h4 := finishK v 3 (n+1) (by decide) X h
    exact posJoin H h4
  | succ k =>
    have h4 := consumePairs v k X (I++rep P (n+2)) h
    have h5 := finishK v 2 (n+1) (by decide)
      (false::(rep I k++true::false::true::X.tail)) rfl
    have G := posJoin (posJoin H h4) h5
    change Positive v _ (frame (n+1) (false::false::true::(rep I k++true::false::true::X.tail))) at G
    rw [pushTrue] at G
    simpa using G

theorem epochTwoOdd (v : Variant) (n k : Nat) :
    Positive v (frame n (false::false::(rep I k++[true])))
      (frame (n+1) (false::(rep I (k+1)++[false,false,true]))) := by
  have h1 := startSweep v n (false::false::(rep I k++[true])) rfl
  have h2 := aZero v (false::(rep I k++[true])) (rep P (n+2)) rfl
  have h3 := bSweep v k [true] (false::(I++rep P (n+2)))
  have h4 := bOdd v [] (rep P k++false::(I++rep P (n+2))) rfl
  have h5 := aZero v [] (rep P k++false::(I++rep P (n+2))) rfl
  have he : rep P k ++ false::(I++rep P (n+2)) =
      rep P (k+1) ++ true::rep P (n+2) := by
    change rep P k ++ (P ++ true::rep P (n+2)) = _
    rw [pushRep]
  rw [he] at h3 h4 h5
  have h6 := restoreBlock v 2 (by decide) [] (rep P k++true::rep P (n+2)) rfl
  have h7 := restoreZeros v k [true,false,false,true] (true::rep P (n+2))
  have h8 := finishK v 1 (n+1) (by decide)
    (false::(rep I k++[true,false,false,true])) rfl
  have H := posJoin (posJoin (posJoin (posJoin (posJoin (posJoin (posJoin h1 h2) h3) h4) h5) h6) h7) h8
  change Positive v _ (frame (n+1) (false::true::(rep I k++[true,false,false,true]))) at H
  rw [pushTrue] at H
  exact H

/-- Finite family of unbounded counter prefixes, stored nearest cell first.
    The two special forms track the parity of the second run. -/
inductive Good : List Bool → Prop
  | empty : Good []
  | single (a : Nat) : Good (false::false::rep [true] (a+1))
  | triple (a : Nat) : Good (false::false::false::rep [true] (a+1))
  | pair (a k : Nat) (c : Bool) :
      Good ((if c then [false] else [false,false]) ++
        (rep I (k+1)++false::rep [true] (a+1)))
  | doubleZero (k : Nat) : Good (false::(rep I (k+1)++[false,false,true]))
  | specialTriple (a : Nat) :
      Good (false::false::false::(rep I a++[true,false,true]))
  | specialEven (a k : Nat) :
      Good (false::(rep I (k+1)++false::(rep I (a+1)++[false,true])))
  | specialOdd (a k : Nat) :
      Good (false::false::(rep I (k+1)++false::(rep I a++[true,false,true])))

theorem onesEven (k : Nat) : rep [true] (2*k) = rep I k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=(2*k)+1+1 by omega]
    simp only [rep,ih,I,List.cons_append,List.nil_append]

theorem onesOdd (k : Nat) : rep [true] (2*k+1) = rep I k ++ [true] := by
  rw [rep,onesEven]
  have H := rotate true [true] k
  simpa only [I,List.cons_append,List.nil_append] using H

theorem close (v : Variant) (n : Nat) (V : List Bool) (h : Good V) :
    ∃ W, Good W ∧ Positive v (frame n V) (frame (n+1) W) := by
  induction h with
  | empty =>
    exact ⟨_,Good.single 0,epochEmpty v n⟩
  | single a =>
    by_cases h : (a+1)%2=0
    · let k := (a+1)/2-1
      have hk : a+1=2*(k+1) := by dsimp [k]; omega
      rw [hk,onesEven]
      exact ⟨_,Good.pair 0 k true,by simpa only [List.append_nil, List.tail_nil, if_true, rep, List.cons_append, List.nil_append] using epochTwoEven v n k [] rfl⟩
    · let k := (a+1)/2
      have hk : a+1=2*k+1 := by dsimp [k]; omega
      rw [hk,onesOdd]
      exact ⟨_,Good.doubleZero k,epochTwoOdd v n k⟩
  | triple a =>
    exact ⟨_,Good.single (a+1),epochThree v n (rep [true] (a+1))⟩
  | pair a k c =>
    cases c with
    | false =>
      exact ⟨_,Good.pair (a+1) k true,epochTwoEven v n k (false::rep [true] (a+1)) rfl⟩
    | true =>
      cases k with
      | zero =>
        exact ⟨_,Good.triple (a+1),epochOneEven v n 0 (false::rep [true] (a+1)) rfl⟩
      | succ k =>
        exact ⟨_,Good.pair (a+1) k false,epochOneEven v n (k+1) (false::rep [true] (a+1)) rfl⟩
  | doubleZero k =>
    cases k with
    | zero =>
      exact ⟨_,Good.specialTriple 0,epochOneEven v n 0 [false,false,true] rfl⟩
    | succ k =>
      exact ⟨_,Good.specialOdd 0 k,epochOneEven v n (k+1) [false,false,true] rfl⟩
  | specialTriple a =>
    have h := epochThree v n (rep I a++[true,false,true])
    have he : true::(rep I a++[true,false,true]) = rep I (a+1)++[false,true] :=
      pushTrue a [false,true]
    change Positive v _ (frame (n+1) (false::false::true::(rep I a++[true,false,true]))) at h
    rw [he] at h
    -- pair with a single leading one and an even second run
    exact ⟨_,Good.pair 0 a false,h⟩
  | specialEven a k =>
    cases k with
    | zero =>
      have h := epochOneEven v n 0 (false::(rep I (a+1)++[false,true])) rfl
      -- move one 1 through the even second run to produce an odd run
      have he : true::(rep I (a+1)++[false,true]) = rep I (a+1)++[true,false,true] := by
        have H := congrArg (fun w : List Bool => w++[false,true]) (rotate true [true] (a+1))
        simpa only [I,List.append_assoc,List.cons_append,List.nil_append] using H
      change Positive v _ (frame (n+1) (false::false::false::true::(rep I (a+1)++[false,true]))) at h
      rw [he] at h
      exact ⟨_,Good.specialTriple (a+1),h⟩
    | succ k =>
      have h := epochOneEven v n (k+1) (false::(rep I (a+1)++[false,true])) rfl
      have he : true::(rep I (a+1)++[false,true]) = rep I (a+1)++[true,false,true] := by
        have H := congrArg (fun w : List Bool => w++[false,true]) (rotate true [true] (a+1))
        simpa only [I,List.append_assoc,List.cons_append,List.nil_append] using H
      change Positive v _ (frame (n+1) (false::false::(rep I (k+1)++false::true::(rep I (a+1)++[false,true])))) at h
      rw [he] at h
      exact ⟨_,Good.specialOdd (a+1) k,h⟩
  | specialOdd a k =>
    have h := epochTwoEven v n k (false::(rep I a++[true,false,true])) rfl
    have he : true::(rep I a++[true,false,true]) = rep I (a+1)++[false,true] :=
      pushTrue a [false,true]
    change Positive v _ (frame (n+1) (false::(rep I (k+1)++false::true::(rep I a++[true,false,true])))) at h
    rw [he] at h
    exact ⟨_,Good.specialEven a k,h⟩

theorem first (v : Variant) : run0 (table v) 7 ⟨0,[],[]⟩ = some (frame 0 []) := by cases v <;> rfl

theorem never (v : Variant) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  have arbitrary : ∀ n : Nat, ∃ t V, n ≤ t ∧ Good V ∧
      run0 (table v) t ⟨0,[],[]⟩ = some (frame n V) := by
    intro n
    induction n with
    | zero => exact ⟨7,[],by omega,Good.empty,first v⟩
    | succ n ih =>
      obtain ⟨t,V,ht,hV,hr⟩ := ih
      obtain ⟨W,hW,k,hk,hs⟩ := close v n V hV
      exact ⟨t+k,W,by omega,hW,join0 hr hs⟩
  intro n
  obtain ⟨t,V,ht,_,hr⟩ := arbitrary n
  have hz : (BB6Coverage.Agent50Zipper.zrun (table v) t start).map project =
      some (frame n V) := (run_project (table v) t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun (table v) t start with
  | none => simp [h] at hz
  | some z =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound (table v) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

namespace V21
def table := BB6.Agent32Raw30ZeroREOneLASweep.table .viaE
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREOneLASweep.never .viaE m hm
end V21
namespace V22
def table := BB6.Agent32Raw30ZeroREOneLASweep.table .direct
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREOneLASweep.never .direct m hm
end V22
namespace V24
def table := BB6.Agent32Raw30ZeroREOneLASweep.table .viaB
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREOneLASweep.never .viaB m hm
end V24

#print axioms V21.never
#print axioms V22.never
#print axioms V24.never
end BB6.Agent32Raw30ZeroREOneLASweep
