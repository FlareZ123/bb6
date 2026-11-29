import RunStack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent4Raw56.RA5388
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent4RunStack

def p : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => none
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,true,0⟩)
  | 5,false => some (some ⟨false,false,0⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

abbrev Zeros (n : Nat) := List.replicate n false
abbrev Ones (n : Nat) := List.replicate n true
def section (L : List Bool) (n : Nat) : Z0 := ⟨4,L,Ones n⟩

-- Reverse DFA: scan the finite left word from its distant end towards its head.
-- State 0 absorbs the choice of an indefinitely blank tail.  The table is a
-- compact independent certificate: only the finite implications below matter.
def delta (b : Bool) (q : Fin 33) : Fin 33 :=
  match q.val with
  | 0 => if b then 2 else 1
  | 1 => if b then 4 else 3
  | 2 => if b then 6 else 5
  | 3 => if b then 4 else 4
  | 4 => if b then 4 else 4
  | 5 => if b then 8 else 7
  | 6 => if b then 10 else 9
  | 7 => if b then 12 else 11
  | 8 => if b then 13 else 4
  | 9 => if b then 4 else 14
  | 10 => if b then 16 else 15
  | 11 => if b then 18 else 17
  | 12 => if b then 8 else 19
  | 13 => if b then 20 else 4
  | 14 => if b then 4 else 4
  | 15 => if b then 22 else 21
  | 16 => if b then 23 else 19
  | 17 => if b then 4 else 4
  | 18 => if b then 4 else 13
  | 19 => if b then 12 else 11
  | 20 => if b then 4 else 24
  | 21 => if b then 18 else 17
  | 22 => if b then 8 else 25
  | 23 => if b then 26 else 4
  | 24 => if b then 27 else 4
  | 25 => if b then 28 else 11
  | 26 => if b then 20 else 24
  | 27 => if b then 4 else 29
  | 28 => if b then 8 else 30
  | 29 => if b then 18 else 4
  | 30 => if b then 31 else 11
  | 31 => if b then 8 else 32
  | 32 => if b then 22 else 11
  | _ => 4

def marked (q : Fin 33) (r : Fin 6) : Bool :=
  match q.val with
  | 0 => (r.val == 1) || (r.val == 2) || (r.val == 4)
  | 1 => (r.val == 1) || (r.val == 2) || (r.val == 4)
  | 3 => (r.val == 1) || (r.val == 2)
  | 6 => (r.val == 4)
  | 7 => (r.val == 0) || (r.val == 1)
  | 8 => (r.val == 3)
  | 11 => (r.val == 4)
  | 14 => (r.val == 0) || (r.val == 5)
  | 16 => (r.val == 3)
  | 17 => (r.val == 5)
  | 21 => (r.val == 4) || (r.val == 5)
  | 23 => (r.val == 3)
  | 28 => (r.val == 4)
  | 29 => (r.val == 4)
  | _ => false

def residue (n : Nat) : Fin 6 := ⟨n%6, Nat.mod_lt _ (by decide)⟩

def prepend : List Bool → Fin 33 → Fin 33
  | [],q => q
  | b::xs,q => delta b (prepend xs q)

def power (f : Fin 33 → Fin 33) : Nat → Fin 33 → Fin 33
  | 0,q => q
  | n+1,q => f (power f n q)

def pair : Fin 33 → Fin 33 := prepend [true,false]
def zero : Fin 33 → Fin 33 := prepend [false]
def Good (L : List Bool) (n : Nat) : Prop := marked (prepend L 0) (residue n) = true

theorem prepend_append (a b : List Bool) (q : Fin 33) :
    prepend (a++b) q = prepend a (prepend b q) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,prepend,ih]

theorem prepend_rep (P : List Bool) (j : Nat) (q : Fin 33) :
    prepend (rep P j) q = power (prepend P) j q := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [rep,prepend_append,power,ih]

theorem prepend_zeros (j : Nat) (q : Fin 33) :
    prepend (Zeros j) q = power zero j q := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [List.replicate_succ,prepend,power,zero,ih]

theorem power_add (f : Fin 33 → Fin 33) (j k : Nat) (q : Fin 33) :
    power f (j+k) q = power f k (power f j q) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Nat.add_succ,power,ih]

theorem pairPeriod : ∀ q : Fin 33, power pair 8 q = power pair 2 q := by decide
theorem zeroPeriod : ∀ q : Fin 33, power zero 11 q = power zero 5 q := by decide

theorem period (f : Fin 33 → Fin 33) (base : Nat)
    (h : ∀ q, power f (base+6) q = power f base q)
    (j : Nat) (hj : base ≤ j) (q : Fin 33) :
    power f (j+6) q = power f j q := by
  rw [show j+6=(base+6)+(j-base) by omega, power_add, h,
      ← power_add, show base+(j-base)=j by omega]

theorem reducePower (f : Fin 33 → Fin 33) (base : Nat)
    (h : ∀ q, power f (base+6) q = power f base q) (j : Nat) :
    ∃ k, k < base+6 ∧ k%6=j%6 ∧ ∀ q, power f j q = power f k q := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hj : j < base+6
    · exact ⟨j,hj,rfl,fun _ => rfl⟩
    · obtain ⟨k,hk,hm,hp⟩ := ih (j-6) (by omega)
      refine ⟨k,hk,by omega,?_⟩
      intro q
      have hh := period f base h (j-6) (by omega) q
      rw [show j=j-6+6 by omega,hh,hp q]

def N (odd : Bool) (j : Nat) : Nat := 2*j+(if odd then 3 else 2)
def aCost (odd : Bool) (j : Nat) : Nat := 2*j+(if odd then 8 else 17)
def prefix (odd : Bool) : List Bool :=
  if odd then [false] else [false,false,true,false]
def inPrefix (mode : Bool) : List Bool :=
  if mode then [true] else [false,false,false]
def outSuffix (mode : Bool) : List Bool :=
  if mode then [false] else [true,true,true]
def growWord (odd : Bool) (j : Nat) (W : List Bool) : List Bool :=
  prefix odd ++ rep [true,false] j ++ W

theorem growSmall : ∀ (mode odd : Bool) (j : Fin 8) (q : Fin 33),
    marked (prepend (inPrefix mode) q) (residue (N odd j.val)) = true →
    marked (prepend (prefix odd) (power pair j.val (prepend (outSuffix mode) q)))
      (residue 4) = true := by decide

theorem blankSmall : ∀ (odd : Bool) (j : Fin 8) (c : Fin 3),
    marked (prepend (Zeros c.val) 0) (residue (N odd j.val)) = true →
    marked (prepend (prefix odd) (power pair j.val (prepend [true,true,true] 0)))
      (residue 4) = true := by decide

theorem incSmall : ∀ (q : Fin 33) (r : Fin 6),
    marked (prepend [false,false,true] q) r = true →
    marked (prepend [false,false] q) (residue (r.val+1)) = true := by decide

theorem dSmall : ∀ (z : Fin 11) (q : Fin 33) (r : Fin 6),
    marked (prepend [false,true,false,true] (power zero z.val (prepend [true] q))) r = true →
    marked q (residue (r.val+5+z.val)) = true := by decide

theorem bad011 : ∀ (q : Fin 33) (r : Fin 6),
    marked (prepend [false,true,true] q) r = false := by decide
theorem bad0100 : ∀ (q : Fin 33) (r : Fin 6),
    marked (prepend [false,true,false,false] q) r = false := by decide
theorem bad01 : ∀ r : Fin 6, marked (prepend [false,true] 0) r = false := by decide
theorem bad010 : ∀ r : Fin 6, marked (prepend [false,true,false] 0) r = false := by decide

theorem residueN (odd : Bool) (j k : Nat) (h : j%6=k%6) :
    residue (N odd j) = residue (N odd k) := by
  apply Fin.ext
  cases odd <;> simp only [residue,N,Bool.false_eq_true,if_false,if_true] <;> omega

theorem goodGrow (mode odd : Bool) (j : Nat) (V : List Bool)
    (h : Good (inPrefix mode++V) (N odd j)) :
    Good (growWord odd j (outSuffix mode++V)) 4 := by
  obtain ⟨k,hk,hm,hpow⟩ := reducePower pair 2 pairPeriod j
  unfold Good at *
  simp only [growWord,prepend_append,prepend_rep] at *
  rw [residueN odd j k hm.symm] at h
  change marked (prepend (prefix odd) (power pair j (prepend (outSuffix mode) (prepend V 0)))) (residue 4) = true
  rw [hpow]
  exact growSmall mode odd ⟨k,hk⟩ (prepend V 0) h

theorem goodBlank (odd : Bool) (j : Nat) (c : Fin 3)
    (h : Good (Zeros c.val) (N odd j)) :
    Good (growWord odd j [true,true,true]) 4 := by
  obtain ⟨k,hk,hm,hpow⟩ := reducePower pair 2 pairPeriod j
  unfold Good at *
  simp only [growWord,prepend_append,prepend_rep]
  rw [residueN odd j k hm.symm] at h
  change marked (prepend (prefix odd) (power pair j (prepend [true,true,true] 0))) (residue 4) = true
  rw [hpow]
  exact blankSmall odd ⟨k,hk⟩ c h

theorem goodInc (V : List Bool) (n : Nat) (h : Good ([false,false,true]++V) n) :
    Good ([false,false]++V) (n+1) := by
  unfold Good at *
  simp only [prepend_append] at *
  have hr : residue (n+1) = residue ((residue n).val+1) := by
    apply Fin.ext
    simp only [residue]
    omega
  rw [hr]
  exact incSmall (prepend V 0) (residue n) h

theorem goodD (z n : Nat) (V : List Bool)
    (h : Good ([false,true,false,true]++Zeros z++(true::V)) n) :
    Good V (n+5+z) := by
  obtain ⟨k,hk,hm,hpow⟩ := reducePower zero 5 zeroPeriod z
  unfold Good at *
  simp only [prepend_append,prepend_zeros] at h
  change marked (prepend [false,true,false,true] (power zero z (prepend [true] (prepend V 0)))) (residue n) = true at h
  rw [hpow] at h
  have hr : residue (n+5+z) = residue ((residue n).val+5+k) := by
    apply Fin.ext
    simp only [residue]
    omega
  rw [hr]
  exact dSmall ⟨k,hk⟩ (prepend V 0) (residue n) h

theorem no011 (V : List Bool) (n : Nat) : ¬ Good ([false,true,true]++V) n := by
  simp [Good,prepend_append,bad011]
theorem no0100 (V : List Bool) (n : Nat) : ¬ Good ([false,true,false,false]++V) n := by
  simp [Good,prepend_append,bad0100]
theorem no01 (n : Nat) : ¬ Good [false,true] n := by simp [Good,bad01]
theorem no010 (n : Nat) : ¬ Good [false,true,false] n := by simp [Good,bad010]

-- Exact original-source primitive macro layer.
theorem rep_single (b : Bool) (j : Nat) : rep [b] j = List.replicate j b := by
  induction j with
  | zero => rfl
  | succ j ih => simp [rep,ih,List.replicate_succ]

theorem repeatAdd (b : Bool) (a c : Nat) :
    List.replicate a b ++ List.replicate c b = List.replicate (a+c) b := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show a+1+c=(a+c)+1 by omega]
    simp only [List.replicate_succ,List.cons_append,ih]

theorem pairOnes (j r : Nat) :
    rep [true,true] j ++ Ones r = Ones (2*j+r) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2*(j+1)+r=(2*j+r)+1+1 by omega]
    simp only [rep,List.cons_append,List.nil_append,ih,List.replicate_succ,List.append_assoc]

theorem aPair (L R : List Bool) :
    run0 p 2 ⟨0,true::L,true::true::R⟩ = some ⟨0,true::true::false::L,R⟩ := rfl

theorem aPairs (j : Nat) (L R : List Bool) :
    run0 p (2*j) ⟨0,true::L,rep [true,true] j++R⟩ =
      some ⟨0,true::(rep [true,false] j++L),R⟩ := by
  have h := sweepR p 0 [true] [] [true,true] [true,false] 2 aPair j L R
  simpa only [List.cons_append,List.nil_append] using h

theorem aOddBase (W : List Bool) :
    run0 p 8 ⟨0,true::W,[true,true]⟩ = some (section (false::W) 4) := rfl
theorem aEvenBase (W : List Bool) :
    run0 p 17 ⟨0,true::W,[true]⟩ = some (section (false::false::true::false::W) 4) := rfl

theorem aSweep (odd : Bool) (j : Nat) (W : List Bool) :
    run0 p (aCost odd j) ⟨0,true::W,Ones (N odd j-1)⟩ =
      some (section (growWord odd j W) 4) := by
  cases odd with
  | false =>
    have h := join0 (aPairs j W [true]) (aEvenBase (rep [true,false] j++W))
    have hR : rep [true,true] j++[true] = Ones (N false j-1) := by
      have hh := pairOnes j 1
      rw [show N false j-1=2*j+1 by simp [N]; omega]
      exact hh
    rw [hR] at h
    simpa only [aCost,growWord,prefix,Bool.false_eq_true,if_false,List.cons_append,List.nil_append] using h
  | true =>
    have h := join0 (aPairs j W [true,true]) (aOddBase (rep [true,false] j++W))
    have hR : rep [true,true] j++[true,true] = Ones (N true j-1) := by
      have hh := pairOnes j 2
      rw [show N true j-1=2*j+2 by simp [N]; omega]
      exact hh
    rw [hR] at h
    simpa only [aCost,growWord,prefix,if_true,List.cons_append,List.nil_append] using h

theorem setup0 (V R : List Bool) :
    run0 p 5 ⟨4,[false,false,false]++V,true::R⟩ =
      some ⟨0,true::([true,true,true]++V),R⟩ := rfl
theorem setup1 (V R : List Bool) :
    run0 p 1 ⟨4,true::V,true::R⟩ = some ⟨0,true::false::V,R⟩ := rfl

theorem onesHead (n : Nat) (h : 0<n) : Ones n = true::Ones (n-1) := by
  cases n with
  | zero => omega
  | succ n => rfl

theorem growRun (mode odd : Bool) (j : Nat) (V : List Bool) :
    run0 p ((if mode then 1 else 5)+aCost odd j)
      (section (inPrefix mode++V) (N odd j)) =
      some (section (growWord odd j (outSuffix mode++V)) 4) := by
  have hn : 0<N odd j := by cases odd <;> simp [N] <;> omega
  have hR := onesHead (N odd j) hn
  cases mode with
  | false =>
    have h := join0 (setup0 V (Ones (N odd j-1)))
      (aSweep odd j ([true,true,true]++V))
    simpa only [section,inPrefix,outSuffix,Bool.false_eq_true,if_false,hR] using h
  | true =>
    have h := join0 (setup1 V (Ones (N odd j-1)))
      (aSweep odd j (false::V))
    simpa only [section,inPrefix,outSuffix,if_true,List.cons_append,List.nil_append,hR] using h

theorem incRun (V : List Bool) (n : Nat) :
    run0 p 5 (section ([false,false,true]++V) n) =
      some (section ([false,false]++V) (n+1)) := rfl

theorem dSetup (V : List Bool) (n : Nat) :
    run0 p 5 (section ([false,true,false,true]++V) n) =
      some ⟨3,[false,false,false]++V,true::Ones n⟩ := rfl

theorem dOne (L R : List Bool) :
    run0 p 1 ⟨3,false::L,R⟩ = some ⟨3,L,true::R⟩ := rfl

theorem dSweep (z : Nat) (L R : List Bool) :
    run0 p z ⟨3,Zeros z++L,R⟩ = some ⟨3,L,Ones z++R⟩ := by
  have h := sweepL p 3 [] [] [false] [true] 1 dOne z L R
  simpa only [List.nil_append,rep_single,Nat.one_mul] using h

theorem dFinish (L R : List Bool) :
    run0 p 1 ⟨3,true::L,R⟩ = some ⟨4,L,true::R⟩ := rfl

theorem dReturn (z n : Nat) (V : List Bool) :
    run0 p (9+z) (section ([false,true,false,true]++Zeros z++(true::V)) n) =
      some (section V (n+5+z)) := by
  have h0 := dSetup (Zeros z++(true::V)) n
  have h1 := dSweep (z+3) (true::V) (true::Ones n)
  have hl : Zeros (z+3)++(true::V) = [false,false,false]++(Zeros z++(true::V)) := rfl
  rw [hl] at h1
  have h := join0 (join0 h0 h1) (dFinish V (Ones (z+3)++true::Ones n))
  have hr : true::(Ones (z+3)++true::Ones n) = Ones (n+5+z) := by
    change Ones 1 ++ (Ones (z+3) ++ (Ones 1 ++ Ones n)) = _
    simp only [repeatAdd]
    congr 1 <;> omega
  rw [show 9+z=5+(z+3)+1 by omega]
  simpa only [section,hr] using h

theorem splitZeros (V : List Bool) :
    (∃ z T, V=Zeros z++(true::T)) ∨ (∃ z, V=Zeros z) := by
  induction V with
  | nil => exact Or.inr ⟨0,rfl⟩
  | cons b V ih =>
    cases b with
    | true => exact Or.inl ⟨0,V,rfl⟩
    | false =>
      rcases ih with ⟨z,T,h⟩ | ⟨z,h⟩
      · exact Or.inl ⟨z+1,T,by rw [h]; rfl⟩
      · exact Or.inr ⟨z+1,by rw [h]; rfl⟩

def Alive (z : Z0) : Prop := ∀ k, ∃ u, run0 p k z = some u

theorem prefixLive {z u : Z0} {t k : Nat} (hk : k≤t)
    (h : run0 p t z = some u) : ∃ v, run0 p k z = some v := by
  rw [show t=k+(t-k) by omega,run0_add] at h
  cases he : run0 p k z with
  | none => simp [he] at h
  | some v => exact ⟨v,by simp [he]⟩

theorem alivePre {z u : Z0} {t : Nat}
    (h : run0 p t z = some u) (ha : Alive u) : Alive z := by
  intro k
  by_cases hk : k≤t
  · exact prefixLive hk h
  · obtain ⟨v,hv⟩ := ha (k-t)
    exact ⟨v,by rw [show k=t+(k-t) by omega]; exact join0 h hv⟩

theorem aliveEq {a b : Z0} (h : ZEq a b) (ha : Alive a) : Alive b := by
  intro k
  obtain ⟨u,hu⟩ := ha k
  obtain ⟨v,hv,_⟩ := runEq p k h hu
  exact ⟨v,hv⟩

theorem dAliveZero (z : Nat) (R : List Bool) : Alive ⟨3,Zeros z,R⟩ := by
  intro k
  induction k generalizing z R with
  | zero => exact ⟨_,rfl⟩
  | succ k ih =>
    cases z with
    | zero =>
      obtain ⟨u,hu⟩ := ih 0 (true::R)
      exact ⟨u,by change run0 p k ⟨3,[],true::R⟩ = some u; exact hu⟩
    | succ z =>
      obtain ⟨u,hu⟩ := ih z (true::R)
      exact ⟨u,by change run0 p k ⟨3,Zeros z,true::R⟩ = some u; exact hu⟩

theorem dEscape (z n : Nat) :
    Alive (section ([false,true,false,true]++Zeros z) n) := by
  exact alivePre (dSetup (Zeros z) n) (dAliveZero (z+3) (true::Ones n))

-- Relate the finite language to actual zipper configurations, modulo
-- trailing blank zeros (RunStack.runEq is the already-proved transport).
def Inv (z : Z0) : Prop :=
  ∃ L n, 4≤n ∧ Good L n ∧ ZEq z (section L n)

def Return (z : Z0) : Prop :=
  Alive z ∨ ∃ t u, 0<t ∧ run0 p t z = some u ∧ Inv u

theorem nextExact {L L' : List Bool} {n n' t : Nat}
    (ht : 0<t) (hn : 4≤n') (hg : Good L' n')
    (hr : run0 p t (section L n) = some (section L' n')) :
    Return (section L n) :=
  Or.inr ⟨t,_,ht,hr,L',n',hn,hg,ZEq.refl _⟩

theorem decompN (n : Nat) (hn : 4≤n) : ∃ odd j, n=N odd j := by
  by_cases he : n%2=0
  · refine ⟨false,(n-2)/2,?_⟩
    simp only [N,Bool.false_eq_true,if_false]
    omega
  · refine ⟨true,(n-3)/2,?_⟩
    simp only [N,if_true]
    omega

theorem growCase (mode : Bool) (V : List Bool) (n : Nat) (hn : 4≤n)
    (hg : Good (inPrefix mode++V) n) :
    Return (section (inPrefix mode++V) n) := by
  obtain ⟨odd,j,rfl⟩ := decompN n hn
  exact nextExact (by cases mode <;> cases odd <;> simp [aCost] <;> omega)
    (by decide) (goodGrow mode odd j V hg) (growRun mode odd j V)

theorem zeroCell (z k : Nat) : cell (Zeros z) k = false := by
  induction z generalizing k with
  | zero => cases k <;> rfl
  | succ z ih => cases k <;> simp [cell,List.replicate_succ,ih]

theorem blankCase (c : Fin 3) (n : Nat) (hn : 4≤n)
    (hg : Good (Zeros c.val) n) :
    Return (section (Zeros c.val) n) := by
  obtain ⟨odd,j,rfl⟩ := decompN n hn
  have h := growRun false odd j []
  have he : ZEq (section (inPrefix false++[]) (N odd j))
      (section (Zeros c.val) (N odd j)) := by
    refine ⟨rfl,?_,WEq.refl _⟩
    intro k
    exact (zeroCell 3 k).trans (zeroCell c.val k).symm
  obtain ⟨u,hu,hEq⟩ := runEq p _ he h
  refine Or.inr ⟨_,u,by cases odd <;> simp [aCost] <;> omega,hu,?_⟩
  exact ⟨growWord odd j [true,true,true],4,by decide,goodBlank odd j c hg,hEq.symm⟩

theorem dCase (V : List Bool) (n : Nat) (hn : 4≤n)
    (hg : Good ([false,true,false,true]++V) n) :
    Return (section ([false,true,false,true]++V) n) := by
  rcases splitZeros V with ⟨z,T,rfl⟩ | ⟨z,rfl⟩
  · exact nextExact (by omega) (by omega) (goodD z n T hg) (dReturn z n T)
  · exact Or.inl (dEscape z n)

theorem advanceRep (L : List Bool) (n : Nat) (hn : 4≤n) (hg : Good L n) :
    Return (section L n) := by
  cases L with
  | nil => exact blankCase 0 n hn hg
  | cons b L =>
    cases b with
    | true => exact growCase true L n hn hg
    | false =>
      cases L with
      | nil => exact blankCase 1 n hn hg
      | cons b L =>
        cases b with
        | false =>
          cases L with
          | nil => exact blankCase 2 n hn hg
          | cons b V =>
            cases b with
            | false => exact growCase false V n hn hg
            | true => exact nextExact (by decide) (by omega) (goodInc V n hg) (incRun V n)
        | true =>
          cases L with
          | nil => exact False.elim (no01 n hg)
          | cons b L =>
            cases b with
            | true => exact False.elim (no011 L n hg)
            | false =>
              cases L with
              | nil => exact False.elim (no010 n hg)
              | cons b V =>
                cases b with
                | false => exact False.elim (no0100 V n hg)
                | true => exact dCase V n hn hg

theorem advance {z : Z0} (h : Inv z) : Return z := by
  obtain ⟨L,n,hn,hg,he⟩ := h
  rcases advanceRep L n hn hg with ha | ⟨t,u,ht,hr,hi⟩
  · exact Or.inl (aliveEq he.symm ha)
  · obtain ⟨v,hv,hEq⟩ := runEq p t he.symm hr
    obtain ⟨L',n',hn',hg',he'⟩ := hi
    exact Or.inr ⟨t,v,ht,hv,L',n',hn',hg',hEq.symm.trans he'⟩

theorem liveFrom (z : Z0) (h : Inv z) : Alive z := by
  intro k
  induction k using Nat.strongRecOn generalizing z with
  | ind k ih =>
    rcases advance h with ha | ⟨t,u,ht,hr,hi⟩
    · exact ha k
    · by_cases hk : k≤t
      · exact prefixLive hk hr
      · obtain ⟨v,hv⟩ := ih (k-t) (by omega) u hi
        exact ⟨v,by rw [show k=t+(k-t) by omega]; exact join0 hr hv⟩

theorem entry : run0 p 15 ⟨0,[],[]⟩ = some (section [false,false] 4) := rfl

theorem entryInv : Inv (section [false,false] 4) := by
  refine ⟨[],4,by decide,by decide,⟨rfl,?_,WEq.refl _⟩⟩
  intro k
  exact (zeroCell 2 k).trans (zeroCell 0 k).symm

theorem blankAlive : Alive ⟨0,[],[]⟩ :=
  alivePre entry (liveFrom _ entryInv)

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨u,hu⟩ := blankAlive n
  have hz : (zrun p n start).map project = some u := (run_project p n start).trans hu
  cases h : zrun p n start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound p m hm n start z h
    rw [start_embed] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

theorem cover_never : Cover NeverHalts p := Cover.leaf p never

#print axioms pairPeriod
#print axioms zeroPeriod
#print axioms goodGrow
#print axioms goodD
#print axioms aSweep
#print axioms dReturn
#print axioms advance
#print axioms never
#print axioms cover_never
end BB6.Agent4Raw56.RA5388
