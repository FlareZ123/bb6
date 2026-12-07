import Box27ReturnInvariant
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D02V06Exponential
open BB6Coverage BB6Coverage.Agent31Pump

-- [8,21,11,6,13,13,2,19,3,7,17,0]
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,5⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,false,3⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨false,true,0⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,false,1⟩)
  | 5,false => some (some ⟨false,false,4⟩)
  | 5,true => some none
  | _,_ => none

def P : List Bool := [true,true,false,false,true,true,false]
def Q : List Bool := [true,true,true,false]
def z2 : List Bool := [false,false]
def five : List Bool := [true,true,true,true,false]
def rp : List Bool := [false,true,true,false]
def marker : List Bool := [false,true]
def shift3 : List Bool := [false,true,false]
def pCode : List Bool := [true,true,false,false,false,true,false]
def qCode : List Bool := [false,false,true,false]
def qFirst : List Bool := [false,true,false,true]
def qPending : List Bool := [false,true,false,false]
def pPending : List Bool := [false,true,false,true,true,false,false]
def pDone : List Bool := [false,true,false,true,true,false,true]
def pCap : List Bool := [false,true,false,false,true,false,true]
def entryTail : List Bool := [false,true,false,true,false,true]
def nestedTail : List Bool := [true,true,false,true]
def pendingTail : List Bool := [false,true,true,false,false]
def doneTail : List Bool := [false,true,true,false,true]
def capTail : List Bool := [false,false,true,false,true]
def cap : List Bool := P ++ [true]
def right (a b : Nat) : List Bool := rp ++ rep P a ++ rep Q b ++ cap
def front (a b : Nat) : Z0 := ⟨2,[],P ++ rep P a ++ rep Q b ++ cap⟩
def value (a b : Nat) : Nat := 13*4^a+191*2^a+26*2^a*b

-- Literal computations, with untouched tails universally quantified.
theorem enter (R : List Bool) :
    run0 table 42 ⟨2,[],P++R⟩ = some ⟨0,z2++entryTail,five++R⟩ := by rfl
theorem nestedEnter (L R : List Bool) :
    run0 table 31 ⟨5,pPending++L,rp++R⟩ =
      some ⟨0,z2++nestedTail++L,five++R⟩ := by rfl
theorem scanP (L R : List Bool) :
    run0 table 27 ⟨0,z2++L,five++P++R⟩ =
      some ⟨0,z2++pCode++L,five++R⟩ := by rfl
theorem scanQ (L R : List Bool) :
    run0 table 8 ⟨0,z2++L,five++Q++R⟩ =
      some ⟨0,z2++qCode++L,five++R⟩ := by rfl
theorem terminal (L : List Bool) :
    run0 table 121 ⟨0,z2++L,five++cap⟩ =
      some ⟨5,qFirst++shift3++L,right 0 0⟩ := by rfl
theorem emitFirstQ (L R : List Bool) :
    run0 table 18 ⟨5,qFirst++marker++L,rp++R⟩ =
      some ⟨5,marker++L,rp++Q++R⟩ := by rfl
theorem emitQ (L R : List Bool) :
    run0 table 18 ⟨5,qPending++marker++L,rp++R⟩ =
      some ⟨5,marker++L,rp++Q++R⟩ := by rfl
theorem emitP (L R : List Bool) :
    run0 table 7 ⟨5,pDone++marker++L,rp++R⟩ =
      some ⟨5,marker++L,rp++P++R⟩ := by rfl
theorem emitCap (L R : List Bool) :
    run0 table 7 ⟨5,pCap++marker++L,rp++R⟩ =
      some ⟨5,marker++L,rp++P++R⟩ := by rfl
theorem finish (R : List Bool) :
    run0 table 3 ⟨5,marker,rp++R⟩ = some ⟨2,[],P++R⟩ := by rfl

theorem shiftRepeat (C D : List Bool) (h : shift3++C=D++shift3)
    (n : Nat) (L : List Bool) :
    shift3++rep C n++L = rep D n++shift3++L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep,List.append_assoc]
    rw [← List.append_assoc shift3 C, h]
    simp only [List.append_assoc]
    simpa only [List.append_assoc] using congrArg (fun x => D++x) ih

theorem prepare (a b : Nat) (L : List Bool) :
    run0 table (27*a+8*b+121) ⟨0,z2++L,five++rep P a++rep Q b++cap⟩ =
      some ⟨5,qFirst++rep qPending b++rep pPending a++shift3++L,right 0 0⟩ := by
  have H1 := sweepR table 0 z2 five P pCode 27 scanP a L (rep Q b++cap)
  have H2 := sweepR table 0 z2 five Q qCode 8 scanQ b (rep pCode a++L) cap
  have H3 := terminal (rep qCode b++(rep pCode a++L))
  have J1 := join0 H1 H2
  have J2 := join0 J1 H3
  have eqQ := shiftRepeat qCode qPending (by rfl) b (rep pCode a++L)
  have eqP := shiftRepeat pCode pPending (by rfl) a L
  simp only [List.append_assoc] at eqQ eqP J2 ⊢
  rw [← eqP,← eqQ]
  exact J2

theorem pStarts (a : Nat) (L : List Bool) :
    ∃ T, rep pPending a++marker++L=marker++T := by
  cases a with
  | zero => exact ⟨L,rfl⟩
  | succ a => exact ⟨pendingTail++rep pPending a++marker++L,by simp only [rep,List.append_assoc]; rfl⟩

theorem qStarts (a b : Nat) (L : List Bool) :
    ∃ T, rep qPending b++rep pPending a++marker++L=marker++T := by
  cases b with
  | zero => exact pStarts a L
  | succ b => exact ⟨[false,false]++rep qPending b++rep pPending a++marker++L,
      by simp only [rep,List.append_assoc]; rfl⟩

theorem consumeQ (b : Nat) (L R : List Bool) :
    run0 table (18*b) ⟨5,rep qPending b++marker++L,rp++R⟩ =
      some ⟨5,marker++L,rp++rep Q b++R⟩ := by
  induction b generalizing R with
  | zero => rfl
  | succ b ih =>
    obtain ⟨T,hT⟩ : ∃ T, rep qPending b++marker++L=marker++T := by
      cases b with
      | zero => exact ⟨L,rfl⟩
      | succ b => exact ⟨[false,false]++rep qPending b++marker++L,by simp only [rep,List.append_assoc]; rfl⟩
    have H1 := emitQ T R
    simp only [List.append_assoc] at hT H1
    rw [← hT] at H1
    have H1' : run0 table 18 ⟨5,rep qPending (b+1)++marker++L,rp++R⟩ =
        some ⟨5,rep qPending b++marker++L,rp++(Q++R)⟩ := by
      simpa only [rep,List.append_assoc] using H1
    have H2 := ih (Q++R)
    have J := join0 H1' H2
    rw [Nat.mul_succ,Nat.add_comm (18*b) 18]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep Q b) Q R,rep_snoc Q b] using J

theorem ready (a b : Nat) (L : List Bool) :
    run0 table (18+18*b)
      ⟨5,qFirst++rep qPending b++rep pPending a++marker++L,right 0 0⟩ =
      some ⟨5,rep pPending a++marker++L,right 0 (b+1)⟩ := by
  obtain ⟨T,hT⟩ := qStarts a b L
  have H1 := emitFirstQ T cap
  simp only [List.append_assoc] at hT H1
  rw [← hT] at H1
  obtain ⟨U,hU⟩ := pStarts a L
  have H2 := consumeQ b U (Q++cap)
  simp only [List.append_assoc] at hU H2
  rw [← hU] at H2
  have H1' : run0 table 18
      ⟨5,qFirst++rep qPending b++rep pPending a++marker++L,right 0 0⟩ =
      some ⟨5,rep qPending b++(rep pPending a++marker++L),rp++(Q++cap)⟩ := by
    simpa only [right,rep,List.nil_append,List.append_nil,List.append_assoc] using H1
  have H2' : run0 table (18*b)
      ⟨5,rep qPending b++(rep pPending a++marker++L),rp++(Q++cap)⟩ =
      some ⟨5,rep pPending a++marker++L,right 0 (b+1)⟩ := by
    simpa only [right,rep,List.nil_append,List.append_nil,List.append_assoc,
      ← List.append_assoc (rep Q b) Q cap,rep_snoc Q b] using H2
  exact join0 H1' H2'

theorem squarePow (a : Nat) : 2^a * 2^a = 4^a := by
  rw [← Nat.mul_pow]

theorem valueStep (a b : Nat) : value (a+1) b = value a b + value a (b+2^a) := by
  have h4 : 4^(a+1) = 4*4^a := by rw [Nat.pow_succ,Nat.mul_comm]
  have h2 : 2^(a+1) = 2*2^a := by rw [Nat.pow_succ,Nat.mul_comm]
  have hm : 26*2^a*(b+2^a) = 26*(2^a*b)+26*4^a := by
    rw [Nat.mul_add,Nat.mul_assoc,Nat.mul_assoc,squarePow]
  have hm2 : 26*2^(a+1)*b = 2*(26*(2^a*b)) := by rw [h2]; ac_rfl
  unfold value
  rw [hm,hm2,h4,h2,Nat.mul_assoc 26]
  omega

def NestedRule (a : Nat) : Prop :=
  ∀ (b : Nat) (L : List Bool), ∃ t,
    t+34=value a b ∧
    run0 table t ⟨5,pPending++L,right a b⟩ =
      some ⟨5,pDone++L,right a (b+2^a)⟩

-- Pop n pending P blocks. The last call sees n-1 already restored P
-- blocks, so every nested invocation uses a strictly smaller parameter.
theorem restoreP (N : Nat) (small : ∀ i, i<N → NestedRule i)
    (n : Nat) (bound : n≤N) (b : Nat) (L : List Bool) :
    ∃ t, t+(170+27*n+26*b)+34=value n b ∧
      run0 table t ⟨5,rep pPending n++marker++L,right 0 (b+1)⟩ =
        some ⟨5,marker++L,right n (b+2^n)⟩ := by
  induction n generalizing L with
  | zero => exact ⟨0,by simp [value]; omega,rfl⟩
  | succ n ih =>
    obtain ⟨t,ht,H1⟩ := ih (by omega) (pendingTail++marker++L)
    have split : rep pPending (n+1)=rep pPending n++pPending := by
      rw [rep_snoc]; rfl
    have H1' : run0 table t
        ⟨5,rep pPending (n+1)++marker++L,right 0 (b+1)⟩ =
        some ⟨5,pPending++marker++L,right n (b+2^n)⟩ := by
      rw [split]
      simpa only [List.append_assoc,List.cons_append,List.nil_append,pPending,marker,pendingTail] using H1
    obtain ⟨u,hu,H2⟩ := small n (by omega) (b+2^n) (marker++L)
    have hb : (b+2^n)+2^n=b+2^(n+1) := by rw [Nat.pow_succ]; omega
    rw [hb] at H2
    have H3 : run0 table 7
        ⟨5,pDone++marker++L,right n (b+2^(n+1))⟩ =
        some ⟨5,marker++L,right (n+1) (b+2^(n+1))⟩ := by
      simpa only [right,rep,List.append_assoc] using
        emitP L (rep P n++rep Q (b+2^(n+1))++cap)
    have J := join0 (join0 H1' H2) H3
    refine ⟨t+u+7,?_,J⟩
    rw [valueStep]
    omega

theorem nestedBound (a : Nat) (small : ∀ i, i<a → NestedRule i) : NestedRule a := by
  intro b L
  have H1 := nestedEnter L (rep P a++rep Q b++cap)
  have H1' : run0 table 31 ⟨5,pPending++L,right a b⟩ =
      some ⟨0,z2++(nestedTail++L),five++rep P a++rep Q b++cap⟩ := by
    simpa only [right,List.append_assoc] using H1
  have H2 := prepare a b (nestedTail++L)
  have H2' : run0 table (27*a+8*b+121)
      ⟨0,z2++(nestedTail++L),five++rep P a++rep Q b++cap⟩ =
      some ⟨5,qFirst++rep qPending b++rep pPending a++marker++(doneTail++L),right 0 0⟩ := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append,shift3,nestedTail,marker,doneTail] using H2
  have H3 := ready a b (doneTail++L)
  obtain ⟨t,ht,H4⟩ := restoreP a small a (by omega) b (doneTail++L)
  have J := join0 (join0 (join0 H1' H2') H3) H4
  refine ⟨31+(27*a+8*b+121)+(18+18*b)+t,by omega,?_⟩
  simpa only [List.append_assoc,List.cons_append,List.nil_append,pDone,marker,doneTail] using J

theorem nestedRule (a : Nat) : NestedRule a := by
  have all : ∀ N i, i≤N → NestedRule i := by
    intro N
    induction N with
    | zero =>
      intro i hi
      apply nestedBound i
      intro j hj
      omega
    | succ N ih =>
      intro i hi
      apply nestedBound i
      intro j hj
      exact ih j (by omega)
  exact all a a (by omega)

theorem entry : run0 table 244 ⟨0,[],[]⟩ = some (front 1 1) := by rfl

theorem next (a b : Nat) :
    ∃ t, 0<t ∧ t+13=value a b ∧
      run0 table t (front a b)=some (front (a+1) (b+2^a)) := by
  have H1 := enter (rep P a++rep Q b++cap)
  have H1' : run0 table 42 (front a b) =
      some ⟨0,z2++entryTail,five++rep P a++rep Q b++cap⟩ := by
    simpa only [front,List.append_assoc] using H1
  have H2 := prepare a b entryTail
  have H2' : run0 table (27*a+8*b+121)
      ⟨0,z2++entryTail,five++rep P a++rep Q b++cap⟩ =
      some ⟨5,qFirst++rep qPending b++rep pPending a++marker++(capTail++marker),right 0 0⟩ := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append,shift3,entryTail,marker,capTail] using H2
  have H3 := ready a b (capTail++marker)
  obtain ⟨t,ht,H4⟩ := restoreP a (fun i _ => nestedRule i) a (by omega) b (capTail++marker)
  have H5 : run0 table 7 ⟨5,marker++(capTail++marker),right a (b+2^a)⟩ =
      some ⟨5,marker,right (a+1) (b+2^a)⟩ := by
    simpa only [right,rep,List.append_assoc,List.append_nil,List.cons_append,List.nil_append,pCap,marker,capTail] using
      emitCap [] (rep P a++rep Q (b+2^a)++cap)
  have H6 : run0 table 3 ⟨5,marker,right (a+1) (b+2^a)⟩ =
      some (front (a+1) (b+2^a)) := by
    simpa only [right,front,List.append_assoc] using
      finish (rep P (a+1)++rep Q (b+2^a)++cap)
  have J := join0 (join0 (join0 (join0 (join0 H1' H2') H3) H4) H5) H6
  exact ⟨42+(27*a+8*b+121)+(18+18*b)+t+7+3,by omega,by omega,J⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_return table (fun z => ∃ a b, z=front a b) 244 _ _ m hm
  · exact ⟨front 1 1,⟨1,1,rfl⟩,entry⟩
  · intro z hz
    obtain ⟨a,b,rfl⟩ := hz
    obtain ⟨t,ht,_,H⟩ := next a b
    exact ⟨t,front (a+1) (b+2^a),ht,⟨a+1,b+2^a,rfl⟩,H⟩

#print axioms nestedRule
#print axioms next
#print axioms never
end BB6.Agent49.Box27D02V06Exponential
