import TernaryCounterCore
namespace BB6.BinaryGrowth
open BB6Coverage BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter
set_option maxHeartbeats 0

def P2 : List Bool := [false,true]
def P3 : List Bool := [false,true,true]
def Q3 : List Bool := [false,false,true]

theorem ones_snoc (k : Nat) (R : List Bool) :
    ones k ++ true::R = true::(ones k++R) := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [ones,rep] using congrArg (List.cons true) ih

theorem ones_add (a b : Nat) : ones (a+b) = ones a ++ ones b := by
  induction a with
  | zero => simp [ones,rep]
  | succ a ih =>
    rw [Nat.succ_add]
    simpa [ones,rep] using congrArg (List.cons true) ih

theorem live_source (p : PartialMachine) {a b c : Z0}
    (h : Live p a c) (he : ZEq a b) : Live p b c := by
  obtain ⟨n,z,hn,hz,ht⟩ := h
  obtain ⟨w,hw,heq⟩ := run_congr p n he hz
  exact ⟨n,w,hn,hw,z_trans (z_symm heq) ht⟩

theorem carryC (p : PartialMachine)
    (h : ∀ L R : List Bool,
      run0 p 3 ⟨2,false::L,true::R⟩ = some ⟨2,false::true::L,R⟩)
    (k : Nat) (L R : List Bool) :
    run0 p (3*k) ⟨2,false::L,ones k++R⟩ =
      some ⟨2,false::(ones k++L),R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h1 := h L (ones k++R)
    have h2 := ih (true::L)
    have hh := join0 h1 h2
    rw [show 3+3*k=3*(k+1) by omega,ones_snoc] at hh
    exact hh

theorem sweepBit (p : PartialMachine) (q : Fin 6)
    (h : p (q,true) = some (some ⟨false,false,q⟩))
    (k : Nat) (L R : List Bool) :
    run0 p k ⟨q,ones k++L,R⟩ =
      some ⟨q,L,zeros k++R⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h1 : run0 p 1 ⟨q,ones (k+1)++L,R⟩ =
      some ⟨q,ones k++L,false::R⟩ := by simp [ones,rep,run0,step0,h,move0]
    have hh := join0 h1 (ih (false::R))
    rw [show 1+k=k+1 by omega,zeros_snoc] at hh
    exact hh

theorem rightC (p : PartialMachine)
    (hstart : ∀ L R : List Bool,
      run0 p 2 ⟨0,false::L,false::false::R⟩ = some ⟨2,false::true::true::L,R⟩)
    (hcarry : ∀ L R : List Bool,
      run0 p 3 ⟨2,false::L,true::R⟩ = some ⟨2,false::true::L,R⟩)
    (hend : ∀ L R : List Bool,
      run0 p 4 ⟨2,false::true::L,false::R⟩ = some ⟨5,L,false::false::true::R⟩)
    (hf : p (5,true) = some (some ⟨false,false,5⟩))
    (L R : List Bool) (k : Nat) :
    Live p ⟨0,false::L,false::false::(ones k++false::R)⟩
      ⟨5,L,zeros (k+3)++true::R⟩ := by
  have h1 := hstart L (ones k++false::R)
  have h2 := carryC p hcarry k (true::true::L) (false::R)
  have he : ones k++true::true::L = true::(ones (k+1)++L) := by
    rw [ones_snoc,ones_snoc]
    rfl
  rw [he] at h2
  have h3 := hend (ones (k+1)++L) R
  have h4 := sweepBit p 5 hf (k+1) L (false::false::true::R)
  have hh := join0 (join0 (join0 h1 h2) h3) h4
  have hz : zeros (k+1)++false::false::true::R = zeros (k+3)++true::R := by
    calc
      _ = zeros (k+1) ++ (zeros 2 ++ true::R) := rfl
      _ = (zeros (k+1) ++ zeros 2) ++ true::R := by rw [List.append_assoc]
      _ = zeros (k+3) ++ true::R := by rw [← zeros_add]
  rw [hz] at hh
  exact live_exact p (by omega) hh

theorem scanD (p : PartialMachine)
    (h : p (3,true) = some (some ⟨true,true,3⟩))
    (k : Nat) (L R : List Bool) :
    run0 p k ⟨3,(ones k++false::R).headD false::L,(ones k++false::R).tail⟩ =
      some ⟨3,false::(ones k++L),R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h1 : run0 p 1 ⟨3,true::L,ones k++false::R⟩ =
      some ⟨3,(ones k++false::R).headD false::true::L,(ones k++false::R).tail⟩ := by
        simp [run0,step0,h,move0]
    have hh := join0 h1 (ih (true::L))
    rw [show 1+k=k+1 by omega,ones_snoc] at hh
    exact hh

theorem rightD (p : PartialMachine)
    (hs : ∀ L R : List Bool,
      run0 p 2 ⟨0,false::L,false::false::R⟩ = some ⟨2,false::true::true::L,R⟩)
    (hc : p (2,false) = some (some ⟨false,true,3⟩))
    (hd : p (3,true) = some (some ⟨true,true,3⟩))
    (hD0 : p (3,false) = some (some ⟨true,false,4⟩))
    (he : p (4,true) = some (some ⟨false,false,4⟩))
    (hend : ∀ L R : List Bool,
      run0 p 3 ⟨4,false::true::true::L,R⟩ = some ⟨5,L,false::false::false::R⟩)
    (L R : List Bool) (k : Nat) :
    Live p ⟨0,false::L,false::false::(ones k++false::R)⟩
      ⟨5,L,zeros (k+3)++true::R⟩ := by
  have h1 := hs L (ones k++false::R)
  have h2 : run0 p 1 ⟨2,false::true::true::L,ones k++false::R⟩ =
      some ⟨3,(ones k++false::R).headD false::false::true::true::L,(ones k++false::R).tail⟩ := by
    simp [run0,step0,hc,move0]
  have h3 := scanD p hd k (false::true::true::L) R
  have h4 : run0 p 1 ⟨3,false::(ones k++false::true::true::L),R⟩ =
      some ⟨4,ones k++false::true::true::L,true::R⟩ := by simp [run0,step0,hD0,move0]
  have h5 := sweepBit p 4 he k (false::true::true::L) (true::R)
  have h6 := hend L (zeros k++true::R)
  have hh := join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6
  exact live_exact p (by omega) hh

theorem transferL (p : PartialMachine) (P Q pre : List Bool) (t n : Nat)
    (h : ∀ L R : List Bool,
      run0 p t ⟨5,P++L,pre++R⟩ = some ⟨5,L,pre++Q++R⟩)
    (L R : List Bool) :
    run0 p (t*n) ⟨5,rep P n++L,pre++R⟩ =
      some ⟨5,L,pre++rep Q n++R⟩ := by
  induction n generalizing R with
  | zero => simp [rep,run0]
  | succ n ih =>
    have h1 := h (rep P n++L) R
    have h2 := ih (Q++R)
    have h1' : run0 p t ⟨5,rep P (n+1)++L,pre++R⟩ =
      some ⟨5,rep P n++L,pre++(Q++R)⟩ := by simpa [rep,List.append_assoc] using h1
    have hh := join0 h1' h2
    rw [Nat.mul_succ,Nat.add_comm (t*n) t]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep Q n) Q R,rep_snoc Q n] using hh

theorem transferR (p : PartialMachine) (P Q : List Bool) (t n : Nat)
    (h : ∀ L R : List Bool,
      run0 p t ⟨0,false::L,Q++R⟩ = some ⟨0,false::(P++L),R⟩)
    (L R : List Bool) :
    run0 p (t*n) ⟨0,false::L,rep Q n++R⟩ =
      some ⟨0,false::(rep P n++L),R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 := h L (rep Q n++R)
    have h1' : run0 p t ⟨0,false::L,rep Q (n+1)++R⟩ =
      some ⟨0,false::(P++L),rep Q n++R⟩ := by simpa [rep,List.append_assoc] using h1
    have hh := join0 h1' (ih (P++L))
    rw [Nat.mul_succ,Nat.add_comm (t*n) t]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep P n) P L,rep_snoc P n] using hh

theorem transferRLook (p : PartialMachine) (t n : Nat)
    (h : ∀ L R : List Bool,
      run0 p t ⟨0,false::L,false::true::false::R⟩ =
        some ⟨0,false::false::true::L,false::R⟩)
    (L R : List Bool) :
    run0 p (t*n) ⟨0,false::L,rep P2 n++false::R⟩ =
      some ⟨0,false::(rep P2 n++L),false::R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have he : ∃ U, rep P2 n++false::R = false::U := by
      cases n <;> exact ⟨_,rfl⟩
    obtain ⟨U,hu⟩ := he
    have h1 := h L U
    have h1' : run0 p t ⟨0,false::L,rep P2 (n+1)++false::R⟩ =
      some ⟨0,false::(P2++L),rep P2 n++false::R⟩ := by
      simp only [rep,List.append_assoc]
      rw [hu]
      exact h1
    have hh := join0 h1' (ih (P2++L))
    rw [Nat.mul_succ,Nat.add_comm (t*n) t]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep P2 n) P2 L,rep_snoc P2 n] using hh

theorem rotateBlocks (a b : List Bool) (n : Nat) (R : List Bool) :
    a++rep (b++a) n++b++R = rep (a++b) (n+1)++R := by
  induction n with
  | zero => simp [rep,List.append_assoc]
  | succ n ih => simp only [rep,List.append_assoc] at *; rw [← ih]

theorem firstZero (bs : List Bool) :
    ∃ k R, StackEq bs (ones k++false::R) := by
  induction bs with
  | nil => exact ⟨0,[],stack_blank 1⟩
  | cons b bs ih =>
    cases b
    · exact ⟨0,bs,stack_refl _⟩
    · obtain ⟨k,R,h⟩ := ih
      exact ⟨k+1,R,stack_cons true h⟩

def GrowthLaws (p : PartialMachine) (P : List Bool) : Prop :=
  ∀ n k R, Live p ⟨0,false::rep P n,false::false::(ones k++false::R)⟩
    ⟨0,false::rep P (n+1),false::false::(zeros k++true::R)⟩

theorem returnLook (p : PartialMachine)
    (hL : ∀ L R : List Bool,
      run0 p 4 ⟨5,P2++L,false::R⟩ = some ⟨5,L,false::(P2++R)⟩)
    (hB : ∀ R : List Bool, run0 p 3 ⟨5,[],false::R⟩ = some ⟨0,[],P2++R⟩)
    (hR : ∀ L R : List Bool,
      run0 p 4 ⟨0,false::L,false::true::false::R⟩ =
        some ⟨0,false::false::true::L,false::R⟩)
    (n k : Nat) (R : List Bool) :
    Live p ⟨5,rep P2 n,zeros (k+3)++true::R⟩
      ⟨0,false::rep P2 (n+1),false::false::(zeros k++true::R)⟩ := by
  have hL' : ∀ L R : List Bool,
      run0 p 4 ⟨5,P2++L,[false]++R⟩ = some ⟨5,L,[false]++P2++R⟩ := hL
  have h1 := transferL p P2 P2 [false] 4 n hL' [] (zeros (k+2)++true::R)
  have h1' : run0 p (4*n) ⟨5,rep P2 n,zeros (k+3)++true::R⟩ =
      some ⟨5,[],false::(rep P2 n++zeros (k+2)++true::R)⟩ := by
    simpa [zeros,rep,List.append_nil,List.append_assoc] using h1
  have h2 := hB (rep P2 n++zeros (k+2)++true::R)
  have hh := join0 h1' h2
  have hh' : run0 p (4*n+3) ⟨5,rep P2 n,zeros (k+3)++true::R⟩ =
      some ⟨0,[],rep P2 (n+1)++false::(zeros (k+1)++true::R)⟩ := by
    simpa [zeros,rep,List.append_assoc] using hh
  have h3 := transferRLook p 4 (n+1) hR [] (zeros (k+1)++true::R)
  rw [List.append_nil] at h3
  have eq : ZEq ⟨0,[false],rep P2 (n+1)++false::(zeros (k+1)++true::R)⟩
                ⟨0,[],rep P2 (n+1)++false::(zeros (k+1)++true::R)⟩ :=
    ⟨rfl,stack_symm (stack_blank 1),stack_refl _⟩
  obtain ⟨z,hz,hz'⟩ := run_congr p _ eq h3
  exact ⟨_,z,by omega,join0 hh' hz,z_symm hz'⟩

theorem returnRotate (p : PartialMachine) (P a : List Bool) (tL tB tR : Nat)
    (hb : 0<tB)
    (hL : ∀ L R : List Bool,
      run0 p tL ⟨5,P++L,R⟩ = some ⟨5,L,(false::a)++R⟩)
    (hB : ∀ R : List Bool, run0 p tB ⟨5,[],R⟩ = some ⟨0,[],a++R⟩)
    (hR : ∀ L R : List Bool,
      run0 p tR ⟨0,false::L,(a++[false])++R⟩ =
        some ⟨0,false::(P++L),R⟩)
    (n k : Nat) (R : List Bool) :
    Live p ⟨5,rep P n,zeros (k+3)++true::R⟩
      ⟨0,false::rep P (n+1),false::false::(zeros k++true::R)⟩ := by
  have h1 := transferL p P (false::a) [] tL n hL [] (zeros (k+3)++true::R)
  simp only [List.append_nil,List.nil_append] at h1
  have h2 := hB (rep (false::a) n++(zeros (k+3)++true::R))
  have hh := join0 h1 h2
  have hrot := rotateBlocks a [false] n (zeros (k+2)++true::R)
  have hh' : run0 p (tL*n+tB) ⟨5,rep P n,zeros (k+3)++true::R⟩ =
      some ⟨0,[],rep (a++[false]) (n+1)++zeros (k+2)++true::R⟩ := by
    have e : a++(rep (false::a) n++(zeros (k+3)++true::R)) =
      rep (a++[false]) (n+1)++zeros (k+2)++true::R := by
      simpa [zeros,rep,List.append_assoc] using hrot
    rw [e] at hh
    exact hh
  have h3 := transferR p P (a++[false]) tR (n+1) hR [] (zeros (k+2)++true::R)
  simp only [List.append_nil,← List.append_assoc] at h3
  have eq : ZEq ⟨0,[false],rep (a++[false]) (n+1)++zeros (k+2)++true::R⟩
                ⟨0,[],rep (a++[false]) (n+1)++zeros (k+2)++true::R⟩ :=
    ⟨rfl,stack_symm (stack_blank 1),stack_refl _⟩
  obtain ⟨z,hz,hz'⟩ := run_congr p _ eq h3
  exact ⟨_,z,by omega,join0 hh' hz,z_symm hz'⟩

#print axioms returnLook
#print axioms returnRotate
#print axioms rightC
#print axioms rightD
#print axioms transferL
#print axioms transferRLook
end BB6.BinaryGrowth
