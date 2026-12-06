import F22P131Countdown
import F05CoupledBudgetProof

namespace BB6.Agent10F22P131Sweep
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
open BB6.Agent10F22P131
open BB6.Agent10F05CoupledBudget (val val_zero val_ones len_ones)
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def U : List Bool := [false,false,false,true]
def V : List Bool := [false,false,true,true]
def X : List Bool := [false,false,true,false]
def W : List Bool := [false,true,false,false,true,false]

def enc : List Bool → List Bool
  | [] => []
  | b::bs => (if b then O else Z) ++ enc bs

theorem enc_zero (n : Nat) : enc (zeros n) = rep Z n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [zeros,rep] at ih ⊢; change Z ++ enc (rep [false] n) = Z ++ rep Z n; rw [ih]

theorem enc_one (n : Nat) : enc (ones n) = rep O n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ones,rep] at ih ⊢; change O ++ enc (rep [true] n) = O ++ rep O n; rw [ih]

theorem len_zeros (n : Nat) : (zeros n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeros,rep] at *; omega

theorem rep_add (B : List Bool) (a b : Nat) : rep B (a+b) = rep B a ++ rep B b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [rep,List.append_assoc,ih]

theorem doubleP (n : Nat) : rep Z n = rep P (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Z++rep Z n = rep P (2*(n+1))
    rw [ih,show 2*(n+1)=2+2*n by omega,rep_add]
    rfl

theorem padR (L R : List Bool) (n : Nat) :
    ZEq (cfg L R) (cfg L (R++List.replicate n false)) := by
  have he := stack_pad R n
  refine ⟨rfl,?_,stack_tail he⟩
  change StackEq (R.headD false::L) ((R++List.replicate n false).headD false::L)
  rw [stack_head he]
  exact stack_refl _

theorem pushU1 (L R : List Bool) :
    run0 parent 4 (cfg L (U++R)) = some (cfg (V++L) R) := by rfl

theorem pushU (n : Nat) (L R : List Bool) :
    run0 parent (4*n) (cfg L (rep U n++R)) = some (cfg (rep V n++L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (pushU1 L (rep U n++R)) (ih (V++L))
    rw [show 4+4*n=4*(n+1) by omega] at h
    simpa only [rep,List.append_assoc,← List.append_assoc (rep V n) V L,rep_snoc V n] using h

theorem popV1 (L T : List Bool) :
    run0 parent 6 (cfg (V++L) (true::T)) = some (cfg L (true::(X++T))) := by rfl

theorem popV (n : Nat) (L T : List Bool) :
    run0 parent (6*n) (cfg (rep V n++L) (true::T)) =
      some (cfg L (true::(rep X n++T))) := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    have h := join0 (popV1 (rep V n++L) T) (ih (X++T))
    rw [show 6+6*n=6*(n+1) by omega] at h
    simpa only [rep,List.append_assoc,← List.append_assoc (rep X n) X T,rep_snoc X n] using h

theorem rotateX (n : Nat) (T : List Bool) :
    false::(rep X n++T) = rep U n++false::T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep,List.append_assoc]
    change [false,false,false,true] ++ (false::(rep X n++T)) =
      [false,false,false,true] ++ (rep U n++false::T)
    rw [ih]

theorem left_dec (bs : List Bool) (T : List Bool) (hb : 0 < val bs) :
    ∃ cs, cs.length = bs.length ∧ val cs+1 = val bs ∧
      Live parent (cfg (enc bs) (true::T)) (cfg (enc cs) (false::T)) := by
  induction bs generalizing T with
  | nil => simp [val] at hb
  | cons b bs ih =>
    cases b with
    | true =>
      refine ⟨false::bs,rfl,?_,?_⟩
      · simp [val]; omega
      · exact live_exact parent (n:=10) (by omega) (by rfl)
    | false =>
      have h : run0 parent 6 (cfg (enc (false::bs)) (true::T)) =
          some (cfg (enc bs) (true::(W++T))) := rfl
      have hb' : 0 < val bs := by simp [val] at hb; omega
      obtain ⟨cs,hl,hv,g⟩ := ih (W++T) hb'
      have j : run0 parent 6 (cfg (enc cs) (false::(W++T))) =
          some (cfg (enc (true::cs)) (false::T)) := rfl
      refine ⟨true::cs,by simp [hl],?_,live_prefix parent h (live_trans parent g (live_exact parent (by omega) j))⟩
      simp [val]
      omega

/-- All-zero counter: exactly w binary pairs are popped; the left stack
becomes blank and the right acquires an odd number of P blocks. -/
theorem left_exit (w : Nat) (T : List Bool) :
    run0 parent (6*(w+1)) (cfg (rep Z (w+1)) (true::T)) =
      some (cfg [] (A++rep P (2*w+1)++false::T)) := by
  have h : run0 parent 6 (cfg (Z++rep Z w) (true::T)) =
      some (cfg (rep Z w) (A++P++false::T)) := rfl
  have g := popAll w [] (P++false::T)
  simp only [List.append_nil,List.append_assoc] at h g
  have hh := join0 h g
  rw [show 6+6*w=6*(w+1) by omega] at hh
  simpa only [rep,List.append_assoc,List.append_nil,doubleP,rep_add,← List.append_assoc (rep P (2*w)) P (false::T),rep_snoc P (2*w)] using hh

/-- First turn of the token sweep; arbitrary unscanned right suffix. -/
theorem prepare1 (L : List Bool) (p : Nat) (T : List Bool) :
    run0 parent (10*p) (cfg L (rep U p++true::T)) =
      some (cfg L (true::(rep X p++T))) := by
  have h := pushU p L (true::T)
  have g := popV p L T
  have hh := join0 h g
  rw [show 4*p+6*p=10*p by omega] at hh
  exact hh

theorem turn0 (L T : List Bool) :
    run0 parent 8 (cfg L ([false,false,false,false,true]++T)) =
      some (cfg L (true::(P++true::T))) := by rfl

theorem turnBlank (L : List Bool) :
    run0 parent 8 (cfg L []) = some (cfg L (true::P)) := by rfl

theorem prepare0 (L : List Bool) (p : Nat) (T : List Bool) :
    run0 parent (10*p+8) (cfg L (rep U p++false::(U++T))) =
      some (cfg L (true::(rep X p++P++true::T))) := by
  have h := pushU p L (false::(U++T))
  have g := turn0 (rep V p++L) T
  have j := popV p L (P++true::T)
  have hh := join0 (join0 h g) j
  rw [show 4*p+8+6*p=10*p+8 by omega] at hh
  simpa only [List.append_assoc] using hh

theorem prepareBlank (L : List Bool) (p : Nat) :
    run0 parent (10*p+8) (cfg L (rep U p)) =
      some (cfg L (true::(rep X p++P))) := by
  have h := pushU p L []
  have g := turnBlank (rep V p++L)
  have j := popV p L P
  have hh := join0 (join0 h g) j
  rw [show 4*p+8+6*p=10*p+8 by omega] at hh
  simpa only [List.append_nil] using hh


def data (p : Nat) (v : Bool) (q : Nat) : List Bool :=
  rep U p ++ v::rep U q

def counter (bs : List Bool) (p : Nat) (v : Bool) (q : Nat) : Z0 :=
  cfg (enc bs) (data p v q)

def outer (n m : Nat) : Z0 :=
  cfg [] (A++rep P (2*n-1)++rep U m)

theorem initial_prefix (R : List Bool) :
    Live parent (cfg [] (A++R)) (cfg [] (Z++R)) := by
  exact ⟨3,⟨0,[],Z.tail++R⟩,by omega,rfl,⟨rfl,stack_blank 1,stack_refl _⟩⟩

theorem init_tail (L T : List Bool) :
    run0 parent 14 (cfg L (P++[false,false,false]++T)) =
      some (cfg (Z++L) T) := by rfl

theorem init_blank (L : List Bool) :
    run0 parent 14 (cfg L P) = some (cfg (Z++L) [false]) := by rfl

theorem addU (p : Nat) (T : List Bool) :
    false::(rep X p++P++T) = rep U (p+1)++T := by
  rw [List.append_assoc, rotateX]
  change rep U p ++ (U ++ T) = rep U (p+1) ++ T
  rw [← List.append_assoc,rep_snoc]
  rfl

theorem init (n m : Nat) (hn : 0<n) :
    Live parent (outer n m) (counter (false::ones n) 0 (m != 0) (m-1)) := by
  have he : Z++rep P (2*n-1) = rep Z n++P := by
    calc
      _ = rep P (2+(2*n-1)) := by rw [rep_add]; rfl
      _ = rep P (2*n+1) := by rw [show 2+(2*n-1)=2*n+1 by omega]
      _ = rep Z n++P := by rw [rep_add,← doubleP]; rfl
  have h := initial_prefix (rep P (2*n-1)++rep U m)
  have h' : Live parent (outer n m) (cfg [] (rep Z n++(P++rep U m))) := by
    rw [← List.append_assoc,← he,List.append_assoc]
    simpa only [outer,List.append_assoc] using h
  have g := pushAll n [] (P++rep U m)
  simp only [List.append_nil] at g
  have hg := live_trans parent h' (live_exact parent (by omega) g)
  cases m with
  | zero =>
    simp only [rep,List.append_nil] at hg
    have j := init_blank (rep O n)
    simpa [counter,data,enc,enc_one,rep,List.append_assoc] using
      live_trans parent hg (live_exact parent (by omega) j)
  | succ m =>
    have j := init_tail (rep O n) (true::rep U m)
    have hg' : Live parent (outer n (m+1))
        (cfg (rep O n) (P++[false,false,false]++true::rep U m)) := by
      exact hg
    simpa [counter,data,enc,enc_one,rep,List.append_assoc] using
      live_trans parent hg' (live_exact parent (by omega) j)

theorem phase1 (bs : List Bool) (p q : Nat) (hb : 0<val bs) :
    ∃ cs, cs.length=bs.length ∧ val cs+1=val bs ∧
      Live parent (counter bs p true q) (counter cs p false q) := by
  have h := prepare1 (enc bs) p (rep U q)
  obtain ⟨cs,hl,hv,g⟩ := left_dec bs (rep X p++rep U q) hb
  rw [rotateX] at g
  exact ⟨cs,hl,hv,live_prefix parent h g⟩

theorem phase0 (bs : List Bool) (p q : Nat) (hb : 0<val bs) :
    ∃ cs, cs.length=bs.length ∧ val cs+1=val bs ∧
      Live parent (counter bs p false (q+1)) (counter cs (p+1) true q) := by
  have h := prepare0 (enc bs) p (rep U q)
  obtain ⟨cs,hl,hv,g⟩ := left_dec bs (rep X p++P++true::rep U q) hb
  rw [addU] at g
  exact ⟨cs,hl,hv,live_prefix parent h g⟩

theorem blank_prep (L : List Bool) (p : Nat) :
    Live parent (cfg L (rep U p++[false])) (cfg L (true::(rep X p++P))) :=
  live_source parent (live_exact parent (by omega) (prepareBlank L p)) (padR L (rep U p) 1)

theorem phaseBlank (bs : List Bool) (p : Nat) (hb : 0<val bs) :
    ∃ cs, cs.length=bs.length ∧ val cs+1=val bs ∧
      Live parent (counter bs p false 0) (counter cs (p+1) false 0) := by
  have h := blank_prep (enc bs) p
  obtain ⟨cs,hl,hv,g⟩ := left_dec bs (rep X p++P) hb
  have he := addU p []
  simp only [List.append_nil] at he
  rw [he] at g
  exact ⟨cs,hl,hv,live_target parent (live_trans parent h g) (padR (enc cs) (rep U (p+1)) 1)⟩

theorem finish1 (w p : Nat) :
    Live parent (counter (zeros (w+1)) p true 0) (outer (w+1) p) := by
  have h := prepare1 (rep Z (w+1)) p []
  have g := left_exit w (rep X p)
  simp only [List.append_nil] at h
  have hg := join0 h g
  have he := rotateX p []
  simp only [List.append_nil] at he
  rw [he] at hg
  have hm : 2*(w+1)-1=2*w+1 := by omega
  have hh : Live parent (counter (zeros (w+1)) p true 0)
      (cfg [] ((A++rep P (2*(w+1)-1)++rep U p)++[false])) := by
    exact live_exact parent (n:=10*p+6*(w+1)) (by omega)
      (by simpa only [counter,data,enc_zero,rep,hm,List.append_assoc] using hg)
  exact live_target parent hh (z_symm (padR [] (A++rep P (2*(w+1)-1)++rep U p) 1))

theorem finishBlank (w p : Nat) :
    Live parent (counter (zeros (w+1)) p false 0) (outer (w+1) (p+1)) := by
  have h := blank_prep (rep Z (w+1)) p
  have g := left_exit w (rep X p++P)
  have he := addU p []
  simp only [List.append_nil] at he
  rw [he] at g
  have hm : 2*(w+1)-1=2*w+1 := by omega
  simpa only [counter,data,enc_zero,rep,outer,hm] using live_trans parent h (live_exact parent (by omega) g)

/-- Counter-value budget and right conversion guard. The two half-sweeps
consume two countdowns per outstanding input token, except the final
marker, which may coincide with the zero exit. -/
def Good (bs : List Bool) (p : Nat) (v : Bool) (q : Nat) : Prop :=
  2 ≤ bs.length ∧ (if v then 2*q ≤ val bs else 2*q ≤ val bs+1) ∧
    p+val bs+2 ≤ 2^bs.length

theorem good_init (n m : Nat) (hn : 0<n) (hm : m≤2^n) :
    Good (false::ones n) 0 (m != 0) (m-1) := by
  have hv := val_ones n
  unfold Good
  simp only [List.length_cons,len_ones,val,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.pow_succ]
  constructor
  · omega
  constructor
  · cases m with
    | zero => simp
    | succ m => simp; omega
  · omega

theorem advance (bs : List Bool) (p : Nat) (v : Bool) (q : Nat) (h : Good bs p v q) :
    ∃ cs p' v' q', Good cs p' v' q' ∧ Live parent (counter bs p v q) (counter cs p' v' q') := by
  obtain ⟨hn,hguard,hbudget⟩ := h
  by_cases hb : 0<val bs
  · cases v with
    | true =>
      obtain ⟨cs,hl,hv,g⟩ := phase1 bs p q hb
      refine ⟨cs,p,false,q,?_,g⟩
      unfold Good
      rw [hl]
      simp only [Bool.false_eq_true,ite_true,ite_false] at hguard ⊢
      omega
    | false =>
      cases q with
      | zero =>
        obtain ⟨cs,hl,hv,g⟩ := phaseBlank bs p hb
        refine ⟨cs,p+1,false,0,?_,g⟩
        unfold Good
        rw [hl]
        simp only [Bool.false_eq_true,ite_false,Nat.mul_zero] at hguard ⊢
        omega
      | succ q =>
        obtain ⟨cs,hl,hv,g⟩ := phase0 bs p q hb
        refine ⟨cs,p+1,true,q,?_,g⟩
        unfold Good
        rw [hl]
        simp only [Bool.false_eq_true,ite_true,ite_false] at hguard ⊢
        omega
  · have hv : val bs = 0 := by omega
    have hq : q=0 := by cases v <;> simp only [Bool.false_eq_true,ite_true,ite_false,hv] at hguard <;> omega
    have he := val_zero bs hv
    let w := bs.length-1
    have hw : w+1=bs.length := by dsimp [w]; omega
    have hz : bs = zeros (w+1) := by rw [hw]; exact he
    have hn' : 0 < w+1 := by omega
    have hp : p+2≤2^(w+1) := by rw [hw]; omega
    cases v with
    | true =>
      refine ⟨false::ones (w+1),0,(p != 0),p-1,good_init _ _ hn' (by omega),?_⟩
      rw [hq,hz]
      exact live_trans parent (finish1 w p) (init _ _ hn')
    | false =>
      refine ⟨false::ones (w+1),0,((p+1) != 0),(p+1)-1,good_init _ _ hn' (by omega),?_⟩
      rw [hq,hz]
      exact live_trans parent (finishBlank w p) (init _ _ hn')

def Inv (z : Z0) : Prop :=
  ∃ bs p v q, Good bs p v q ∧ ZEq z (counter bs p v q)



theorem section_progress (z : Z0) (h : Inv z) :
    ∃ k z', 0<k ∧ run0 parent k z = some z' ∧ Inv z' := by
  obtain ⟨bs,p,v,q,hg,he⟩ := h
  obtain ⟨cs,p',v',q',hg',g⟩ := advance bs p v q hg
  obtain ⟨k,z',hk,hr,hz⟩ := live_source parent g (z_symm he)
  exact ⟨k,z',hk,hr,cs,p',v',q',hg',hz⟩

theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m := by
  have g : Live parent (cfg [] (A++P++[false])) (counter (false::ones 1) 0 false 0) := by
    have h := init 1 0 (by omega)
    exact live_source parent h (padR [] (A++P) 1)
  obtain ⟨k,z,hk,hr,he⟩ := g
  apply BB6.Agent10F02Correlated.never_of_section parent Inv (31+k) z
    (join0 entry hr) ?_ section_progress m hm
  exact ⟨false::ones 1,0,false,0,good_init 1 0 (by omega) (by omega),he⟩

theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms advance
#print axioms never
#print axioms cover

end BB6.Agent10F22P131Sweep
