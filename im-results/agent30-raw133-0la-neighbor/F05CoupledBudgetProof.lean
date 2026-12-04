import F05BinaryGrowthProof
namespace BB6.Agent10F05CoupledBudget
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0

def p22 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,true,1⟩, some ⟨true,false,4⟩, some ⟨false,true,0⟩, some ⟨false,false,0⟩, some ⟨false,true,2⟩, some ⟨true,false,4⟩, some ⟨false,false,5⟩])

def X : List Bool := [false,false,true]
def Y : List Bool := [false,true,true]
def T : List Bool := [false,true,false]
def U : List Bool := [false,false,true,false]
def V : List Bool := [false,false,true,true]
def Z : List Bool := [false,false,false,true]

def pair (b : Bool) : List Bool := X ++ if b then Y else X
def enc : List Bool → List Bool
  | [] => []
  | b::bs => pair b ++ enc bs

def val : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0) + 2 * val bs

def data (u : Nat) (v : Bool) (z : Nat) : List Bool :=
  rep U u ++ (if v then V else []) ++ rep Z z

def cfg (bs : List Bool) (u : Nat) (v : Bool) (z : Nat) : Z0 :=
  ⟨0,false::enc bs,data u v z⟩

theorem rotateUZ (n : Nat) (S : List Bool) :
    rep Z n ++ false::S = false::(rep U n ++ S) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep,List.append_assoc]
    rw [ih]
    rfl

theorem pushU (n : Nat) (L R : List Bool) :
    run0 p22 (4*n) ⟨0,false::L,rep U n++R⟩ =
      some ⟨0,false::(rep V n++L),R⟩ :=
  transferR p22 V U 4 n (by intros; rfl) L R

theorem popV (n : Nat) (L S : List Bool) :
    run0 p22 (4*n) ⟨5,rep V n++L,false::S⟩ =
      some ⟨5,L,false::(rep U n++S)⟩ := by
  have h := transferL p22 V Z [] 4 n (by intros; rfl) L (false::S)
  simp only [List.nil_append] at h
  rw [rotateUZ] at h
  exact h

theorem prepareZ (bs : List Bool) (u z : Nat) :
    Live p22 (cfg bs u false (z+1)) ⟨5,enc bs,false::data u true z⟩ := by
  have h := pushU u (enc bs) (Z++rep Z z)
  have g : run0 p22 7 ⟨0,false::(rep V u++enc bs),Z++rep Z z⟩ =
      some ⟨5,rep V u++enc bs,false::(V++rep Z z)⟩ := rfl
  have j := popV u (enc bs) (V++rep Z z)
  exact live_exact p22 (n:=4*u+7+4*u) (by omega) (by
    simpa [cfg,data,rep,List.append_assoc] using join0 (join0 h g) j)

theorem prepareV (bs : List Bool) (u z : Nat) :
    Live p22 (cfg bs u true z) ⟨5,enc bs,false::data (u+1) false z⟩ := by
  have h := pushU u (enc bs) (V++rep Z z)
  have g : run0 p22 9 ⟨0,false::(rep V u++enc bs),V++rep Z z⟩ =
      some ⟨5,rep V u++enc bs,false::(U++rep Z z)⟩ := rfl
  have j := popV u (enc bs) (U++rep Z z)
  exact live_exact p22 (n:=4*u+9+4*u) (by omega) (by
    simpa [cfg,data,rep,List.append_assoc,← List.append_assoc (rep U u) U (rep Z z),rep_snoc U u] using join0 (join0 h g) j)

theorem prepareBlank (bs : List Bool) (u : Nat) :
    Live p22 (cfg bs u false 0) ⟨5,enc bs,false::data (u+1) false 0⟩ := by
  have h := pushU u (enc bs) []
  have g : run0 p22 7 ⟨0,false::(rep V u++enc bs),[]⟩ =
      some ⟨5,rep V u++enc bs,false::X⟩ := rfl
  have j := popV u (enc bs) X
  have hj : Live p22 (cfg bs u false 0) ⟨5,enc bs,false::(rep U u++X)⟩ :=
    live_exact p22 (n:=4*u+7+4*u) (by omega) (by simpa [cfg,data,rep] using join0 (join0 h g) j)
  apply live_target p22 hj
  refine ⟨rfl,stack_refl _,?_⟩
  have e : false::data (u+1) false 0 = (false::(rep U u++X))++[false] := by
    simp only [data,rep,List.nil_append,List.append_nil,Bool.false_eq_true,if_false]
    rw [← rep_snoc U u]
    simp [U,X,List.append_assoc]
  rw [e]
  exact stack_pad _ 1

/-- Decrement a nonzero binary word. The F scan pops a zero pair,
and the exact A0 return restores that pair with a one digit. -/
theorem left_dec (bs : List Bool) (S : List Bool) (hb : 0 < val bs) :
    ∃ cs, cs.length = bs.length ∧ val cs+1 = val bs ∧
      Live p22 ⟨5,enc bs,false::S⟩ ⟨0,false::enc cs,S⟩ := by
  induction bs generalizing S with
  | nil => simp [val] at hb
  | cons b bs ih =>
    cases b with
    | true =>
      refine ⟨false::bs,rfl,?_,?_⟩
      · simp [val]; omega
      · exact live_exact p22 (n:=9) (by omega) (by rfl)
    | false =>
      have h : run0 p22 6 ⟨5,enc (false::bs),false::S⟩ =
          some ⟨5,enc bs,false::(T++T++S)⟩ := rfl
      have hb' : 0 < val bs := by simp [val] at hb; omega
      obtain ⟨cs,hl,hv,g⟩ := ih (T++T++S) hb'
      have j : run0 p22 6 ⟨0,false::enc cs,T++T++S⟩ =
          some ⟨0,false::enc (true::cs),S⟩ := rfl
      refine ⟨true::cs,by simp [hl],?_,live_prefix p22 h (live_trans p22 g (live_exact p22 (by omega) j))⟩
      simp [val]
      omega

/-- The all-zero left counter reaches the blank boundary and restores
all pairs with one digits, leaving one extra T delimiter on the right. -/
theorem left_reset (n : Nat) (S : List Bool) :
    Live p22 ⟨5,enc (zeros n),false::S⟩ ⟨0,false::enc (ones n),T++S⟩ := by
  induction n generalizing S with
  | zero =>
    have h : run0 p22 2 ⟨5,[],false::S⟩ = some ⟨0,[],T++S⟩ := rfl
    exact ⟨2,_,by omega,h,⟨rfl,stack_blank 1,stack_refl _⟩⟩
  | succ n ih =>
    have h : run0 p22 6 ⟨5,enc (zeros (n+1)),false::S⟩ =
        some ⟨5,enc (zeros n),false::(T++T++S)⟩ := rfl
    have g := ih (T++T++S)
    have j : run0 p22 6 ⟨0,false::enc (ones n),T++(T++T++S)⟩ =
        some ⟨0,false::enc (ones (n+1)),T++S⟩ := rfl
    exact live_prefix p22 h (live_trans p22 g (live_exact p22 (by omega) j))

theorem rotateU (u : Nat) :
    false::rep U u = rep Z u++[false] := by
  have h := rotateUZ u []
  simpa using h.symm

/-- The odd T delimiter can be eliminated safely because the counter
has at least one pair. This grows the counter by one digit and turns
all u residual U blocks into Z blocks. -/
theorem wrap (n u : Nat) :
    Live p22 (cfg (zeros (n+1)) u false 0)
      (cfg (true::false::ones n) 0 false u) := by
  have h := prepareBlank (zeros (n+1)) u
  have g := left_reset (n+1) (data (u+1) false 0)
  have j : run0 p22 36
      ⟨0,false::enc (ones (n+1)),T++data (u+1) false 0⟩ =
      some ⟨0,false::enc (true::false::ones n),false::rep U u⟩ := by
    simp only [data,rep,List.nil_append,List.append_nil,Bool.false_eq_true,if_false]
    rfl
  apply live_target p22 (live_trans p22 (live_trans p22 h g) (live_exact p22 (by omega) j))
  refine ⟨rfl,stack_refl _,?_⟩
  rw [rotateU]
  exact stack_symm (stack_pad _ 1)

theorem len_ones (n : Nat) : (ones n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ones,rep] at *; omega

theorem val_ones (n : Nat) : val (ones n)+1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1 + 2 * val (ones n) + 1 = 2^(n+1)
    rw [Nat.pow_succ]
    omega

theorem val_zero (bs : List Bool) (h : val bs = 0) : bs = zeros bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | true => simp [val] at h
    | false =>
      have h' : val bs = 0 := by simp [val] at h; omega
      have he := ih h'
      change false::bs = false::zeros bs.length
      rw [← he]

/-- A coupled budget, not a Cartesian product of stack languages.
Pending right conversion requires 2z+v decrements of the left word.
The second inequality bounds the right length at the next zero wrap. -/
def Good (bs : List Bool) (u : Nat) (v : Bool) (z : Nat) : Prop :=
  0 < bs.length ∧ 2*z + (if v then 1 else 0) ≤ val bs ∧
    u + val bs ≤ 2^bs.length - 2 + z

theorem advance (bs : List Bool) (u : Nat) (v : Bool) (z : Nat)
    (h : Good bs u v z) :
    ∃ cs u' v' z', Good cs u' v' z' ∧ Live p22 (cfg bs u v z) (cfg cs u' v' z') := by
  obtain ⟨hn,hb,hbudget⟩ := h
  cases v with
  | true =>
    have hp : 0 < val bs := by simp at hb; omega
    obtain ⟨cs,hl,hv,g⟩ := left_dec bs (data (u+1) false z) hp
    refine ⟨cs,u+1,false,z,?_,live_trans p22 (prepareV bs u z) g⟩
    unfold Good
    rw [hl]
    simp at hb ⊢
    omega
  | false =>
    cases z with
    | succ z =>
      have hp : 0 < val bs := by simp at hb; omega
      obtain ⟨cs,hl,hv,g⟩ := left_dec bs (data u true z) hp
      refine ⟨cs,u,true,z,?_,live_trans p22 (prepareZ bs u z) g⟩
      unfold Good
      rw [hl]
      simp at hb ⊢
      omega
    | zero =>
      by_cases hp : 0 < val bs
      · obtain ⟨cs,hl,hv,g⟩ := left_dec bs (data (u+1) false 0) hp
        refine ⟨cs,u+1,false,0,?_,live_trans p22 (prepareBlank bs u) g⟩
        unfold Good
        rw [hl]
        simp at hbudget ⊢
        omega
      · have hv : val bs = 0 := by omega
        have he := val_zero bs hv
        let n := bs.length-1
        have hl : bs.length = n+1 := by dsimp [n]; omega
        have hz : bs = zeros (n+1) := by rw [he,← hl]
        refine ⟨true::false::ones n,0,false,u,?_,?_⟩
        · unfold Good
          have hval : val (true::false::ones n) = 1+4*val (ones n) := by simp [val]; omega
          have hv1 := val_ones n
          rw [hl,Nat.pow_succ,hv] at hbudget
          simp only [Nat.add_zero] at hbudget
          simp only [List.length_cons,len_ones,hval,Bool.false_eq_true,if_false]
          rw [show n+1+1 = n+1+1 by rfl,Nat.pow_succ,Nat.pow_succ]
          omega
        · rw [hz]
          exact wrap n u

def Inv (w : Z0) : Prop :=
  ∃ bs u v z, Good bs u v z ∧ ZEq w (cfg bs u v z)

theorem entry : run0 p22 52 ⟨0,[],[]⟩ = some (cfg [false,true] 0 false 0) := by decide +kernel

theorem p22_cover (B : Nat) : Cover (WeightedBound B) p22 := by
  apply Cover.leaf
  intro m hm
  apply weighted_never B m
  apply BB6.Agent10F02Correlated.never_of_section p22 Inv 52 _ entry _ _ m hm
  · exact ⟨[false,true],0,false,0,by unfold Good; decide,z_refl _⟩
  · intro w hw
    obtain ⟨bs,u,v,z,hg,he⟩ := hw
    obtain ⟨cs,u',v',z',hg',g⟩ := advance bs u v z hg
    obtain ⟨k,w',hk,hr,hz'⟩ := live_source p22 g (z_symm he)
    exact ⟨k,w',hk,hr,cs,u',v',z',hg',hz'⟩

#print axioms advance
#print axioms p22_cover
end BB6.Agent10F05CoupledBudget
