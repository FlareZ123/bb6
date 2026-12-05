import BinaryGrowthCore
import F02CorrelatedProof
namespace BB6.Agent10F20Growth
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0

def parent : PartialMachine := forgetHaltRows (literal [
  some ⟨true,true,1⟩, some ⟨false,false,5⟩,
  some ⟨true,true,2⟩, some ⟨false,true,4⟩,
  some ⟨false,true,3⟩, some ⟨false,true,0⟩,
  some ⟨true,false,4⟩, some ⟨true,true,2⟩,
  some ⟨false,false,0⟩, none,
  some ⟨true,false,0⟩, some ⟨true,true,2⟩])

def P : List Bool := [true,false]
def Q : List Bool := [false,true]
def W : List Bool := [false,true,true,true]
def rhs (k m : Nat) : List Bool := rep P k++false::ones m
def cfg (L : List Bool) (k m : Nat) : Z0 := ⟨0,false::L,rhs k m⟩
def ret (L : List Bool) (k m : Nat) : Z0 := ⟨5,L,false::rhs k m⟩

def rawRet (L : List Bool) (k m : Nat) : Z0 := ⟨5,L,false::(rep P k++ones m)⟩

/-- Left stack is parsed into 1 and 01 blocks, remembering both counts. -/
inductive GoodL : Nat → Nat → List Bool → Prop
  | nil : GoodL 0 0 []
  | one {p s L} : GoodL p s L → GoodL p (s+1) (true::L)
  | pair {p s L} : GoodL p s L → GoodL (p+1) s (false::true::L)

theorem goodW (i : Nat) : GoodL i (2*i) (rep W i) := by
  induction i with
  | zero => exact .nil
  | succ i ih =>
    rw [show 2*(i+1)=2*i+1+1 by omega]
    exact .pair (.one (.one ih))

theorem goodQ (k p s : Nat) (L : List Bool) (h : GoodL p s L) :
    GoodL (p+k) s (rep Q k++L) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show p+(k+1)=p+k+1 by omega]
    exact .pair ih

theorem push (L R : List Bool) :
    run0 parent 6 ⟨0,false::L,P++P++R⟩ = some ⟨0,false::(W++L),R⟩ := by rfl

theorem scan (k : Nat) (L R : List Bool) :
    run0 parent (2*k) ⟨2,false::L,rep P k++R⟩ =
      some ⟨2,false::(rep P k++L),R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h1 : run0 parent 2 ⟨2,false::L,P++rep P k++R⟩ =
        some ⟨2,false::(P++L),rep P k++R⟩ := by rfl
    have hh := join0 h1 (ih (P++L))
    rw [show 2+2*k=2*(k+1) by omega] at hh
    simpa only [rep,List.append_assoc,← List.append_assoc (rep P k) P L,rep_snoc P k] using hh

theorem sweep (k : Nat) (L R : List Bool) :
    run0 parent (2*k) ⟨0,rep P k++L,R⟩ =
      some ⟨0,L,rep P k++R⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h1 : run0 parent 2 ⟨0,P++rep P k++L,R⟩ =
        some ⟨0,rep P k++L,P++R⟩ := by rfl
    have hh := join0 h1 (ih (P++R))
    rw [show 2+2*k=2*(k+1) by omega] at hh
    simpa only [rep,List.append_assoc,← List.append_assoc (rep P k) P R,rep_snoc P k] using hh

theorem popOne (L : List Bool) (k m : Nat) :
    Live parent (ret (true::L) k m) (ret L k (m+1)) := by
  have h1 : run0 parent 1 (ret (true::L) k m) =
      some ⟨2,false::true::L,rhs k m⟩ := by rfl
  have h2 := scan k (true::L) (false::ones m)
  have h3 : run0 parent 3 ⟨2,false::(rep P k++true::L),false::ones m⟩ =
      some ⟨0,rep P k++true::L,false::ones (m+1)⟩ := by rfl
  have h4 := sweep k (true::L) (false::ones (m+1))
  have h5 : run0 parent 1 ⟨0,true::L,rhs k (m+1)⟩ = some (ret L k (m+1)) := by rfl
  exact live_exact _ (by omega) (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5)

theorem popPair (L : List Bool) (k m : Nat) :
    run0 parent 2 (ret (false::true::L) k m) = some (ret L (k+1) m) := by rfl

theorem popEnd (k m : Nat) :
    run0 parent 1 (ret [] k m) = some ⟨0,[],rhs (k+1) m⟩ := by rfl

theorem returnAll (p s : Nat) (L : List Bool) (hL : GoodL p s L) (k m : Nat) :
    Live parent (ret L k m) (cfg [] (k+p+1) (m+s)) := by
  induction hL generalizing k m with
  | nil =>
    apply live_target _ (live_exact _ (by decide : 0<1) (popEnd k m))
    exact ⟨rfl,stack_blank 1,stack_refl _⟩
  | @one p s L h ih =>
    have hr := live_trans _ (popOne L k m) (ih k (m+1))
    rw [show m+1+s=m+(s+1) by omega] at hr
    exact hr
  | @pair p s L h ih =>
    have hr := live_prefix _ (popPair L k m) (ih (k+1) m)
    rw [show k+1+p+1=k+(p+1)+1 by omega] at hr
    exact hr

theorem rawPair (L : List Bool) (k m : Nat) :
    run0 parent 2 (rawRet (false::true::L) k m) = some (rawRet L (k+1) m) := by rfl

theorem rawToA (L : List Bool) (k : Nat) :
    Live parent (rawRet (true::L) k 2) ⟨0,false::(rep Q (k+2)++L),[]⟩ := by
  have h1 : run0 parent 1 (rawRet (true::L) k 2) =
      some ⟨2,false::true::L,rep P k++ones 2⟩ := by rfl
  have h2 := scan k (true::L) (ones 2)
  have h3 : run0 parent 3 ⟨2,false::(rep P k++true::L),ones 2⟩ =
      some ⟨0,false::false::true::false::(rep P k++true::L),[]⟩ := by rfl
  have rot : false::(rep P k++true::L) = rep Q (k+1)++L := by
    simpa only [Q,P,List.singleton_append,List.cons_append,List.nil_append,List.append_assoc] using
      rotateBlocks [false] [true] k L
  have hh := join0 (join0 h1 h2) h3
  change run0 parent (1+2*k+3) (rawRet (true::L) k 2) =
      some ⟨0,false::false::true::(false::(rep P k++true::L)),[]⟩ at hh
  rw [rot] at hh
  exact live_exact _ (by omega) hh

theorem rawOne (L : List Bool) (k m : Nat) :
    Live parent (rawRet (true::L) k (m+3)) (rawRet (rep Q (k+2)++L) 0 m) := by
  have h1 : run0 parent 1 (rawRet (true::L) k (m+3)) =
      some ⟨2,false::true::L,rep P k++ones (m+3)⟩ := by rfl
  have h2 := scan k (true::L) (ones (m+3))
  have h3 : run0 parent 4 ⟨2,false::(rep P k++true::L),ones (m+3)⟩ =
      some ⟨5,false::true::false::(rep P k++true::L),false::ones m⟩ := by rfl
  have rot : false::(rep P k++true::L) = rep Q (k+1)++L := by
    simpa only [Q,P,List.singleton_append,List.cons_append,List.nil_append,List.append_assoc] using
      rotateBlocks [false] [true] k L
  have hh := join0 (join0 h1 h2) h3
  change run0 parent (1+2*k+4) (rawRet (true::L) k (m+3)) =
      some ⟨5,false::true::(false::(rep P k++true::L)),false::ones m⟩ at hh
  rw [rot] at hh
  exact live_exact _ (by omega) hh

/-- Three phases. The raw unary tail may not outlast the remaining
singletons; the separated tail and the left singleton count have a
shared budget. These inequalities exclude the E1 query. -/
def Inv (z : Z0) : Prop :=
  (∃ i k m, ZEq z (cfg (rep W i) k m) ∧ m ≤ 4*i+2*k+2) ∨
  (∃ p s L k m, GoodL p s L ∧ ZEq z (ret L k m) ∧ m+s ≤ 2*(k+p)+4) ∨
  (∃ p s L k m, GoodL p s L ∧ ZEq z (rawRet L k m) ∧ m ≤ 3*s+1 ∧ s ≤ 2*(k+p)+2)

theorem liveInv (z w v : Z0) (he : ZEq z w) (hl : Live parent w v) (hv : Inv v) :
    ∃ n z', 0<n ∧ run0 parent n z = some z' ∧ Inv z' := by
  obtain ⟨n,z',hn,hr,hz'⟩ := live_source _ hl (z_symm he)
  refine ⟨n,z',hn,hr,?_⟩
  rcases hv with ⟨i,k,m,he',hb⟩|⟨p,s,L,k,m,hL,he',hb⟩|⟨p,s,L,k,m,hL,he',hb,hb'⟩
  · exact Or.inl ⟨i,k,m,z_trans hz' he',hb⟩
  · exact Or.inr (Or.inl ⟨p,s,L,k,m,hL,z_trans hz' he',hb⟩)
  · exact Or.inr (Or.inr ⟨p,s,L,k,m,hL,z_trans hz' he',hb,hb'⟩)

theorem progressA (i k m : Nat) (hb : m ≤ 4*i+2*k+2) :
    ∃ v, Live parent (cfg (rep W i) k m) v ∧ Inv v := by
  have hL := goodW i
  cases k with
  | zero =>
    cases m with
    | zero =>
      refine ⟨ret (true::rep W i) 0 1,live_exact _ (by decide : 0<6) (by rfl),?_⟩
      exact Or.inr (Or.inl ⟨i,2*i+1,_,0,1,.one hL,z_refl _,by omega⟩)
    | succ m =>
      cases m with
      | zero =>
        refine ⟨ret (true::false::true::true::rep W i) 0 1,live_exact _ (by decide : 0<9) (by rfl),?_⟩
        exact Or.inr (Or.inl ⟨i+1,2*i+1+1,_,0,1,.one (.pair (.one hL)),z_refl _,by omega⟩)
      | succ m =>
        refine ⟨rawRet (false::true::true::rep W i) 0 m,live_exact _ (by decide : 0<4) (by rfl),?_⟩
        exact Or.inr (Or.inr ⟨i+1,2*i+1,_,0,m,.pair (.one hL),z_refl _,by omega,by omega⟩)
  | succ k =>
    cases k with
    | zero =>
      cases m with
      | zero =>
        refine ⟨ret (true::true::rep W i) 0 1,live_exact _ (by decide : 0<9) (by rfl),?_⟩
        exact Or.inr (Or.inl ⟨i,2*i+1+1,_,0,1,.one (.one hL),z_refl _,by omega⟩)
      | succ m =>
        cases m with
        | zero =>
          refine ⟨ret (W++rep W i) 0 1,live_exact _ (by decide : 0<11) (by rfl),?_⟩
          exact Or.inr (Or.inl ⟨i+1,2*i+1+1,_,0,1,.pair (.one (.one hL)),z_refl _,by omega⟩)
        | succ m =>
          cases m with
          | zero =>
            refine ⟨ret (true::false::true::false::true::true::true::rep W i) 0 1,live_exact _ (by decide : 0<14) (by rfl),?_⟩
            exact Or.inr (Or.inl ⟨i+1+1,2*i+1+1+1,_,0,1,.one (.pair (.pair (.one (.one hL)))),z_refl _,by omega⟩)
          | succ m =>
            refine ⟨rawRet (false::true::false::true::true::true::rep W i) 0 m,live_exact _ (by decide : 0<9) (by rfl),?_⟩
            exact Or.inr (Or.inr ⟨i+1+1,2*i+1+1,_,0,m,.pair (.pair (.one (.one hL))),z_refl _,by omega,by omega⟩)
    | succ k =>
      have h : run0 parent 6 (cfg (rep W i) (k+2) m) = some (cfg (rep W (i+1)) k m) := by
        simpa only [cfg,rhs,rep,List.append_assoc] using push (rep W i) (rhs k m)
      exact ⟨_,live_exact _ (by decide : 0<6) h,Or.inl ⟨i+1,k,m,z_refl _,by omega⟩⟩

theorem progressRaw (p s : Nat) (L : List Bool) (k m : Nat) (hL : GoodL p s L)
    (hb : m ≤ 3*s+1) (hs : s ≤ 2*(k+p)+2) :
    ∃ v, Live parent (rawRet L k m) v ∧ Inv v := by
  cases m with
  | zero =>
    have he : ZEq (ret L k 0) (rawRet L k 0) := by
      refine ⟨rfl,stack_refl _,?_⟩
      change StackEq (false::(rep P k++[false])) (false::(rep P k++[]))
      rw [List.append_nil]
      exact stack_cons false (stack_symm (stack_pad _ 1))
    exact ⟨_,live_source _ (returnAll p s L hL k 0) he,Or.inl ⟨0,k+p+1,s,by simp only [Nat.zero_add,rep]; exact z_refl _,by omega⟩⟩
  | succ m =>
    cases m with
    | zero =>
      have he : ZEq (ret L (k+1) 0) (rawRet L k 1) := by
        refine ⟨rfl,stack_refl _,?_⟩
        change StackEq (false::(rep P (k+1)++[false])) (false::(rep P k++[true]))
        have hh : rep P (k+1)++[false] = (rep P k++[true])++[false,false] := by
          change (P++rep P k)++[false] = _
          rw [← rep_snoc P k]
          simp [P,List.append_assoc]
        rw [hh]
        exact stack_cons false (stack_symm (stack_pad _ 2))
      exact ⟨_,live_source _ (returnAll p s L hL (k+1) 0) he,Or.inl ⟨0,k+1+p+1,s,by simp only [Nat.zero_add,rep]; exact z_refl _,by omega⟩⟩
    | succ m =>
      cases hL with
      | nil => omega
      | @pair p s L h =>
        exact ⟨_,live_exact _ (by decide : 0<2) (rawPair L k (m+2)),
          Or.inr (Or.inr ⟨p,s,L,k+1,m+2,h,z_refl _,by omega,by omega⟩)⟩
      | @one p s L h =>
        cases m with
        | zero =>
          have h1 := rawToA L k
          have h2 : run0 parent 6 ⟨0,false::(rep Q (k+2)++L),[]⟩ =
              some (ret (true::(rep Q (k+2)++L)) 0 1) := by rfl
          exact ⟨_,live_trans _ h1 (live_exact _ (by decide : 0<6) h2),
            Or.inr (Or.inl ⟨p+(k+2),s+1,_,0,1,.one (goodQ (k+2) p s L h),z_refl _,by omega⟩)⟩
        | succ m =>
          exact ⟨_,rawOne L k m,
            Or.inr (Or.inr ⟨p+(k+2),s,_,0,m,goodQ (k+2) p s L h,z_refl _,by omega,by omega⟩)⟩

theorem progress (z : Z0) (hz : Inv z) :
    ∃ n z', 0<n ∧ run0 parent n z = some z' ∧ Inv z' := by
  rcases hz with ⟨i,k,m,he,hb⟩|⟨p,s,L,k,m,hL,he,hb⟩|⟨p,s,L,k,m,hL,he,hb,hs⟩
  · obtain ⟨v,hl,hv⟩ := progressA i k m hb
    exact liveInv z _ v he hl hv
  · exact liveInv z _ _ he (returnAll p s L hL k m) (Or.inl ⟨0,k+p+1,m+s,z_refl _,by omega⟩)
  · obtain ⟨v,hl,hv⟩ := progressRaw p s L k m hL hb hs
    exact liveInv z _ v he hl hv

theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  apply weighted_never B m
  apply BB6.Agent10F02Correlated.never_of_section parent Inv 0 ⟨0,[],[]⟩ rfl _ progress m hm
  exact Or.inl ⟨0,0,0,⟨rfl,stack_blank 1,stack_blank 1⟩,by omega⟩
#print axioms cover
end BB6.Agent10F20Growth
