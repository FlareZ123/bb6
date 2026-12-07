import F09CounterCore

namespace BB6.Agent10F15OnesGrowth
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
open BB6.Agent10F09Counter (A cfg)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def parent : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩,some ⟨false,false,5⟩,some ⟨true,true,2⟩,none,some ⟨false,true,3⟩,some ⟨true,true,0⟩,some ⟨true,false,4⟩,some ⟨false,true,4⟩,some ⟨false,false,0⟩,some ⟨true,true,4⟩,some ⟨false,false,2⟩,some ⟨true,false,3⟩])
def E := cfg 4
def H : List Bool := [false,false,true,false,false,false]
def G : List Bool := [true,false,false]
def K : List Bool := [false,false,true,true,true,true,true]
def J : List Bool := [true,true,false,false]
def M : List Bool := [true,false]

def tail (p : Bool) : List Bool := if p then [false,true] else []
def outer (n : Nat) (p : Bool) : Z0 := A [] (G++ones (n+4)++tail p)
def inner (m k : Nat) : Z0 := A (ones (m+5)) (H++ones k)

theorem short (R : List Bool) :
    run0 parent 5 (A [] (G++R)) = some ⟨0,[],(H++R).tail⟩ := by rfl
theorem enter (L R : List Bool) :
    run0 parent 7 (A L (H++true::R)) = some (E (K++L) R) := by rfl
theorem escan (L R : List Bool) :
    run0 parent 1 (E L (true::R)) = some (E (true::L) R) := by rfl
theorem escanRep (k : Nat) (L R : List Bool) :
    run0 parent k (E L (ones k++R)) = some (E (ones k++L) R) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h1 := escan L (ones k++R)
    have h2 := ih (true::L)
    have hh := join0 h1 h2
    rw [show 1+k=k+1 by omega,ones_snoc] at hh
    exact hh
theorem eturn0 (L : List Bool) :
    run0 parent 1 (E (true::L) []) = some (A L M) := by rfl
theorem eturn1 (L : List Bool) :
    run0 parent 1 (E (true::L) [false,true]) = some (A L (M++[true])) := by rfl
theorem transfer (L R : List Bool) :
    run0 parent 13 (A (true::true::true::L) (M++R)) =
      some (A (true::true::L) (M++true::R)) := by rfl
theorem transferRep (k : Nat) (L R : List Bool) :
    run0 parent (13*k) (A (ones (k+2)++L) (M++R)) =
      some (A (true::true::L) (M++ones k++R)) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h1 := transfer (ones k++L) R
    have h2 := ih (true::R)
    have h1' : run0 parent 13 (A (ones (k+1+2)++L) (M++R)) =
        some (A (ones (k+2)++L) (M++true::R)) := by
      exact h1
    have hh := join0 h1' h2
    rw [show 13+13*k=13*(k+1) by omega] at hh
    simp only [List.append_assoc] at hh ⊢
    rw [ones_snoc] at hh
    exact hh
theorem ret (L R : List Bool) :
    run0 parent 10 (A (J++L) (M++R)) = some (A L (H++R)) := by rfl

theorem recur (L : List Bool) (k : Nat) (p : Bool) :
    Live parent (A L (H++ones (k+4)++tail p))
      (A (ones 5++L) (H++ones (k+p.toNat))) := by
  have h1 := enter L (ones (k+3)++tail p)
  have h2 := escanRep (k+3) (K++L) (tail p)
  have h3 : run0 parent 1 (E (ones (k+3)++K++L) (tail p)) =
      some (A (ones (k+2)++K++L) (M++ones p.toNat)) := by
    cases p
    · exact eturn0 (ones (k+2)++K++L)
    · exact eturn1 (ones (k+2)++K++L)
  have h4 := transferRep k (K++L) (ones p.toNat)
  have h5 := ret (ones 5++L) (ones k++ones p.toNat)
  simp only [List.append_assoc] at h1 h2 h3 h4 h5
  have hh := join0 (join0 (join0 h1 h2) h3) h4
  have h5' : run0 parent 10 (A (true::true::(K++L)) (M++(ones k++ones p.toNat))) =
      some (A (ones 5++L) (H++(ones k++ones p.toNat))) := h5
  have h := join0 hh h5'
  rw [← ones_add] at h
  exact live_exact _ (by omega) h

theorem base0 (L : List Bool) :
    run0 parent 8 (A L H) = some (A (ones 4++L) (M++[true])) := by rfl
theorem base1 (L : List Bool) :
    run0 parent 33 (A L (H++ones 1)) =
      some (A (ones 5++L) (M++[true,false,true])) := by rfl
theorem base2 (L : List Bool) :
    run0 parent 14 (A L (H++ones 2)) =
      some (A (ones 4++L) (M++[true,false,false])) := by rfl
theorem base3 (L : List Bool) :
    run0 parent 14 (A L (H++ones 3)) =
      some (A (ones 4++L) (M++[true,true,false,false])) := by rfl
theorem endRun (R : List Bool) :
    run0 parent 5 (A [true,true] (M++R)) = some (A [false] (G++R)) := by rfl
theorem endLive (R : List Bool) :
    Live parent (A [true,true] (M++R)) (A [] (G++R)) := by
  exact ⟨5,_,by omega,endRun R,⟨rfl,stack_symm (stack_pad [true] 1),stack_refl _⟩⟩
theorem finalTransfer (m : Nat) (R : List Bool) :
    Live parent (A (ones (m+2)) (M++R)) (A [] (G++ones m++R)) := by
  have h := transferRep m [] R
  rw [List.append_nil] at h
  simp only [List.append_assoc] at h
  exact live_prefix _ h (endLive (ones m++R))

theorem outerStep (n : Nat) (p : Bool) :
    Live parent (outer n p) (inner 0 (n+p.toNat)) := by
  have h1 := short (ones (n+4)++tail p)
  have h2 := recur [] n p
  simp only [List.append_assoc,List.append_nil] at h1 h2
  have he : ZEq (A [] (H++(ones (n+4)++tail p))) ⟨0,[],(H++(ones (n+4)++tail p)).tail⟩ :=
    ⟨rfl,stack_symm (stack_blank 1),stack_refl _⟩
  exact live_prefix _ h1 (live_source _ h2 he)

theorem innerStep (m k : Nat) :
    Live parent (inner m (k+4)) (inner (m+5) k) := by
  have h := recur (ones (m+5)) k false
  simp only [tail,Bool.false_eq_true,if_false,List.append_nil,Bool.toNat_false,Nat.add_zero,← ones_add] at h
  rw [show 5+(m+5)=(m+5)+5 by omega] at h
  exact h

theorem baseStep (m : Nat) (k : Fin 4) :
    ∃ n p, Live parent (inner m k.val) (outer n p) := by
  have hk : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases hk with rfl|rfl|rfl|rfl
  · have h1 := base0 (ones (m+5))
    have h2 := finalTransfer (m+7) [true]
    rw [← ones_add,show 4+(m+5)=m+7+2 by omega] at h1
    have h := live_prefix _ h1 h2
    refine ⟨m+4,false,?_⟩
    have he : G++ones (m+7)++[true] = G++ones (m+4+4) := by
      rw [List.append_assoc,show [true]=ones 1 by rfl,← ones_add,show m+7+1=m+4+4 by omega]
    rw [he] at h
    simpa only [inner,outer,tail,Bool.false_eq_true,if_false,List.append_nil,ones,rep] using h
  · have h1 := base1 (ones (m+5))
    have h2 := finalTransfer (m+8) [true,false,true]
    rw [← ones_add,show 5+(m+5)=m+8+2 by omega] at h1
    have h := live_prefix _ h1 h2
    refine ⟨m+5,true,?_⟩
    have he : ones (m+8)++[true,false,true] = ones (m+9)++tail true := by
      rw [show [true,false,true]=ones 1++tail true by rfl,← List.append_assoc,← ones_add]
    rw [List.append_assoc,he] at h
    exact h
  · have h1 := base2 (ones (m+5))
    have h2 := finalTransfer (m+7) [true,false,false]
    rw [← ones_add,show 4+(m+5)=m+7+2 by omega] at h1
    have h := live_prefix _ h1 h2
    refine ⟨m+4,false,?_⟩
    apply live_target _ h
    have he : ones (m+7)++[true,false,false] = ones (m+8)++zeros 2 := by
      rw [show [true,false,false]=ones 1++zeros 2 by rfl,← List.append_assoc,← ones_add]
    rw [List.append_assoc,he]
    refine ⟨rfl,stack_refl _,?_⟩
    simpa only [outer,tail,Bool.false_eq_true,if_false,List.append_nil,A,cfg,G,List.cons_append,List.nil_append,List.tail_cons,List.append_assoc,show zeros 2 = List.replicate 2 false by rfl,show m+4+4=m+8 by omega] using
      stack_symm (stack_pad ((G++ones (m+8)).tail) 2)
  · have h1 := base3 (ones (m+5))
    have h2 := finalTransfer (m+7) [true,true,false,false]
    rw [← ones_add,show 4+(m+5)=m+7+2 by omega] at h1
    have h := live_prefix _ h1 h2
    refine ⟨m+5,false,?_⟩
    apply live_target _ h
    have he : ones (m+7)++[true,true,false,false] = ones (m+9)++zeros 2 := by
      rw [show [true,true,false,false]=ones 2++zeros 2 by rfl,← List.append_assoc,← ones_add]
    rw [List.append_assoc,he]
    refine ⟨rfl,stack_refl _,?_⟩
    simpa only [outer,tail,Bool.false_eq_true,if_false,List.append_nil,A,cfg,G,List.cons_append,List.nil_append,List.tail_cons,List.append_assoc,show zeros 2 = List.replicate 2 false by rfl,show m+5+4=m+9 by omega] using
      stack_symm (stack_pad ((G++ones (m+9)).tail) 2)

def Inv (z : Z0) : Prop :=
  (∃ n p, ZEq z (outer n p)) ∨ (∃ m k, ZEq z (inner m k))
def entryZ : Z0 := A [false] (G++ones 14++zeros 2)
theorem entry : run0 parent 576 ⟨0,[],[]⟩ = some entryZ := by rfl
theorem entryInv : Inv entryZ :=
  Or.inl ⟨10,false,⟨rfl,stack_symm (stack_pad [true] 1),stack_symm (stack_pad ((G++ones 14).tail) 2)⟩⟩

theorem progress (z : Z0) (h : Inv z) :
    ∃ k z', 0<k ∧ run0 parent k z=some z' ∧ Inv z' := by
  rcases h with ⟨n,p,he⟩|⟨m,k,he⟩
  · obtain ⟨t,z',ht,hr,hz⟩ := live_source _ (outerStep n p) (z_symm he)
    exact ⟨t,z',ht,hr,Or.inr ⟨0,n+p.toNat,hz⟩⟩
  · by_cases hk : k<4
    · obtain ⟨n,p,hs⟩ := baseStep m ⟨k,hk⟩
      obtain ⟨t,z',ht,hr,hz⟩ := live_source _ hs (z_symm he)
      exact ⟨t,z',ht,hr,Or.inl ⟨n,p,hz⟩⟩
    · have hkk : k=k-4+4 := by omega
      rw [hkk] at he
      obtain ⟨t,z',ht,hr,hz⟩ := live_source _ (innerStep m (k-4)) (z_symm he)
      exact ⟨t,z',ht,hr,Or.inr ⟨m+5,k-4,hz⟩⟩

theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m :=
  BB6.Agent10F02Correlated.never_of_section parent Inv 576 _ entry entryInv progress m hm

theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms recur
#print axioms cover
end BB6.Agent10F15OnesGrowth
