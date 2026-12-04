import H215Higher
import H215Contraction
import H215Transport
namespace H215

def unaryEdge (k m : Nat) : Config :=
  A0 (pre [true,true] (P k (Ones m blank))) (cons true blank)

theorem p_at_tail (k i : Nat) (r : Tape) : P k r (2*k+i) = r i := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    have h : 2*(k+1)+i = (2*k+i)+1+1 := by omega
    rw [h]
    change P k r (2*k+i) = r i
    exact ih

theorem p_at_even (k i : Nat) (r : Tape) (hi : i < k) : P k r (2*i) = false := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h : 2*(i+1) = (2*i)+1+1 := by omega
      rw [h]
      change P k r (2*i) = false
      exact ih i (by omega)

theorem ones_at (m i : Nat) : Ones m blank i = true ↔ i < m := by
  induction m generalizing i with
  | zero => simp [rep,blank]
  | succ m ih =>
    cases i with
    | zero => simp [rep,pre,cons]
    | succ i =>
      change Ones m blank i = true ↔ i+1 < m+1
      rw [ih]
      omega

theorem unaryEdge_inj {k m k' m' : Nat} (hm : 0 < m) (hm' : 0 < m')
    (h : unaryEdge k m = unaryEdge k' m') : k = k' ∧ m = m' := by
  have he : P k (Ones m blank) = P k' (Ones m' blank) := by
    funext i
    have hh := congrArg (fun c : Config => c.l (i+1+1)) h
    exact hh
  have hk : k = k' := by
    rcases Nat.lt_trichotomy k k' with hlt | heq | hgt
    · have h₁ := congrFun he (2*k)
      have h₂ : P k (Ones m blank) (2*k) = true := by
        have htail := p_at_tail k 0 (Ones m blank)
        rw [Nat.add_zero] at htail
        rw [htail]
        exact (ones_at m 0).mpr hm
      rw [h₂,p_at_even k' k (Ones m' blank) hlt] at h₁
      contradiction
    · exact heq
    · have h₁ := congrFun he (2*k')
      have h₂ : P k' (Ones m' blank) (2*k') = true := by
        have htail := p_at_tail k' 0 (Ones m' blank)
        rw [Nat.add_zero] at htail
        rw [htail]
        exact (ones_at m' 0).mpr hm'
      rw [h₂,p_at_even k k' (Ones m blank) hgt] at h₁
      contradiction
  subst k'
  have hu : Ones m blank = Ones m' blank := by
    funext i
    have hh := congrFun he (2*k+i)
    rw [p_at_tail,p_at_tail] at hh
    exact hh
  refine ⟨rfl,?_⟩
  rcases Nat.lt_trichotomy m m' with hlt | heq | hgt
  · have hh := congrFun hu m
    have ht := (ones_at m' m).mpr hlt
    rw [ht,ones_at] at hh
    omega
  · exact heq
  · have hh := congrFun hu m'
    have ht := (ones_at m m').mpr hgt
    rw [ht] at hh
    have hbad := (ones_at m' m').mp hh.symm
    omega

def branchTime (n b : Nat) : Nat :=
  10+(6*(4*n+9)+9)*(2*b+1)+(6*(4*n+9)+9)+
      ((2*n+4)*(6*(2*n+4)+15)+21+14*(n+3+b))

theorem unary_branch (n b : Nat) :
  run (branchTime n b) (unaryEdge (4*n+9) (6*b+5)) =
    some (unaryEdge (3*(n+3+b)+3) (2*n+1)) := by
  have hz : cons false blank = blank := by funext i; cases i <;> rfl
  have h := remainder_two_return n b blank
  have he : J (2*b+1) (pre [true,true,false] blank) = Ones (6*b+5) blank := by
    rw [j_ones]
    change rep [true] (3*(2*b+1)) (rep [true] 2 (cons false blank)) = rep [true] (6*b+5) blank
    rw [hz,rep_add]
    congr 1
    omega
  rw [he] at h
  exact h

theorem branch_link {n b n' b' : Nat}
    (h : run (branchTime n b) (unaryEdge (4*n+9) (6*b+5)) =
      some (unaryEdge (4*n'+9) (6*b'+5))) :
    4*((n' : Int)+2)+1 = 3*((n : Int)+2+(b : Int)+2) ∧
    6*(b' : Int)+5 = 2*((n : Int)+2)-3 := by
  rw [unary_branch] at h
  have he := unaryEdge_inj (by omega : 0 < 2*n+1) (by omega : 0 < 6*b'+5) (Option.some.inj h)
  omega

/-- This actual machine section rule cannot be the only section rule used forever. -/
theorem no_infinite_unary_branch (n b : Nat → Nat)
    (h : ∀ i, run (branchTime (n i) (b i)) (unaryEdge (4*n i+9) (6*b i+5)) =
      some (unaryEdge (4*n (i+1)+9) (6*b (i+1)+5))) : False := by
  apply no_infinite_repeated_residue_two (fun i => (n i : Int)+2) (fun i => (b i : Int))
  intro i
  exact branch_link (h i)

theorem unary_branch_bound (n b : Nat → Nat) (t : Nat)
    (h : ∀ i < t, run (branchTime (n i) (b i)) (unaryEdge (4*n i+9) (6*b i+5)) =
      some (unaryEdge (4*n (i+1)+9) (6*b (i+1)+5))) :
    4^t ≤ (defectCoordinate ((n 0 : Int)+2) (b 0 : Int)).natAbs := by
  apply repeated_residue_two_bound (fun i => (n i : Int)+2) (fun i => (b i : Int)) t
  intro i hi
  exact branch_link (h i hi)

theorem no_infinite_raw_unary_branch (n b : Nat → Nat) (c : Nat → BB6Coverage.Config)
    (hs : ∀ i, relative (c i) = unaryEdge (4*n i+9) (6*b i+5))
    (hr : ∀ i, BB6Coverage.run table (branchTime (n i) (b i)) (c i) = some (c (i+1))) :
    False := by
  apply no_infinite_unary_branch n b
  intro i
  have ht := run_transport (branchTime (n i) (b i)) (c i)
  rw [hr i, hs i] at ht
  change some (relative (c (i+1))) = _ at ht
  rw [hs (i+1)] at ht
  exact ht.symm

#print axioms unary_branch_bound
#print axioms no_infinite_raw_unary_branch
#print axioms unary_branch
#print axioms no_infinite_unary_branch
end H215
