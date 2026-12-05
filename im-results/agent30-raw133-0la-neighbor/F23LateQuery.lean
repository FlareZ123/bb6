import BinaryGrowthCore
import F02CorrelatedProof

namespace BB6.Agent10F23LateQuery
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- D1 is the only unspecified row. The first 58,994,226 steps are
ordinary and independent of its completion. -/
def whole : Machine := literal [
  some ⟨true,true,1⟩, some ⟨false,false,5⟩,
  some ⟨true,true,2⟩, some ⟨false,true,4⟩,
  some ⟨false,true,3⟩, some ⟨true,true,1⟩,
  some ⟨true,false,4⟩, none,
  some ⟨false,false,0⟩, some ⟨false,true,5⟩,
  some ⟨false,true,3⟩, some ⟨true,true,5⟩]

def parent : PartialMachine := forgetHaltRows whole

def Reach (n : Nat) (a b : Z0) : Prop :=
  ∃ z, run0 parent n a = some z ∧ ZEq z b

theorem reach_exact {n a b} (h : run0 parent n a = some b) : Reach n a b :=
  ⟨b,h,z_refl b⟩

theorem reach_source {n a b c} (h : Reach n a b) (e : ZEq a c) :
    Reach n c b := by
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨w,hw,hwz⟩ := run_congr parent n e hz
  exact ⟨w,hw,z_trans (z_symm hwz) he⟩

theorem reach_target {n a b c} (h : Reach n a b) (e : ZEq b c) :
    Reach n a c := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨z,hz,z_trans he e⟩

theorem reach_join {n k a b c} (h : Reach n a b) (g : Reach k b c) :
    Reach (n+k) a c := by
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨w,hw,hwc⟩ := g
  obtain ⟨v,hv,hvw⟩ := run_congr parent k (z_symm he) hw
  exact ⟨v,join0 hz hv,z_trans (z_symm hvw) hwc⟩

def cfg (l n : Nat) : Z0 := ⟨0,false::ones l,false::true::false::ones n⟩

/-- A1 traverses a run of ones to the left. Each internal step takes
five transitions and transfers one 1 to the right of the separating zero.
The four-step end bridge never reads D1. -/
theorem left_return (k : Nat) (L R : List Bool) :
    run0 parent (5*k+4) ⟨0,ones (k+1)++false::L,false::R⟩ =
      some ⟨0,L,false::true::false::(ones k++R)⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h1 : run0 parent 5 ⟨0,ones (k+2)++false::L,false::R⟩ =
        some ⟨0,ones (k+1)++false::L,false::true::R⟩ := rfl
    have hh := join0 h1 (ih (true::R))
    rw [show 5+(5*k+4)=5*(k+1)+4 by omega,ones_snoc] at hh
    exact hh

/-- F1 moves right over an arbitrary unary block, preserving its bits. -/
theorem scanF (k : Nat) (L R : List Bool) :
    run0 parent k ⟨5,(ones k++false::R).headD false::L,(ones k++false::R).tail⟩ =
      some ⟨5,false::(ones k++L),R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h1 : run0 parent 1 ⟨5,true::L,ones k++false::R⟩ =
        some ⟨5,(ones k++false::R).headD false::true::L,(ones k++false::R).tail⟩ := rfl
    have hh := join0 h1 (ih (true::L))
    rw [show 1+k=k+1 by omega,ones_snoc] at hh
    exact hh

theorem enterF (L R : List Bool) :
    run0 parent 7 ⟨0,false::L,false::true::false::true::true::true::R⟩ =
      some ⟨5,R.headD false::false::false::(ones 5++L),R.tail⟩ := rfl

theorem prepare (l k : Nat) :
    Reach (7+k+3) (cfg l (k+3))
      ⟨0,ones k++false::false::ones (l+5),[false,true]⟩ := by
  have h1 := enterF (ones l) (ones k++[false])
  have h2 := scanF k (false::false::(ones 5++ones l)) []
  have h3 : run0 parent 3 ⟨5,false::(ones k++false::false::(ones 5++ones l)),[]⟩ =
      some ⟨0,ones k++false::false::(ones 5++ones l),[false,true]⟩ := rfl
  have hh := join0 (join0 h1 h2) h3
  have eq : ones 5++ones l = ones (l+5) := by
    rw [← ones_add,Nat.add_comm]
  rw [eq] at hh
  apply reach_source (reach_exact hh)
  refine ⟨rfl,stack_refl _,?_⟩
  change StackEq (false::true::false::true::true::true::(ones k++[false]))
    (false::true::false::ones (k+3))
  change StackEq ((false::true::false::true::true::true::ones k)++[false])
    (false::true::false::true::true::true::ones k)
  exact stack_symm (stack_pad _ 1)

/-- The main sweep subtracts three from the right unary length and adds five
to the left; its exact cost is 6n-9 for n ≥ 4. -/
theorem advance (l k : Nat) :
    Reach (6*k+15) (cfg l (k+4)) (cfg (l+5) (k+1)) := by
  have h1 := prepare l (k+1)
  have h2 := left_return k (false::ones (l+5)) [true]
  have hh := reach_join h1 (reach_exact h2)
  rw [show 7+(k+1)+3+(5*k+4)=6*k+15 by omega] at hh
  have eq : ones k++[true] = ones (k+1) := by
    rw [← show ones 1 = [true] by rfl,← ones_add]
  rw [eq] at hh
  exact hh

theorem fromOnes (n : Nat) (R : List Bool) :
    Reach (5*n+4) ⟨0,ones (n+1),false::R⟩
      ⟨0,[false],false::true::false::(ones n++R)⟩ := by
  apply reach_source (reach_exact (left_return n [false] R))
  refine ⟨rfl,?_,stack_refl _⟩
  exact stack_symm (stack_pad (ones (n+1)) 2)

theorem reset1 (l : Nat) :
    Reach (5*l+38) (cfg l 1) (cfg 0 (l+6)) := by
  have h1 : run0 parent 9 (cfg l 1) =
      some ⟨0,ones (l+6),[false,true]⟩ := by
    change run0 parent 9 ⟨0,false::ones l,[false,true,false,true]⟩ =
      some ⟨0,ones 6++ones l,[false,true]⟩
    rfl
  have hh := reach_join (reach_exact h1) (fromOnes (l+5) [true])
  rw [show 9+(5*(l+5)+4)=5*l+38 by omega] at hh
  have eq : ones (l+5)++[true] = ones (l+6) := by
    rw [← show ones 1 = [true] by rfl,← ones_add]
  rw [eq] at hh
  exact hh

theorem reset2 (l : Nat) :
    Reach (5*l+46) (cfg l 2) (cfg 0 (l+7)) := by
  have h1 : run0 parent 12 (cfg l 2) =
      some ⟨0,ones (l+7),[false,true]⟩ := rfl
  have hh := reach_join (reach_exact h1) (fromOnes (l+6) [true])
  rw [show 12+(5*(l+6)+4)=5*l+46 by omega] at hh
  have eq : ones (l+6)++[true] = ones (l+7) := by
    rw [← show ones 1 = [true] by rfl,← ones_add]
  rw [eq] at hh
  exact hh

/-- All repeated sweeps in a phase, not a sampled finite trace. -/
theorem transfer (q s l : Nat) :
    Reach (9*q*q+6*q*(s+1)) (cfg l (3*q+s+1)) (cfg (l+5*q) (s+1)) := by
  induction q generalizing l with
  | zero => simpa [Reach,run0] using z_refl (cfg l (s+1))
  | succ q ih =>
    have h1 := advance l (3*q+s)
    have h2 := ih (l+5)
    rw [show 3*(q+1)+s+1=3*q+s+4 by omega]
    have hh := reach_join h1 h2
    rw [show l+5+5*q=l+5*(q+1) by omega] at hh
    have hc : 6*(3*q+s)+15+(9*q*q+6*q*(s+1)) =
        9*(q+1)*(q+1)+6*(q+1)*(s+1) := by
      simp only [Nat.add_mul,Nat.mul_add]
      omega
    rw [hc] at hh
    exact hh

theorem outer1 (q : Nat) :
    Reach (9*q*q+6*q+25*q+38) (cfg 0 (3*q+1)) (cfg 0 (5*q+6)) := by
  have ht := transfer q 0 0
  simp only [Nat.zero_add,Nat.add_zero] at ht
  have h := reach_join ht (reset1 (5*q))
  have hc : 9*q*q+6*q*(0+1)+(5*(5*q)+38) =
      9*q*q+6*q+25*q+38 := by
    simp only [Nat.zero_add,Nat.mul_one,Nat.mul_assoc]
    omega
  rw [hc] at h
  exact h

theorem outer2 (q : Nat) :
    Reach (9*q*q+12*q+25*q+46) (cfg 0 (3*q+2)) (cfg 0 (5*q+7)) := by
  have ht := transfer q 1 0
  simp only [Nat.zero_add,Nat.add_zero] at ht
  have h := reach_join ht (reset2 (5*q))
  have hc : 9*q*q+6*q*(1+1)+(5*(5*q)+46) =
      9*q*q+12*q+25*q+46 := by
    simp only [Nat.mul_add,Nat.mul_assoc]
    omega
  rw [hc] at h
  exact h

def escaped (l : Nat) : Z0 :=
  ⟨0,[false],false::true::false::(ones (l+5)++false::ones 4)⟩

/-- The residue-three boundary creates a second defect; it is NOT a
nonhalting unary sweep. This exception is the actual blank-root escape. -/
theorem reset3 (l : Nat) :
    Reach (5*l+60) (cfg l 3) (escaped l) := by
  have h1 := prepare l 0
  have h2 : run0 parent 7 ⟨0,false::false::ones (l+5),[false,true]⟩ =
      some ⟨0,ones 4++false::ones (l+5),[false,true]⟩ := rfl
  have h3 := left_return 3 (ones (l+5)) [true]
  have he : ones 3++[true] = ones 4 := rfl
  rw [he] at h3
  have h4 := fromOnes (l+4) (true::false::ones 4)
  have hh := reach_join (reach_join (reach_join h1 (reach_exact h2)) (reach_exact h3)) h4
  have eq : ones (l+4)++true::false::ones 4 = ones (l+5)++false::ones 4 := by
    change ones (l+4) ++ (ones 1 ++ false::ones 4) = _
    rw [← List.append_assoc,← ones_add]
  -- Use the associative unary append law, rather than evaluating a long tape.
  rw [eq] at hh
  rw [show 7+0+3+7+(5*3+4)+(5*(l+4)+4)=5*l+60 by omega] at hh
  exact hh

def queryCfg (l : Nat) : Z0 :=
  ⟨3,true::false::(ones (l+2)++false::false::ones 5),ones 3⟩

theorem to_query (l : Nat) :
    Reach (l+10) (escaped l) (queryCfg l) := by
  have h1 := enterF [] (ones (l+2)++false::ones 4)
  have h2 := scanF (l+2) (false::false::(ones 5++[])) (ones 4)
  have h3 : run0 parent 1 ⟨5,false::(ones (l+2)++false::false::ones 5),ones 4⟩ =
      some (queryCfg l) := rfl
  have hh := join0 (join0 h1 h2) h3
  rw [show 7+(l+2)+1=l+10 by omega] at hh
  apply reach_exact
  simpa [escaped,ones,rep,List.append_assoc] using hh

theorem entry : Reach 14 ⟨0,[],[]⟩ (cfg 0 2) := by
  have h : run0 parent 14 ⟨0,[],[]⟩ = some ⟨0,[],[false,true,false,true,true]⟩ := by decide +kernel
  exact reach_target (reach_exact h) ⟨rfl,stack_blank 1,stack_refl _⟩

theorem first_query :
    Reach 58994226 ⟨0,[],[]⟩ (queryCfg 10230) := by
  have h1 := reach_join entry (outer2 0)
  have h2 := reach_join h1 (outer1 2)
  have h3 := reach_join h2 (outer1 5)
  have h4 := reach_join h3 (outer1 10)
  have h5 := reach_join h4 (outer2 18)
  have h6 := reach_join h5 (outer1 32)
  have h7 := reach_join h6 (outer1 55)
  have h8 := reach_join h7 (outer2 93)
  have h9 := reach_join h8 (outer1 157)
  have h10 := reach_join h9 (outer2 263)
  have h11 := reach_join h10 (outer2 440)
  have h12 := reach_join h11 (outer2 735)
  have h13 := reach_join h12 (outer1 1227)
  have h14 := reach_join h13 (transfer 2046 2 0)
  have h15 := reach_join h14 (reset3 10230)
  have h16 := reach_join h15 (to_query 10230)
  exact h16

theorem root_query (m : Machine) (hm : compatible parent m) :
    ∃ c, BB6Coverage.run m 58994226 blank = some c ∧ readSlot c = (3,true) := by
  obtain ⟨z,hz,he⟩ := first_query
  have hr : (zrun parent 58994226 start).map project = some z :=
    (run_project parent 58994226 start).trans hz
  cases h : zrun parent 58994226 start with
  | none => simp [h] at hr
  | some z' =>
    have hrun := zrun_sound parent m hm 58994226 start z' h
    rw [start_embed] at hrun
    have hp : project z' = z := by simpa [h] using hr
    have hq : ZEq (project z') (queryCfg 10230) := hp.symm ▸ he
    refine ⟨embed z',hrun,?_⟩
    rw [read_embed]
    exact Prod.ext hq.1 (stack_head hq.2.1)

theorem halt_exact (m : Machine) (hm : compatible parent m)
    (hh : m (3,true) = none) : HaltsAfter m 58994226 := by
  obtain ⟨c,hc,hs⟩ := root_query m hm
  constructor
  · rw [hc]; rfl
  · rw [BB6Coverage.run,hc]
    simp [rawStep,hs,hh]

theorem other_rows : ∀ s : Slot, s ≠ (3,true) →
    ∃ mv, parent s = some (some mv) := by
  intro s hs
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;>
    first | exact ⟨_,rfl⟩ | exact False.elim (hs rfl)

/-- Every ordinary completion has no halt row; the unique halt completion
has exactly 58,994,227 raw transitions, including its halt instruction. -/
theorem cover (B : Nat) (hb : 58994232 ≤ B) :
    Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  cases h : m (3,true) with
  | none =>
    have hh := halt_exact m hm h
    intro k d hk hd
    have he := halting_time_unique m k 58994226 hk hh
    have hlt : d < 6 := List.mem_range.mp (List.mem_filter.mp hd).1
    omega
  | some mv =>
    apply weighted_never B m
    apply all_ordinary_never m
    intro s
    by_cases hs : s = (3,true)
    · subst s; exact ⟨mv,h⟩
    · obtain ⟨v,hv⟩ := other_rows s hs
      exact ⟨v,hm s _ hv⟩

theorem whole_halt : HaltsAfter whole 58994226 :=
  halt_exact whole ((parentCheck_iff parent whole).mp (by decide +kernel)) rfl

theorem exact_weighted_max (B : Nat) :
    Cover (WeightedBound B) parent ↔ 58994228 ≤ B := by
  change Cover (WeightedBound B) (forgetHaltRows whole) ↔ _
  rw [cover_iff_of_checks whole (3,true) [0,1] 1 B
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro d hd; simp at hd; omega)]
  constructor
  · intro h
    have hh := h _ whole_halt
    omega
  · intro hb k hk
    have h := halting_time_unique whole k 58994226 hk whole_halt
    omega

#print axioms first_query
#print axioms root_query
#print axioms halt_exact
#print axioms cover
#print axioms exact_weighted_max
end BB6.Agent10F23LateQuery
