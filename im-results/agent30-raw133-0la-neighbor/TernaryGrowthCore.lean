import BinaryGrowthCore
namespace BB6.TernaryGrowth
open BB6Coverage BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0

def tsrc (k : Nat) (L R : List Bool) : Z0 := ⟨0,false::(ones k++L),R⟩
def tdst (k : Nat) (L R : List Bool) : Z0 := ⟨5,L,false::(zeros k++R)⟩

theorem clearPrefix (p : PartialMachine)
    (hf : p (5,true) = some (some ⟨false,false,5⟩))
    (k : Nat) (L R : List Bool) :
    run0 p (k+1) ⟨5,true::(ones k++L),R⟩ =
      some ⟨5,L,false::(zeros k++R)⟩ := by
  exact sweepBit p 5 hf (k+1) L R

structure LawsT (p : PartialMachine) (wide : Bool) : Prop where
  zero : ∀ k L R, Live p (tsrc k L (false::false::false::R))
      (tdst k L (false::false::true::R))
  one : ∀ k L R, Live p (tsrc k L (pack wide .d1 (false::R)))
      (tdst k L (pack wide .d2 (false::R)))
  carry : ∀ k L R z, Live p (tsrc (k+width wide) L (false::R)) z →
      Live p (tsrc k L (pack wide .d2 (false::R))) z

theorem incrementT (p : PartialMachine) (wide : Bool) (h : LawsT p wide)
    (ds : List Digit) (k : Nat) (L : List Bool) :
    Live p (tsrc k L (code wide ds)) (tdst k L (code wide (inc ds))) := by
  induction ds generalizing k with
  | nil =>
    apply live_target p (h.zero k L [])
    cases wide
    · refine ⟨rfl,stack_refl _,stack_cons false ?_⟩
      change StackEq (zeros k++[false,false,true]) (zeros k++[false,false,true,false,false])
      rw [← show [false,false,true]++List.replicate 2 false=[false,false,true,false,false] by rfl,← List.append_assoc]
      exact stack_pad (zeros k++[false,false,true]) 2
    · refine ⟨rfl,stack_refl _,stack_cons false ?_⟩
      change StackEq (zeros k++[false,false,true]) (zeros k++[false,false,true,false,false,false])
      rw [← show [false,false,true]++List.replicate 3 false=[false,false,true,false,false,false] by rfl,← List.append_assoc]
      exact stack_pad (zeros k++[false,false,true]) 3
  | cons d ds ih =>
    obtain ⟨R,hR⟩ := code_zero_head wide ds
    cases d with
    | d0 =>
      cases wide
      · simpa [code,inc,pack,hR] using h.zero k L R
      · simpa [code,inc,pack] using h.zero k L (code true ds)
    | d1 =>
      simpa only [code,inc,hR] using h.one k L R
    | d2 =>
      have hi := ih (k+width wide)
      have hi' : Live p (tsrc (k+width wide) L (false::R)) (tdst (k+width wide) L (code wide (inc ds))) := by
        simpa only [hR] using hi
      have hh := h.carry k L R _ hi'
      rw [← hR] at hh
      simpa only [code,inc,tdst,pack_zero,zeros_add,List.append_assoc] using hh

theorem returnWord (p : PartialMachine) (P a : List Bool) (tL tB tR : Nat)
    (hb : 0<tB)
    (hL : ∀ L R : List Bool,
      run0 p tL ⟨5,P++L,R⟩ = some ⟨5,L,(false::a)++R⟩)
    (hB : ∀ R : List Bool, run0 p tB ⟨5,[],R⟩ = some ⟨0,[],a++R⟩)
    (hR : ∀ L R : List Bool,
      run0 p tR ⟨0,false::L,(a++[false])++R⟩ =
        some ⟨0,false::(P++L),R⟩)
    (n : Nat) (R : List Bool) :
    Live p ⟨5,rep P n,false::R⟩
      ⟨0,false::rep P (n+1),R⟩ := by
  have h1 := transferL p P (false::a) [] tL n hL [] (false::R)
  simp only [List.append_nil,List.nil_append] at h1
  have h2 := hB (rep (false::a) n++false::R)
  have hh := join0 h1 h2
  have hrot := rotateBlocks a [false] n R
  have hh' : run0 p (tL*n+tB) ⟨5,rep P n,false::R⟩ =
      some ⟨0,[],rep (a++[false]) (n+1)++R⟩ := by
    have e : a++(rep (false::a) n++false::R) =
      rep (a++[false]) (n+1)++R := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrot
    rw [e] at hh
    exact hh
  have h3 := transferR p P (a++[false]) tR (n+1) hR [] R
  simp only [List.append_nil] at h3
  have eq : ZEq ⟨0,[false],rep (a++[false]) (n+1)++R⟩
                ⟨0,[],rep (a++[false]) (n+1)++R⟩ :=
    ⟨rfl,stack_symm (stack_blank 1),stack_refl _⟩
  obtain ⟨z,hz,hz'⟩ := run_congr p _ eq h3
  exact ⟨_,z,by omega,join0 hh' hz,z_symm hz'⟩

#print axioms incrementT
#print axioms returnWord
end BB6.TernaryGrowth
