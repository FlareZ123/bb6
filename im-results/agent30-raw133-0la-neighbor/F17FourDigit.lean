import BinaryGrowthCore
import F02CorrelatedProof

namespace BB6.Agent30F17FourDigit
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0

def parent (v : Bool) : PartialMachine := forgetHaltRows (literal [
  some ⟨true,true,1⟩, some ⟨false,false,5⟩,
  some ⟨true,true,2⟩, some (if v then ⟨true,false,2⟩ else ⟨false,false,5⟩),
  some ⟨false,true,3⟩, some ⟨true,true,0⟩,
  some ⟨true,false,4⟩, some ⟨true,true,4⟩,
  some ⟨false,false,0⟩, none,
  some ⟨false,true,2⟩, some ⟨true,false,5⟩])

theorem startOne (v : Bool) (L R : List Bool) :
    run0 (parent v) (if v then 4 else 2) ⟨0,false::L,true::true::R⟩ =
      some ⟨5,true::L,false::true::R⟩ := by cases v <;> rfl
theorem start011 (v : Bool) (L R : List Bool) :
    run0 (parent v) 4 ⟨0,false::L,false::true::true::R⟩ =
      some ⟨5,true::true::true::L,false::R⟩ := by cases v <;> rfl
theorem start000 (v : Bool) (L R : List Bool) :
    run0 (parent v) 6 ⟨0,false::L,false::false::false::R⟩ =
      some ⟨5,true::L,false::false::true::R⟩ := by cases v <;> rfl
theorem push010 (v : Bool) (L R : List Bool) :
    run0 (parent v) 3 ⟨0,false::L,false::true::false::R⟩ =
      some ⟨0,false::true::true::true::L,R⟩ := by cases v <;> rfl
theorem push0010 (v : Bool) (L R : List Bool) :
    run0 (parent v) 10 ⟨0,false::L,false::false::true::false::R⟩ =
      some ⟨0,false::true::true::L,false::true::R⟩ := by cases v <;> rfl
theorem finish6 (v : Bool) (R : List Bool) :
    run0 (parent v) 6 ⟨5,[],true::true::R⟩ =
      some ⟨0,[false,true,false],R⟩ := by cases v <;> rfl

theorem sweep (v : Bool) (k : Nat) (R : List Bool) :
    run0 (parent v) k ⟨5,ones k,R⟩ = some ⟨5,[],ones k++R⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h : run0 (parent v) 1 ⟨5,ones (k+1),R⟩ =
        some ⟨5,ones k,true::R⟩ := by cases v <;> rfl
    have H := join0 h (ih (true::R))
    rw [show 1+k=k+1 by omega,ones_snoc] at H
    exact H

theorem finish (v : Bool) (k : Nat) (R : List Bool) :
    Live (parent v) ⟨5,true::true::ones k,R⟩ ⟨0,[false,true],ones k++R⟩ := by
  have h := sweep v (2+k) R
  rw [ones_add] at h
  have h' : run0 (parent v) (2+k) ⟨5,true::true::ones k,R⟩ =
      some ⟨5,[],true::true::(ones k++R)⟩ := h
  apply live_prefix (parent v) h'
  apply live_target (parent v) (live_exact (parent v) (by omega) (finish6 v (ones k++R)))
  exact ⟨rfl,stack_symm (stack_pad [false,true] 1),stack_refl _⟩

def enc : List (Bool × Bool) → Bool → List Bool
  | [], false => [false,true]
  | [], true => [false,false,true]
  | (a,b)::ds, e => a::true::b::enc ds e

theorem encRep (n : Nat) (ds : List (Bool × Bool)) (e : Bool) :
    enc (List.replicate n (true,true) ++ ds) e = ones (3*n) ++ enc ds e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 3*(n+1)=3+3*n by omega,ones_add]
    simp only [List.replicate_succ,List.cons_append,enc,ih]
    rfl

theorem encRepNil (n : Nat) (e : Bool) :
    enc (List.replicate n (true,true)) e = ones (3*n) ++ enc [] e := by
  simpa only [List.append_nil] using encRep n [] e

def cfg (k : Nat) (ds : List (Bool × Bool)) (e : Bool) : Z0 :=
  ⟨0,false::true::ones (3*k),enc ds e⟩

theorem blankReturn (v : Bool) (k : Nat) :
    Live (parent v) ⟨0,false::true::ones k,[]⟩
      ⟨0,[false,true],ones k++[false,false,true]⟩ := by
  have h := start000 v (true::ones k) []
  have h' := live_prefix (parent v) h (finish v k [false,false,true])
  apply live_source (parent v) h'
  exact ⟨rfl,stack_refl _,stack_symm (stack_blank 3)⟩

theorem advance (v : Bool) (k : Nat) (ds : List (Bool × Bool)) (e : Bool) :
    ∃ k' ds' e', Live (parent v) (cfg k ds e) (cfg k' ds' e') := by
  cases ds with
  | nil =>
    cases e
    · refine ⟨0,List.replicate (k+1) (true,true),true,?_⟩
      have h := push010 v (true::ones (3*k)) []
      have h' : Live (parent v) (cfg k [] false) ⟨0,false::true::ones (3*(k+1)),[]⟩ := by
        apply live_source (parent v) (live_exact (parent v) (by omega) h)
        exact ⟨rfl,stack_refl _,stack_symm (stack_pad [false,true] 1)⟩
      have h'' := live_trans (parent v) h' (blankReturn v (3*(k+1)))
      simpa only [cfg,encRepNil,enc,Nat.mul_zero,ones,rep] using h''
    · refine ⟨0,List.replicate (k+1) (true,true) ++ [(true,false)],false,?_⟩
      have h := push0010 v (true::ones (3*k)) []
      have h' : Live (parent v) (cfg k [] true) ⟨0,false::true::ones (3*k+2),[false,true]⟩ := by
        apply live_source (parent v) (live_exact (parent v) (by omega) h)
        exact ⟨rfl,stack_refl _,stack_symm (stack_pad [false,false,true] 1)⟩
      have hh := push010 v (true::ones (3*k+2)) []
      have hh' : Live (parent v) ⟨0,false::true::ones (3*k+2),[false,true]⟩
          ⟨0,false::true::ones (3*k+5),[]⟩ := by
        apply live_source (parent v) (live_exact (parent v) (by omega) hh)
        exact ⟨rfl,stack_refl _,stack_symm (stack_pad [false,true] 1)⟩
      have ht := live_trans (parent v) (live_trans (parent v) h' hh') (blankReturn v (3*k+5))
      have he : 3*k+5 = 3*(k+1)+2 := by omega
      rw [he,ones_add] at ht
      simpa only [cfg,encRep,enc,List.append_assoc,Nat.mul_zero,show ones 0=[] from rfl,show ones 2=[true,true] from rfl,List.cons_append,List.nil_append] using ht
  | cons d ds =>
    rcases d with ⟨a,b⟩
    cases a
    · cases b
      · refine ⟨k+1,ds,e,?_⟩
        have h := live_exact (parent v) (by omega) (push010 v (true::ones (3*k)) (enc ds e))
        simpa only [cfg,enc,show 3*(k+1)=3+3*k by omega,ones_add,show ones 3=[true,true,true] from rfl,List.cons_append,List.nil_append] using h
      · refine ⟨0,List.replicate k (true,true) ++ (true,false)::ds,e,?_⟩
        have h := start011 v (true::ones (3*k)) (enc ds e)
        have h' := live_prefix (parent v) h (finish v (3*k+2) (false::enc ds e))
        rw [ones_add] at h'
        simpa only [cfg,encRep,enc,List.append_assoc,Nat.mul_zero,show ones 0=[] from rfl,show ones 2=[true,true] from rfl,List.cons_append,List.nil_append] using h'
    · refine ⟨0,List.replicate k (true,true) ++ (false,b)::ds,e,?_⟩
      have h := startOne v (true::ones (3*k)) (b::enc ds e)
      have h' := live_prefix (parent v) h (finish v (3*k) (false::true::b::enc ds e))
      simpa only [cfg,encRep,enc,Nat.mul_zero,show ones 0=[] from rfl] using h'

def Inv (z : Z0) : Prop := ∃ k ds e, ZEq z (cfg k ds e)

theorem never (v : Bool) (m : Machine) (hm : compatible (parent v) m) : NeverHalts m := by
  apply BB6.Agent10F02Correlated.never_of_section (parent v) Inv 9 ⟨0,[false,true,false],[false,true]⟩ (by cases v <;> rfl) _ _ m hm
  · exact ⟨0,[],false,rfl,stack_symm (stack_pad [false,true] 1),stack_refl _⟩
  · intro z hz
    obtain ⟨k,ds,e,he⟩ := hz
    obtain ⟨k',ds',e',h⟩ := advance v k ds e
    obtain ⟨n,w,hn,hw,he'⟩ := live_source (parent v) h (z_symm he)
    exact ⟨n,w,hn,hw,k',ds',e',he'⟩

theorem cover (v : Bool) (b : Nat) : Cover (WeightedBound b) (parent v) := by
  apply Cover.leaf
  intro m hm
  exact weighted_never b m (never v m hm)

#print axioms advance
#print axioms cover
end BB6.Agent30F17FourDigit
