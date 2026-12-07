import BinaryGrowthCore
import F02CorrelatedProof
namespace BB6.Agent10F17Radix4E1R
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def parent : PartialMachine := forgetHaltRows (literal [
  some ⟨true,true,1⟩, some ⟨false,false,5⟩,
  some ⟨true,true,2⟩, none,
  some ⟨false,true,3⟩, some ⟨false,true,4⟩,
  some ⟨true,false,4⟩, some ⟨false,true,0⟩,
  some ⟨false,false,0⟩, some ⟨true,true,2⟩,
  some ⟨false,false,4⟩, some ⟨true,false,5⟩])

def P : List Bool := [false,false,true,false]
def Q : List Bool := [false,false,true,true]
def Z : List Bool := [false,false,false,true]
def H : List Bool := [false,false,true,true,true]
def pair : List Bool := [true,true]
def sec (n : Nat) (R : List Bool) : Z0 := ⟨0,[false],rep P n++R⟩
def cursor (n : Nat) (R : List Bool) : Z0 := ⟨0,false::rep Q n,R⟩

theorem push (L R : List Bool) :
    run0 parent 4 ⟨0,false::L,P++R⟩ =
      some ⟨0,false::(Q++L),R⟩ := by rfl
theorem pop (L R : List Bool) :
    run0 parent 4 ⟨0,pair++Q++L,R⟩ =
      some ⟨0,pair++L,P++R⟩ := by rfl
theorem scan (n : Nat) (R : List Bool) :
    run0 parent (4*n) (sec n R) = some (cursor n R) := by
  simpa only [sec,cursor,List.append_nil] using transferR parent Q P 4 n push [] R

theorem popRep (n : Nat) (L R : List Bool) :
    run0 parent (4*n) ⟨0,pair++rep Q n++L,R⟩ =
      some ⟨0,pair++L,rep P n++R⟩ := by
  simpa only [List.nil_append] using sweepL parent 0 pair [] Q P 4 pop n L R

theorem finish2 (n : Nat) (R : List Bool) :
    Live parent ⟨0,pair++rep Q n,R⟩ (sec (n+1) R) := by
  have h := popRep n [] R
  simp only [List.append_nil] at h
  have h2 : run0 parent 4 ⟨0,pair,rep P n++R⟩ =
      some ⟨0,[],P++(rep P n++R)⟩ := by rfl
  have hh := join0 h h2
  apply live_target parent (live_exact parent (by omega) hh)
  exact ⟨rfl,stack_blank 1,by simp [sec,rep,List.append_assoc,stack_refl]⟩

theorem finish4 (n : Nat) (R : List Bool) :
    Live parent ⟨0,pair++pair++rep Q n,R⟩ (sec n (H++false::R)) := by
  cases n with
  | zero =>
    have h : run0 parent 6 ⟨0,pair++pair,R⟩ =
        some ⟨0,[],H++false::R⟩ := by rfl
    apply live_target parent (live_exact parent (by omega) h)
    exact ⟨rfl,stack_blank 1,stack_refl _⟩
  | succ n =>
    have h : run0 parent 6 ⟨0,pair++pair++rep Q (n+1),R⟩ =
        some ⟨0,pair++rep Q n,H++false::R⟩ := by rfl
    exact live_prefix parent h (finish2 n (H++false::R))

theorem scan01 (L R : List Bool) :
    run0 parent 4 ⟨0,false::L,false::true::false::R⟩ =
      some ⟨0,false::(pair++L),false::R⟩ := by rfl

theorem phase1 (n : Nat) (R : List Bool) :
    Live parent (sec n (H++R)) (sec (n+1) (Z++R)) := by
  have h : run0 parent 7 (cursor n (H++R)) =
      some ⟨0,pair++rep Q n,Z++R⟩ := by rfl
  exact live_prefix parent (scan n _) (live_prefix parent h (finish2 n _))

theorem phase2 (n : Nat) (R : List Bool) :
    Live parent (sec n (Z++R)) (sec (n+1) ([false,true,true]++R)) := by
  have h : run0 parent 5 (cursor n (Z++R)) =
      some ⟨0,pair++rep Q n,[false,true,true]++R⟩ := by rfl
  exact live_prefix parent (scan n _) (live_prefix parent h (finish2 n _))

def enc : List (Bool × Bool) → List Bool
  | [] => [false,false,true]
  | (a,b)::ds => false::false::a::b::enc ds

theorem encRep (k : Nat) (ds : List (Bool × Bool)) :
    enc (List.replicate k (false,true)++ds) = rep Z k++enc ds := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ,List.cons_append,enc,rep,ih]; rfl

inductive Tail where
  | empty
  | short
  | digit (a b : Bool) (ds : List (Bool × Bool))

def tailWord : Tail → List Bool
  | .empty => []
  | .short => [false,true]
  | .digit a b ds => [false,a,b]++enc ds

def suffix (t : Tail) : List Bool := [false,false,true]++tailWord t
def phaseZero (t : Tail) : List Bool := [false,true,false,true,true]++tailWord t

theorem phase3 (n : Nat) (t : Tail) :
    Live parent (sec n ([false,true,true]++suffix t)) (sec (n+1) (phaseZero t)) := by
  have h : run0 parent 13 (cursor n ([false,true,true]++suffix t)) =
      some ⟨0,pair++rep Q n,phaseZero t⟩ := by rfl
  exact live_prefix parent (scan n _) (live_prefix parent h (finish2 n _))

def carryCfg (n k : Nat) (R : List Bool) : Z0 :=
  ⟨0,false::(rep Q k++(P++pair++pair++rep Q n)),R⟩

theorem finishCarry (n k : Nat) (R : List Bool) :
    Live parent ⟨0,pair++rep Q k++(P++pair++pair++rep Q n),R⟩
      (sec n (H++[false,false,true,false,false,true]++rep Z k++false::R)) := by
  have h := popRep k (P++pair++pair++rep Q n) R
  have h1 : run0 parent 10 ⟨0,pair++(P++pair++pair++rep Q n),rep P k++R⟩ =
      some ⟨0,pair++pair++rep Q n,[false,true,false,false,true,false]++rep P k++R⟩ := by
    simp only [List.append_assoc]; rfl
  have h2 := finish4 n ([false,true,false,false,true,false]++rep P k++R)
  have hh := live_prefix parent h (live_prefix parent h1 h2)
  have hr : false::(rep P k++R) = rep Z k++false::R := by
    have e := rotate false [false,false,true] k
    change false::rep P k = rep Z k++[false] at e
    simpa only [List.cons_append,List.append_assoc,List.nil_append] using congrArg (· ++ R) e
  have he : H++false::([false,true,false,false,true,false]++rep P k++R) =
      H++[false,false,true,false,false,true]++rep Z k++false::R := by
    rw [List.append_assoc]
    simp only [List.cons_append,List.append_assoc]
    change H++[false,false,true,false,false,true]++false::(rep P k++R) =
      H++[false,false,true,false,false,true]++(rep Z k++false::R)
    rw [hr]
  simpa only [he] using hh

theorem carryPush (n k : Nat) (R : List Bool) :
    run0 parent 4 (carryCfg n k (P++R)) =
      some (carryCfg n (k+1) R) := by
  simpa only [carryCfg,rep,List.append_assoc] using push (rep Q k++(P++pair++pair++rep Q n)) R

theorem carryBlank (n k : Nat) :
    Live parent (carryCfg n k []) (sec n (H++suffix (.digit false true (List.replicate k (false,true))))) := by
  have h : run0 parent 5 (carryCfg n k []) =
      some ⟨0,pair++rep Q k++(P++pair++pair++rep Q n),[false,true]⟩ := by
    simp only [carryCfg,List.append_assoc]; rfl
  have hh := live_prefix parent h (finishCarry n k [false,true])
  have he := encRep k []
  rw [List.append_nil] at he
  simp only [suffix,tailWord,he]
  simpa only [enc,List.append_assoc,List.cons_append,List.nil_append] using hh

theorem carryEnd (n k : Nat) (ds : List (Bool × Bool)) :
    ∃ ds', Live parent (carryCfg n k (enc ds)) (sec n (H++suffix (.digit false true ds'))) := by
  induction ds generalizing k with
  | nil =>
    have h := carryPush n k []
    have hh := live_prefix parent h (carryBlank n (k+1))
    have he : ZEq (carryCfg n k (P++[])) (carryCfg n k (enc [])) :=
      ⟨rfl,stack_refl _,stack_symm (stack_pad [false,false,true] 1)⟩
    exact ⟨_,live_source parent hh he⟩
  | cons d ds ih =>
    rcases d with ⟨a,b⟩
    cases a
    · cases b
      · refine ⟨List.replicate k (false,true)++(true,false)::ds,?_⟩
        have h : run0 parent 5 (carryCfg n k (enc ((false,false)::ds))) =
            some ⟨0,pair++rep Q k++(P++pair++pair++rep Q n),[false,true,false]++enc ds⟩ := by
          simp only [carryCfg,enc,List.append_assoc]; rfl
        have hh := live_prefix parent h (finishCarry n k ([false,true,false]++enc ds))
        simpa only [suffix,tailWord,encRep,enc,List.append_assoc,List.cons_append,List.nil_append] using hh
      · refine ⟨List.replicate k (false,true)++(true,true)::ds,?_⟩
        have h : run0 parent 5 (carryCfg n k (enc ((false,true)::ds))) =
            some ⟨0,pair++rep Q k++(P++pair++pair++rep Q n),[false,true,true]++enc ds⟩ := by
          simp only [carryCfg,enc,List.append_assoc]; rfl
        have hh := live_prefix parent h (finishCarry n k ([false,true,true]++enc ds))
        simpa only [suffix,tailWord,encRep,enc,List.append_assoc,List.cons_append,List.nil_append] using hh
    · cases b
      · obtain ⟨ds',h⟩ := ih (k+1)
        exact ⟨ds',live_prefix parent (carryPush n k (enc ds)) h⟩
      · refine ⟨List.replicate k (false,true)++(false,false)::ds,?_⟩
        have h : run0 parent 7 (carryCfg n k (enc ((true,true)::ds))) =
            some ⟨0,pair++rep Q k++(P++pair++pair++rep Q n),[false,false,false]++enc ds⟩ := by
          simp only [carryCfg,enc,List.append_assoc]; rfl
        have hh := live_prefix parent h (finishCarry n k ([false,false,false]++enc ds))
        simpa only [suffix,tailWord,encRep,enc,List.append_assoc,List.cons_append,List.nil_append] using hh

def mid (n : Nat) (t : Tail) : Z0 := ⟨0,false::(pair++rep Q n),[false,true,true]++tailWord t⟩
theorem phase0Mid (n : Nat) (t : Tail) :
    ∃ t', Live parent (mid n t) (sec n (H++suffix t')) := by
  cases t with
  | empty =>
    refine ⟨.short,?_⟩
    have h : run0 parent 13 (mid n .empty) =
      some ⟨0,pair++pair++rep Q n,[false,true,false,true]⟩ := by rfl
    exact live_prefix parent h (finish4 n _)
  | short =>
    refine ⟨.digit false true [],?_⟩
    have h : run0 parent 21 (mid n .short) =
      some ⟨0,pair++pair++rep Q n,[false,true,false,false,true,false,false,true]⟩ := by rfl
    exact live_prefix parent h (finish4 n _)
  | digit a b ds =>
    cases a <;> cases b
    · refine ⟨.digit true false ds,?_⟩
      have h : run0 parent 13 (mid n (.digit false false ds)) =
        some ⟨0,pair++pair++rep Q n,[false,true,false,true,false]++enc ds⟩ := by rfl
      exact live_prefix parent h (finish4 n _)
    · refine ⟨.digit true true ds,?_⟩
      have h : run0 parent 13 (mid n (.digit false true ds)) =
        some ⟨0,pair++pair++rep Q n,[false,true,false,true,true]++enc ds⟩ := by rfl
      exact live_prefix parent h (finish4 n _)
    · obtain ⟨ds',h⟩ := carryEnd n 0 ds
      have h1 : run0 parent 6 (mid n (.digit true false ds)) =
        some (carryCfg n 0 (enc ds)) := by rfl
      exact ⟨.digit false true ds',live_prefix parent h1 h⟩
    · refine ⟨.digit false false ds,?_⟩
      have h : run0 parent 15 (mid n (.digit true true ds)) =
        some ⟨0,pair++pair++rep Q n,[false,true,false,false,false]++enc ds⟩ := by rfl
      exact live_prefix parent h (finish4 n _)

theorem phase0 (n : Nat) (t : Tail) :
    ∃ t', Live parent (sec n (phaseZero t)) (sec n (H++suffix t')) := by
  obtain ⟨t',h⟩ := phase0Mid n t
  have h1 : run0 parent 4 (cursor n (phaseZero t)) = some (mid n t) := by rfl
  exact ⟨t',live_prefix parent (scan n _) (live_prefix parent h1 h)⟩

def pre : Fin 4 → Tail → List Bool
  | 0,t => phaseZero t
  | 1,t => H++suffix t
  | 2,t => Z++suffix t
  | 3,t => [false,true,true]++suffix t

def Inv (z : Z0) : Prop :=
  ∃ (n : Nat) (t : Tail) (ph : Fin 4), ZEq z (sec n (pre ph t))

theorem progress (z : Z0) (hz : Inv z) :
    ∃ k z', 0<k ∧ run0 parent k z=some z' ∧ Inv z' := by
  obtain ⟨n,t,ph,he⟩ := hz
  have h : ∃ n' t' ph', Live parent (sec n (pre ph t)) (sec n' (pre ph' t')) := by
    have hh : ph = 0 ∨ ph = 1 ∨ ph = 2 ∨ ph = 3 := by omega
    rcases hh with hh|hh|hh|hh <;> subst ph
    · obtain ⟨t',h⟩ := phase0 n t
      exact ⟨n,t',1,h⟩
    · exact ⟨n+1,t,2,phase1 n (suffix t)⟩
    · exact ⟨n+1,t,3,phase2 n (suffix t)⟩
    · exact ⟨n+1,t,0,phase3 n t⟩
  obtain ⟨n',t',ph',h⟩ := h
  obtain ⟨k,w,hk,hw,he'⟩ := live_source parent h (z_symm he)
  exact ⟨k,w,hk,hw,n',t',ph',he'⟩

theorem entry : run0 parent 32 ⟨0,[],[]⟩ =
    some ⟨0,[],rep P 1++H++suffix .empty⟩ := by rfl

theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m :=
  BB6.Agent10F02Correlated.never_of_section parent Inv 32 _ entry
    ⟨1,.empty,1,rfl,stack_blank 1,stack_refl _⟩ progress m hm

theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms carryEnd
#print axioms cover
end BB6.Agent10F17Radix4E1R
