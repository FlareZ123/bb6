import BinaryGrowthCore
import F02CorrelatedProof
namespace BB6.Agent10F17Radix4E1B
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def parent : PartialMachine := forgetHaltRows (literal [
  some ⟨true,true,1⟩, some ⟨false,false,5⟩,
  some ⟨true,true,2⟩, none,
  some ⟨false,true,3⟩, some ⟨false,true,4⟩,
  some ⟨true,false,4⟩, some ⟨false,true,0⟩,
  some ⟨false,false,0⟩, some ⟨true,false,1⟩,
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


def Hk (k : Nat) : List Bool := H++ones k
def Zk (k : Nat) : List Bool := Z++ones k
def Tk (k : Nat) : List Bool := [false,true,true]++ones k
def frame (n m : Nat) : List Bool := ones (m+3)++rep Q n

theorem fStep (L R : List Bool) :
    run0 parent 1 ⟨5,true::L,R⟩ = some ⟨5,L,true::R⟩ := by rfl

theorem fSweep (k : Nat) (L R : List Bool) :
    run0 parent k ⟨5,ones k++L,R⟩ =
      some ⟨5,L,ones k++R⟩ := by
  simpa only [ones,List.nil_append,Nat.one_mul] using
    sweepL parent 5 [] [] [true] [true] 1 fStep k L R

theorem finishFrame (n m : Nat) (R : List Bool) :
    Live parent ⟨0,pair++frame n m,R⟩ (sec n (Hk (m+1)++false::R)) := by
  have he : pair++frame n m = true::(ones (m+4)++rep Q n) := by
    change true::true::(ones (m+3)++rep Q n) = _
    rw [show m+4=1+(m+3) by omega,ones_add 1 (m+3)]
    rfl
  have h1 : run0 parent 1 ⟨0,pair++frame n m,R⟩ =
      some ⟨5,ones (m+4)++rep Q n,false::R⟩ := by rw [he]; rfl
  have h2 := fSweep (m+4) (rep Q n) (false::R)
  have he2 : false::false::(ones (m+4)++false::R) = Hk (m+1)++false::R := by
    rw [show m+4=3+(m+1) by omega,ones_add]
    rfl
  cases n with
  | zero =>
    have h3 : run0 parent 2 ⟨5,rep Q 0,ones (m+4)++false::R⟩ =
        some ⟨0,[],false::false::(ones (m+4)++false::R)⟩ := by rfl
    have hh := join0 (join0 h1 h2) h3
    rw [he2] at hh
    apply live_target parent (live_exact parent (by omega) hh)
    exact ⟨rfl,stack_blank 1,stack_refl _⟩
  | succ n =>
    have h3 : run0 parent 2 ⟨5,rep Q (n+1),ones (m+4)++false::R⟩ =
        some ⟨0,pair++rep Q n,false::false::(ones (m+4)++false::R)⟩ := by rfl
    rw [he2] at h3
    exact live_prefix parent h1 (live_prefix parent h2 (live_prefix parent h3 (finish2 n _)))

theorem phaseStart (L R : List Bool) :
    run0 parent 4 ⟨0,false::L,false::true::true::R⟩ =
      some ⟨1,false::true::true::L,true::R⟩ := by rfl

theorem phaseLoop (L R : List Bool) :
    run0 parent 3 ⟨1,false::L,true::true::R⟩ =
      some ⟨1,false::true::L,true::R⟩ := by rfl

theorem phaseExit (L R : List Bool) :
    run0 parent 3 ⟨1,false::L,true::false::R⟩ =
      some ⟨0,false::true::L,false::R⟩ := by rfl

theorem bSweep (k : Nat) (L R : List Bool) :
    run0 parent (3*k) ⟨1,false::L,true::(ones k++R)⟩ =
      some ⟨1,false::(ones k++L),true::R⟩ := by
  have hh := sweepR parent 1 [false] [true] [true] [true] 3 phaseLoop k L R
  simpa only [ones,List.cons_append,List.nil_append] using hh

theorem toCarry (n m : Nat) (R : List Bool) :
    run0 parent (4+3*m+3) (cursor n (Tk m++false::R)) =
      some ⟨0,false::frame n m,false::R⟩ := by
  have h1 := phaseStart (rep Q n) (ones m++false::R)
  have h2 := bSweep m (true::true::rep Q n) (false::R)
  have h3 := phaseExit (ones m++true::true::rep Q n) R
  have hh := join0 (join0 h1 h2) h3
  have he : true::(ones m++true::true::rep Q n) = frame n m := by
    rw [ones_snoc,ones_snoc]
    rfl
  simpa only [Tk,cursor,List.append_assoc,List.cons_append,List.nil_append,he] using hh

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

def carryCfg (n m k : Nat) (R : List Bool) : Z0 :=
  ⟨0,false::(rep Q k++frame n m),R⟩

theorem finishCarry (n m k : Nat) (R : List Bool) :
    Live parent ⟨0,pair++rep Q k++(frame n m),R⟩
      (sec n (Hk (m+1)++rep Z k++false::R)) := by
  have h := popRep k (frame n m) R
  have h2 := finishFrame n m (rep P k++R)
  have hh := live_prefix parent h h2
  have hr : false::(rep P k++R) = rep Z k++false::R := by
    have e := rotate false [false,false,true] k
    change false::rep P k = rep Z k++[false] at e
    simpa only [List.cons_append,List.append_assoc,List.nil_append] using congrArg (· ++ R) e
  have he : Hk (m+1)++false::(rep P k++R) = Hk (m+1)++rep Z k++false::R := by rw [hr,List.append_assoc]
  simpa only [he] using hh

theorem carryPush (n m k : Nat) (R : List Bool) :
    run0 parent 4 (carryCfg n m k (P++R)) =
      some (carryCfg n m (k+1) R) := by
  simpa only [carryCfg,rep,List.append_assoc] using push (rep Q k++frame n m) R

theorem carryBlank (n m k : Nat) :
    Live parent (carryCfg n m k []) (sec n (Hk (m+1)++enc (List.replicate k (false,true)))) := by
  have h : run0 parent 5 (carryCfg n m k []) =
      some ⟨0,pair++rep Q k++(frame n m),[false,true]⟩ := by
    simp only [carryCfg,List.append_assoc]; rfl
  have hh := live_prefix parent h (finishCarry n m k [false,true])
  have he := encRep k []
  rw [List.append_nil] at he
  rw [he]
  simpa only [enc,List.append_assoc,List.cons_append,List.nil_append] using hh

theorem carryEnd (n m k : Nat) (ds : List (Bool × Bool)) :
    ∃ ds', Live parent (carryCfg n m k (enc ds)) (sec n (Hk (m+1)++enc ds')) := by
  induction ds generalizing k with
  | nil =>
    have h := carryPush n m k []
    have hh := live_prefix parent h (carryBlank n m (k+1))
    have he : ZEq (carryCfg n m k (P++[])) (carryCfg n m k (enc [])) :=
      ⟨rfl,stack_refl _,stack_symm (stack_pad [false,false,true] 1)⟩
    exact ⟨_,live_source parent hh he⟩
  | cons d ds ih =>
    rcases d with ⟨a,b⟩
    cases a
    · cases b
      · refine ⟨List.replicate k (false,true)++(true,false)::ds,?_⟩
        have h : run0 parent 5 (carryCfg n m k (enc ((false,false)::ds))) =
            some ⟨0,pair++rep Q k++(frame n m),[false,true,false]++enc ds⟩ := by
          simp only [carryCfg,enc,List.append_assoc]; rfl
        have hh := live_prefix parent h (finishCarry n m k ([false,true,false]++enc ds))
        simpa only [encRep,enc,List.append_assoc,List.cons_append,List.nil_append] using hh
      · refine ⟨List.replicate k (false,true)++(true,true)::ds,?_⟩
        have h : run0 parent 5 (carryCfg n m k (enc ((false,true)::ds))) =
            some ⟨0,pair++rep Q k++(frame n m),[false,true,true]++enc ds⟩ := by
          simp only [carryCfg,enc,List.append_assoc]; rfl
        have hh := live_prefix parent h (finishCarry n m k ([false,true,true]++enc ds))
        simpa only [encRep,enc,List.append_assoc,List.cons_append,List.nil_append] using hh
    · cases b
      · obtain ⟨ds',h⟩ := ih (k+1)
        exact ⟨ds',live_prefix parent (carryPush n m k (enc ds)) h⟩
      · refine ⟨List.replicate k (false,true)++(false,false)::ds,?_⟩
        have h : run0 parent 7 (carryCfg n m k (enc ((true,true)::ds))) =
            some ⟨0,pair++rep Q k++(frame n m),[false,false,false]++enc ds⟩ := by
          simp only [carryCfg,enc,List.append_assoc]; rfl
        have hh := live_prefix parent h (finishCarry n m k ([false,false,false]++enc ds))
        simpa only [encRep,enc,List.append_assoc,List.cons_append,List.nil_append] using hh


theorem phase3 (n m : Nat) (ds : List (Bool × Bool)) :
    ∃ ds', Live parent (sec n (Tk m++enc ds)) (sec n (Hk (m+1)++enc ds')) := by
  obtain ⟨ds',h⟩ := carryEnd n m 0 ds
  have he : ∃ R, enc ds = false::R := by cases ds with
    | nil => exact ⟨_,rfl⟩
    | cons d ds => cases d; exact ⟨_,rfl⟩
  obtain ⟨R,hR⟩ := he
  have h1 : run0 parent (4+3*m+3) (cursor n (Tk m++enc ds)) =
      some (carryCfg n m 0 (enc ds)) := by
    rw [hR]
    exact toCarry n m R
  exact ⟨ds',live_prefix parent (scan n _) (live_prefix parent h1 h)⟩

def pre (m : Nat) : Fin 3 → List Bool
  | 0 => Hk m
  | 1 => Zk m
  | 2 => Tk m

def Inv (z : Z0) : Prop :=
  ∃ (n m : Nat) (ds : List (Bool × Bool)) (ph : Fin 3),
    ZEq z (sec n (pre m ph++enc ds))

theorem progress (z : Z0) (hz : Inv z) :
    ∃ k z', 0<k ∧ run0 parent k z=some z' ∧ Inv z' := by
  obtain ⟨n,m,ds,ph,he⟩ := hz
  have h : ∃ n' m' ds' ph', Live parent (sec n (pre m ph++enc ds))
      (sec n' (pre m' ph'++enc ds')) := by
    have hh : ph = 0 ∨ ph = 1 ∨ ph = 2 := by omega
    rcases hh with hh|hh|hh <;> subst ph
    · refine ⟨n+1,m,ds,1,?_⟩
      simpa only [pre,Hk,Zk,List.append_assoc] using phase1 n (ones m++enc ds)
    · refine ⟨n+1,m,ds,2,?_⟩
      simpa only [pre,Zk,Tk,List.append_assoc] using phase2 n (ones m++enc ds)
    · obtain ⟨ds',h⟩ := phase3 n m ds
      exact ⟨n,m+1,ds',0,h⟩
  obtain ⟨n',m',ds',ph',h⟩ := h
  obtain ⟨k,w,hk,hw,he'⟩ := live_source parent h (z_symm he)
  exact ⟨k,w,hk,hw,n',m',ds',ph',he'⟩

theorem entry : run0 parent 32 ⟨0,[],[]⟩ =
    some ⟨0,[],rep P 1++Hk 0++enc []⟩ := by rfl

theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m :=
  BB6.Agent10F02Correlated.never_of_section parent Inv 32 _ entry
    ⟨1,0,[],0,rfl,stack_blank 1,stack_refl _⟩ progress m hm

theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms carryEnd
#print axioms cover
end BB6.Agent10F17Radix4E1B
