import BinaryGrowthCore
import F02CorrelatedProof

namespace BB6.Agent10F21Mixed
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0

def p0 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,false,2⟩, some ⟨false,true,3⟩, some ⟨true,true,5⟩, some ⟨true,false,4⟩, some ⟨true,true,0⟩, some ⟨false,false,0⟩, some ⟨false,false,4⟩, none, some ⟨true,true,3⟩])
def p1 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,3⟩, some ⟨false,true,3⟩, some ⟨true,true,5⟩, some ⟨true,false,4⟩, some ⟨true,true,0⟩, some ⟨false,false,0⟩, some ⟨false,false,4⟩, none, some ⟨true,true,3⟩])

def W : List Bool := [true,false,true,true]
def V : List Bool := [false,false,true,false]
def U : List Bool := [false,false,false,true]
def edge : List Bool := [false,false,true]

/-- Mixed ternary/binary radix-six digits, with least significant digit
first. All codes begin in zero. The terminal blank word is digit zero. -/
def enc : List (Digit × Bool) → List Bool
  | [] => []
  | (.d0,b)::ds => false::false::false::false::b::enc ds
  | (.d1,b)::ds => false::true::false::true::b::enc ds
  | (.d2,b)::ds => false::false::true::true::b::enc ds

def inc6 : List (Digit × Bool) → List (Digit × Bool)
  | [] => [(.d1,false)]
  | (.d0,b)::ds => (.d1,b)::ds
  | (.d1,b)::ds => (.d2,b)::ds
  | (.d2,false)::ds => (.d0,true)::ds
  | (.d2,true)::ds => (.d0,false)::inc6 ds

theorem enc_head (ds : List (Digit × Bool)) : (enc ds).headD false = false := by
  cases ds with
  | nil => rfl
  | cons a ds =>
    rcases a with ⟨d,b⟩
    cases d <;> rfl

inductive Low | d0 | d1 | d2 | d3

def low : Low → List Bool
  | .d0 => [false,false,false,false]
  | .d1 => [true,false]
  | .d2 => [false,false,false,true]
  | .d3 => [true,true]

def cfg (i j : Nat) (s : Low) (ds : List (Digit × Bool)) : Z0 :=
  ⟨0,false::rep W i,rep V j ++ low s ++ enc ds⟩

def carryCfg (n : Nat) (L : List Bool) (ds : List (Digit × Bool)) : Z0 :=
  ⟨0,false::(ones n++L),(enc ds).tail⟩

/-- All two machines' differences are confined to the same three
short macros, with costs 5 and 3. -/
structure Laws (p : PartialMachine) (t : Nat) : Prop where
  positive : 0 < t
  push : ∀ L R, run0 p 4 ⟨0,false::L,V++R⟩ = some ⟨0,false::(W++L),R⟩
  pop : ∀ L R, run0 p 6 ⟨0,true::true::(W++L),R⟩ = some ⟨0,true::true::L,U++R⟩
  bottom : ∀ R, run0 p 5 ⟨0,[true,true],R⟩ = some ⟨0,[],edge++R⟩
  finish : ∀ L R, run0 p 2 ⟨4,W++L,R⟩ = some ⟨0,true::true::L,false::false::R⟩
  eblank : ∀ R, run0 p 1 ⟨4,[],R⟩ = some ⟨0,[],false::R⟩
  erase : p (4,true) = some (some ⟨false,false,4⟩)
  lowZero : ∀ L R b, run0 p 5 ⟨0,false::L,false::false::false::b::R⟩ =
    some ⟨0,true::true::L,false::true::b::R⟩
  lowOne : ∀ L R, run0 p t ⟨0,false::L,true::false::R⟩ =
    some ⟨4,true::true::L,true::R⟩
  lowThree : ∀ L R, run0 p t ⟨0,false::L,true::true::R⟩ =
    some ⟨0,R.headD false::true::true::true::L,R.tail⟩
  zeroBlank : ∀ L, run0 p 8 ⟨0,false::L,[]⟩ =
    some ⟨4,true::L,[true,false,true]⟩
  zero : ∀ L R b, run0 p 8 ⟨0,false::L,false::false::false::b::R⟩ =
    some ⟨4,true::L,true::false::true::b::R⟩
  one : ∀ L R b, run0 p t ⟨0,false::L,true::false::true::b::R⟩ =
    some ⟨4,true::true::L,true::true::b::R⟩
  two0 : ∀ L R, run0 p 5 ⟨0,false::L,false::true::true::false::R⟩ =
    some ⟨4,true::true::true::true::L,true::R⟩
  two1 : ∀ L R, run0 p 5 ⟨0,false::L,false::true::true::true::R⟩ =
    some ⟨0,R.headD false::true::true::true::true::true::L,R.tail⟩

theorem laws0 : Laws p0 5 := by
  constructor <;> first | decide | intros; rfl

theorem laws1 : Laws p1 3 := by
  constructor <;> first | decide | intros; rfl

theorem pop_run (p : PartialMachine) (t : Nat) (h : Laws p t) (k : Nat) (R : List Bool) :
    run0 p (6*k+5) ⟨0,true::true::rep W k,R⟩ =
      some ⟨0,[],edge++rep U k++R⟩ := by
  induction k generalizing R with
  | zero => simpa [rep] using h.bottom R
  | succ k ih =>
    have h1 := h.pop (rep W k) R
    have h2 := ih (U++R)
    have hh := join0 h1 h2
    rw [show 6+(6*k+5)=6*(k+1)+5 by omega] at hh
    simpa only [rep,List.append_assoc,← List.append_assoc (rep U k) U R,rep_snoc U k] using hh

theorem pop_return (p : PartialMachine) (t : Nat) (h : Laws p t) (k : Nat) (S : List Bool) :
    Live p ⟨0,true::true::rep W k,false::S⟩ ⟨0,[false],rep V (k+1)++S⟩ := by
  have hr := pop_run p t h k (false::S)
  have he : edge++rep U k++false::S = rep V (k+1)++S := by
    simpa [edge,U,V,List.append_assoc] using rotateBlocks [false,false,true] [false] k S
  rw [he] at hr
  exact live_target p (live_exact p (by omega) hr) ⟨rfl,stack_blank 1,stack_refl _⟩

theorem e_return (p : PartialMachine) (t : Nat) (h : Laws p t) (k : Nat) (R : List Bool) :
    Live p ⟨4,rep W k,R⟩ ⟨0,[false],rep V k++false::R⟩ := by
  cases k with
  | zero =>
    exact live_target p (live_exact p (by decide : 0<1) (h.eblank R)) ⟨rfl,stack_blank 1,stack_refl _⟩
  | succ k =>
    exact live_prefix p (h.finish (rep W k) R) (pop_return p t h k (false::R))

theorem sweep_carry (p : PartialMachine) (t : Nat) (h : Laws p t)
    (n : Nat) (L : List Bool) (ds : List (Digit × Bool)) :
    Live p (carryCfg n L ds) ⟨4,L,zeros n++enc (inc6 ds)⟩ := by
  induction ds generalizing n with
  | nil =>
    have hh := join0 (h.zeroBlank (ones n++L))
      (sweepBit p 4 h.erase (n+1) L [true,false,true])
    have he : zeros (n+1)++[true,false,true] = zeros n++[false,true,false,true] := by
      rw [zeros_snoc]
      rfl
    rw [he] at hh
    apply live_target p (live_exact p (by omega) hh)
    refine ⟨rfl,stack_refl _,?_⟩
    change StackEq (zeros n++[false,true,false,true]) (zeros n++[false,true,false,true,false])
    rw [← show [false,true,false,true]++[false] = [false,true,false,true,false] by rfl, ← List.append_assoc]
    exact stack_pad _ 1
  | cons a ds ih =>
    rcases a with ⟨d,b⟩
    cases d with
    | d0 =>
      have hh := join0 (h.zero (ones n++L) (enc ds) b)
        (sweepBit p 4 h.erase (n+1) L (true::false::true::b::enc ds))
      have he : zeros (n+1)++true::false::true::b::enc ds =
          zeros n++enc (inc6 ((.d0,b)::ds)) := by
        rw [zeros_add n 1]
        simp [zeros,rep,enc,inc6,List.append_assoc]
      rw [he] at hh
      exact live_exact p (by omega) hh
    | d1 =>
      have hh := join0 (h.one (ones n++L) (enc ds) b)
        (sweepBit p 4 h.erase (n+2) L (true::true::b::enc ds))
      have he : zeros (n+2)++true::true::b::enc ds =
          zeros n++enc (inc6 ((.d1,b)::ds)) := by
        rw [zeros_add n 2]
        simp [zeros,rep,enc,inc6,List.append_assoc]
      rw [he] at hh
      exact live_exact p (by omega) hh
    | d2 =>
      cases b with
      | false =>
        have hh := join0 (h.two0 (ones n++L) (enc ds))
          (sweepBit p 4 h.erase (n+4) L (true::enc ds))
        have he : zeros (n+4)++true::enc ds =
            zeros n++enc (inc6 ((.d2,false)::ds)) := by
          rw [zeros_add n 4]
          simp [zeros,rep,enc,inc6,List.append_assoc]
        rw [he] at hh
        exact live_exact p (by omega) hh
      | true =>
        have hh := h.two1 (ones n++L) (enc ds)
        rw [enc_head] at hh
        have hnext : run0 p 5 (carryCfg n L ((.d2,true)::ds)) =
            some (carryCfg (n+5) L ds) := hh
        have hr := live_prefix p hnext (ih (n+5))
        rw [zeros_add n 5, show zeros 5 = [false,false,false,false,false] by rfl] at hr
        simpa only [enc, inc6, List.append_assoc, List.cons_append, List.nil_append] using hr

theorem advance (p : PartialMachine) (t : Nat) (h : Laws p t)
    (i j : Nat) (s : Low) (ds : List (Digit × Bool)) :
    ∃ i' j' s' ds', Live p (cfg i j s ds) (cfg i' j' s' ds') := by
  cases j with
  | succ j =>
    refine ⟨i+1,j,s,ds,?_⟩
    apply live_exact p (by decide : 0<4)
    simpa only [cfg,rep,List.append_assoc] using h.push (rep W i) (rep V j++low s++enc ds)
  | zero =>
    cases s with
    | d0 =>
      refine ⟨0,i+1,.d1,ds,?_⟩
      have hp := pop_return p t h i (true::false::enc ds)
      have hr := live_prefix p (h.lowZero (rep W i) (enc ds) false) hp
      simpa [cfg,rep,low,List.append_assoc] using hr
    | d2 =>
      refine ⟨0,i+1,.d3,ds,?_⟩
      have hp := pop_return p t h i (true::true::enc ds)
      have hr := live_prefix p (h.lowZero (rep W i) (enc ds) true) hp
      simpa [cfg,rep,low,List.append_assoc] using hr
    | d1 =>
      have hh := join0 (h.lowOne (rep W i) (enc ds))
        (sweepBit p 4 h.erase 2 (rep W i) (true::enc ds))
      refine ⟨0,i,.d2,ds,?_⟩
      have he := e_return p t h i (zeros 2++true::enc ds)
      have hr := live_prefix p hh he
      simpa [cfg,rep,low,zeros,List.append_assoc] using hr
    | d3 =>
      have hh := h.lowThree (rep W i) (enc ds)
      rw [enc_head] at hh
      have h1 : run0 p t (cfg i 0 .d3 ds) = some (carryCfg 3 (rep W i) ds) := hh
      have h2 := sweep_carry p t h 3 (rep W i) ds
      refine ⟨0,i,.d0,inc6 ds,?_⟩
      have he := e_return p t h i (zeros 3++enc (inc6 ds))
      have hr := live_prefix p h1 (live_trans p h2 he)
      simpa [cfg,rep,low,zeros,List.append_assoc] using hr

def Inv (z : Z0) : Prop := ∃ i j s ds, ZEq z (cfg i j s ds)

theorem cover_of_laws (p : PartialMachine) (t : Nat) (h : Laws p t) (B : Nat) :
    Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  apply weighted_never B m
  apply BB6.Agent10F02Correlated.never_of_section p Inv 0 ⟨0,[],[]⟩ rfl _ _ m hm
  · exact ⟨0,0,.d0,[],rfl,stack_blank 1,stack_blank 4⟩
  · intro z hz
    obtain ⟨i,j,s,ds,he⟩ := hz
    obtain ⟨i',j',s',ds',hl⟩ := advance p t h i j s ds
    obtain ⟨n,z',hn,hr,hz'⟩ := live_source p hl (z_symm he)
    exact ⟨n,z',hn,hr,i',j',s',ds',hz'⟩

theorem p0_cover (B : Nat) : Cover (WeightedBound B) p0 := cover_of_laws p0 5 laws0 B
theorem p1_cover (B : Nat) : Cover (WeightedBound B) p1 := cover_of_laws p1 3 laws1 B
#print axioms p0_cover
#print axioms p1_cover
end BB6.Agent10F21Mixed
