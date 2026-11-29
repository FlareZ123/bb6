import Box27D14V03Counter
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D14V03CapCounter
open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent49.Box27D14V03Counter (d0 d1 ones pad stack stack_succ one_comm pad_zero_comm)

/-! The sixth three-bit counter has a second sentinel 1001. A finite
inductive grammar tracks the sentinel phase and requires odd digit length
in the second phase. This excludes all spurious F1 queries. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,4⟩)
  | 2,_ => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨false,true,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,true,1⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,true,3⟩)
  | _,_ => none

def capWord (cap : Bool) : List Bool := if cap then [true,false,false,true] else d1

def enc (cap : Bool) : List Bool → List Bool
  | [] => capWord cap
  | b::ds => (if b then d1 else d0) ++ enc cap ds

def front (cap : Bool) (ds : List Bool) : Z0 := ⟨0,[false,false,false],enc cap ds⟩

inductive Good : Bool → List Bool → Prop
  | nil : Good false []
  | singleton (cap b : Bool) : Good cap [b]
  | pair (cap b : Bool) (ds : List Bool) : Good cap ds → Good cap (b::false::ds)

theorem first : run0 table 18 ⟨0,[],[]⟩ = some (front false []) := by rfl

theorem low (R : List Bool) :
    run0 table 12 ⟨0,[false,false,false],d0++R⟩ =
      some ⟨0,[false,false,false],d1++R⟩ := by rfl

theorem enter (R : List Bool) :
    run0 table 3 ⟨0,[false,false,false],d1++R⟩ =
      some ⟨1,[true,true,true,true,false,false],R⟩ := by rfl

theorem pairAtom (L R : List Bool) :
    run0 table 8 ⟨1,true::L,d0++d1++R⟩ =
      some ⟨1,true::true::true::true::true::true::true::L,R⟩ := by rfl

theorem stopAtom (L R : List Bool) :
    run0 table 11 ⟨1,true::L,d0++d0++R⟩ =
      some ⟨0,true::true::true::true::L,d1++R⟩ := by rfl

theorem blankAtom (L : List Bool) :
    run0 table 5 ⟨1,true::L,[]⟩ = some ⟨0,L,d1⟩ := by rfl

theorem sentinelAtom (L : List Bool) :
    run0 table 7 ⟨1,true::L,d1⟩ = some ⟨0,L,capWord true⟩ := by rfl

theorem sentinel2Atom (L : List Bool) :
    run0 table 11 ⟨1,true::L,capWord true⟩ =
      some ⟨0,true::true::true::true::L,d1⟩ := by rfl

theorem unwindAtom (L R : List Bool) :
    run0 table 3 ⟨0,ones++L,R⟩ = some ⟨0,L,d0++R⟩ := by rfl

theorem norm2 (R : List Bool) :
    run0 table 12 ⟨0,[false,false],d0++R⟩ =
      some ⟨0,[false,false,false],d1++R⟩ := by rfl

theorem norm3 (R : List Bool) :
    run0 table 6 ⟨0,[true,false,false],d0++R⟩ =
      some ⟨0,[false,false,false],d0++R⟩ := by rfl

theorem pad_good (cap : Bool) (k : Nat) (ds : List Bool) (h : Good cap ds) : Good cap (pad k ds) := by
  induction k with
  | zero => exact h
  | succ k ih => exact Good.pair cap false (pad k ds) ih

theorem enc_pad (cap : Bool) (k : Nat) (ds : List Bool) :
    enc cap (pad k ds) = rep d0 (2*k) ++ enc cap ds := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega]
    simp only [pad,enc,Bool.false_eq_true,ite_false,rep,List.append_assoc,ih]

theorem unwind (n : Nat) (L R : List Bool) :
    run0 table (3*n) ⟨0,rep ones n++L,R⟩ =
      some ⟨0,L,rep d0 n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := unwindAtom (rep ones n++L) R
    have h2 := ih (d0++R)
    have H := join0 h1 h2
    rw [Nat.mul_succ,Nat.add_comm (3*n) 3]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep d0 n) d0 R,rep_snoc d0 n] using H

theorem pushPair (k : Nat) (R : List Bool) :
    run0 table 8 ⟨1,stack k,d0++d1++R⟩ =
      some ⟨1,stack (k+1),R⟩ := by
  rw [stack_succ]
  unfold stack
  simpa only [rep,ones,List.append_assoc,List.cons_append,List.nil_append] using
    pairAtom (true::true::rep [true,true,true] (2*k)++[true,false,false]) R

theorem stopPair (k : Nat) (R : List Bool) :
    run0 table (11) ⟨1,stack k,d0++d0++R⟩ =
      some ⟨0,rep ones (2*k+2)++[true,false,false],d1++R⟩ := by
  unfold stack
  simpa only [rep,ones,List.append_assoc,List.cons_append,List.nil_append] using
    stopAtom (true::true::rep [true,true,true] (2*k)++[true,false,false]) R

theorem stopBlank (k : Nat) :
    run0 table 5 ⟨1,stack k,[]⟩ =
      some ⟨0,rep ones (2*k+1)++[false,false],d1⟩ := by
  have hs : stack k = true::(rep ones (2*k+1)++[false,false]) :=
    (one_comm (2*k+1) [false,false]).symm
  rw [hs]
  exact blankAtom _

theorem stopSentinel (k : Nat) :
    run0 table 7 ⟨1,stack k,d1⟩ =
      some ⟨0,rep ones (2*k+1)++[false,false],capWord true⟩ := by
  have hs : stack k = true::(rep ones (2*k+1)++[false,false]) :=
    (one_comm (2*k+1) [false,false]).symm
  rw [hs]
  exact sentinelAtom _

theorem stopSentinel2 (k : Nat) :
    run0 table 11 ⟨1,stack k,capWord true⟩ =
      some ⟨0,rep ones (2*k+2)++[true,false,false],d1⟩ := by
  unfold stack
  simpa only [rep,ones,List.append_assoc,List.cons_append,List.nil_append] using
    sentinel2Atom (true::true::rep [true,true,true] (2*k)++[true,false,false])

theorem good_true_pad (cap : Bool) (k : Nat) : Good cap (true::pad k []) := by
  cases k with
  | zero => exact Good.singleton cap true
  | succ k =>
    apply Good.pair cap true
    rw [pad_zero_comm]
    exact pad_good cap k [false] (Good.singleton cap false)

theorem finishBlank (k : Nat) :
    ∃ t cap ds, 0<t ∧ Good cap ds ∧
      run0 table t ⟨1,stack k,[]⟩ = some (front cap ds) := by
  have h1 := stopBlank k
  have h2 := unwind (2*k+1) [false,false] d1
  have h3 := norm2 (rep d0 (2*k)++d1)
  have H := join0 (join0 h1 h2) (by
    simpa only [rep,List.append_assoc] using h3)
  refine ⟨5+3*(2*k+1)+12,false,true::pad k [],by omega,good_true_pad false k,?_⟩
  simpa only [front,enc,enc_pad,Bool.true_eq,ite_true,List.append_assoc,capWord,
    Bool.false_eq_true,ite_false] using H

theorem finishSentinel (k : Nat) :
    ∃ t cap ds, 0<t ∧ Good cap ds ∧
      run0 table t ⟨1,stack k,d1⟩ = some (front cap ds) := by
  have h1 := stopSentinel k
  have h2 := unwind (2*k+1) [false,false] (capWord true)
  have h3 := norm2 (rep d0 (2*k)++capWord true)
  have H := join0 (join0 h1 h2) (by
    simpa only [rep,List.append_assoc] using h3)
  refine ⟨7+3*(2*k+1)+12,true,true::pad k [],by omega,good_true_pad true k,?_⟩
  simpa only [front,enc,enc_pad,Bool.true_eq,ite_true,List.append_assoc] using H

theorem finishSentinel2 (k : Nat) :
    ∃ t cap ds, 0<t ∧ Good cap ds ∧
      run0 table t ⟨1,stack k,capWord true⟩ = some (front cap ds) := by
  have h1 := stopSentinel2 k
  have h2 := unwind (2*k+2) [true,false,false] d1
  have h3 := norm3 (rep d0 (2*k+1)++d1)
  have H := join0 (join0 h1 h2) (by
    simpa only [rep,List.append_assoc] using h3)
  refine ⟨11+3*(2*k+2)+6,false,pad (k+1) [],by omega,pad_good _ _ _ Good.nil,?_⟩
  simpa only [front,enc_pad,enc,rep,List.append_assoc,capWord,Bool.false_eq_true,
    ite_false,show 2*(k+1)=2*k+2 by omega] using H

theorem finishCap (k : Nat) (cap : Bool) :
    ∃ t cap' ds, 0<t ∧ Good cap' ds ∧
      run0 table t ⟨1,stack k,capWord cap⟩ = some (front cap' ds) := by
  cases cap
  · exact finishSentinel k
  · exact finishSentinel2 k

theorem finishStop (k : Nat) (cap : Bool) (ds : List Bool) (hg : Good cap (true::ds)) :
    ∃ t cap' ds', 0<t ∧ Good cap' ds' ∧
      run0 table t ⟨1,stack k,d0++d0++enc cap ds⟩ = some (front cap' ds') := by
  have h1 := stopPair k (enc cap ds)
  have h2 := unwind (2*k+2) [true,false,false] (d1++enc cap ds)
  have h3 := norm3 (rep d0 (2*k+1)++d1++enc cap ds)
  have H := join0 (join0 h1 h2) (by
    simpa only [rep,List.append_assoc] using h3)
  refine ⟨11+3*(2*k+2)+6,cap,pad (k+1) (true::ds),by omega,
    pad_good _ _ _ hg,?_⟩
  simpa only [front,enc_pad,enc,rep,Bool.true_eq,ite_true,List.append_assoc,
    show 2*(k+1)=2*k+2 by omega] using H

theorem carry (cap : Bool) (ds : List Bool) (h : Good cap ds) (k : Nat) :
    ∃ t cap' ds', 0<t ∧ Good cap' ds' ∧
      run0 table t ⟨1,stack k,d0++enc cap ds⟩ = some (front cap' ds') := by
  induction h generalizing k with
  | nil =>
    obtain ⟨t,cap',ds',ht,hg,hr⟩ := finishBlank (k+1)
    exact ⟨8+t,cap',ds',by omega,hg,by
      simpa only [enc,capWord,Bool.false_eq_true,ite_false,List.append_nil] using
        join0 (pushPair k []) hr⟩
  | singleton cap b =>
    cases b with
    | false => exact finishStop k cap [] (Good.singleton cap true)
    | true =>
      obtain ⟨t,cap',ds',ht,hg,hr⟩ := finishCap (k+1) cap
      exact ⟨8+t,cap',ds',by omega,hg,join0 (pushPair k (capWord cap)) hr⟩
  | pair cap b ds hg ih =>
    cases b with
    | false =>
      simpa only [enc,Bool.false_eq_true,ite_false,List.append_assoc] using
        finishStop k cap (false::ds) (Good.pair cap true ds hg)
    | true =>
      obtain ⟨t,cap',ds',ht,hg',hr⟩ := ih (k+1)
      exact ⟨8+t,cap',ds',by omega,hg',by
        simpa only [enc,Bool.true_eq,Bool.false_eq_true,ite_true,ite_false,List.append_assoc] using
          join0 (pushPair k (d0++enc cap ds)) hr⟩

theorem next (cap : Bool) (ds : List Bool) (hg : Good cap ds) :
    ∃ t cap' ds', 0<t ∧ Good cap' ds' ∧ run0 table t (front cap ds) = some (front cap' ds') := by
  cases hg with
  | nil =>
    obtain ⟨t,cap',ds',ht,hg,hr⟩ := finishBlank 0
    exact ⟨3+t,cap',ds',by omega,hg,join0 (enter []) hr⟩
  | singleton cap b =>
    cases b with
    | false => exact ⟨12,cap,[true],by decide,Good.singleton cap true,low (capWord cap)⟩
    | true =>
      obtain ⟨t,cap',ds',ht,hg,hr⟩ := finishCap 0 cap
      exact ⟨3+t,cap',ds',by omega,hg,join0 (enter (capWord cap)) hr⟩
  | pair cap b ds hg =>
    cases b with
    | false => exact ⟨12,cap,true::false::ds,by decide,Good.pair cap true ds hg,low (d0++enc cap ds)⟩
    | true =>
      obtain ⟨t,cap',ds',ht,hg',hr⟩ := carry cap ds hg 0
      exact ⟨3+t,cap',ds',by omega,hg',join0 (enter (d0++enc cap ds)) hr⟩

theorem arbitrary (n : Nat) :
    ∃ t cap ds, n≤t ∧ Good cap ds ∧ run0 table t ⟨0,[],[]⟩ = some (front cap ds) := by
  induction n with
  | zero => exact ⟨18,false,[],by omega,Good.nil,first⟩
  | succ n ih =>
    obtain ⟨t,cap,ds,ht,hg,hr⟩ := ih
    obtain ⟨a,cap',ds',ha,hg',hs⟩ := next cap ds hg
    exact ⟨t+a,cap',ds',by omega,hg',join0 hr hs⟩

open BB6Coverage.Agent50Zipper

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,cap,ds,ht,hg,hr⟩ := arbitrary n
  have hz : (zrun table t start).map project = some (front cap ds) :=
    (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms next
#print axioms arbitrary
#print axioms never
end BB6.Agent49.Box27D14V03CapCounter
