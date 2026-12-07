import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent49.Box27D14V19CapCounter
open BB6Coverage BB6Coverage.Agent31Pump

/-! The last D14/D19 literal alternates between one-cell and three-cell terminal caps. -/
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => some (some ⟨true,true,5⟩)
  | 1, false => some (some ⟨true,false,2⟩)
  | 1, true => some (some ⟨true,true,0⟩)
  | 2, false => some (some ⟨false,false,3⟩)
  | 2, true => some (some ⟨false,false,3⟩)
  | 3, false => some (some ⟨false,true,3⟩)
  | 3, true => some (some ⟨true,false,4⟩)
  | 4, false => some (some ⟨true,true,1⟩)
  | 4, true => some (some ⟨false,false,2⟩)
  | 5, false => some (some ⟨true,true,3⟩)
  | _,_ => none

def d0 : List Bool := [true,false,false]
def d1 : List Bool := [true,false,true]
def ones : List Bool := [true,true,true]
def zz : List Bool := [false,false]
def digit (b : Bool) : List Bool := if b then d1 else d0
def stack (k : Nat) : List Bool := rep ones (2*k)++zz
def phase (k : Nat) (R : List Bool) : Z0 := ⟨4,false::stack k,R⟩

inductive Good : List Bool → Prop
  | short : Good [true]
  | long : Good d1
  | single (b : Bool) : Good (digit b++d1)
  | pair (b : Bool) (R : List Bool) : Good R → Good (digit b++d0++R)

theorem first : run0 table 18 ⟨0,[],[]⟩ = some (phase 0 d1) := by rfl

theorem starts (R : List Bool) (h : Good R) : ∃ T, R=true::T := by
  cases h with
  | short => exact ⟨[],rfl⟩
  | long => exact ⟨[false,true],rfl⟩
  | single b => cases b <;> exact ⟨_,rfl⟩
  | pair b R _ => cases b <;> exact ⟨_,rfl⟩

theorem pushAtom (L R : List Bool) :
    run0 table 8 ⟨4,false::L,d1++d0++true::R⟩ =
      some ⟨4,false::(ones++ones++L),true::R⟩ := by rfl

theorem stopAtom (L R : List Bool) :
    run0 table 6 ⟨4,false::L,d0++R⟩ = some ⟨4,true::L,d1++R⟩ := by rfl

theorem shortAtom (L : List Bool) :
    run0 table 6 ⟨4,false::L,[true]⟩ = some ⟨4,true::L,d1⟩ := by rfl

theorem longAtom (L : List Bool) :
    run0 table 8 ⟨4,false::L,d1⟩ = some ⟨4,ones++L,d1⟩ := by rfl

theorem cap2Atom (L : List Bool) :
    run0 table 7 ⟨4,false::L,d1++d1⟩ = some ⟨4,ones++ones++L,[true]⟩ := by rfl

theorem unwindAtom (L R : List Bool) :
    run0 table 3 ⟨4,ones++L,R⟩ = some ⟨4,L,d0++R⟩ := by rfl

theorem normalize (R : List Bool) :
    run0 table 6 ⟨4,true::zz,true::R⟩ = some (phase 0 (true::R)) := by rfl

theorem low2 (R : List Bool) :
    run0 table 12 ⟨4,zz,d0++R⟩ = some (phase 0 (d1++R)) := by rfl

def pad (k : Nat) (R : List Bool) := rep d0 (2*k)++R

theorem padGood (k : Nat) (R : List Bool) (h : Good R) : Good (pad k R) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    unfold pad at *
    rw [show 2*(k+1)=2*k+2 by omega]
    simp only [rep,List.append_assoc]
    exact Good.pair false _ ih

theorem onePad (k : Nat) : Good (d1++pad k d1) := by
  cases k with
  | zero => exact Good.single true
  | succ k =>
    unfold pad
    rw [show 2*(k+1)=2*k+2 by omega]
    simp only [rep,List.append_assoc]
    have H := padGood k (d0++d1) (Good.single false)
    unfold pad at H
    rw [← List.append_assoc,rep_snoc,List.append_assoc] at H
    exact Good.pair true _ H

theorem unwind (n : Nat) (L R : List Bool) :
    run0 table (3*n) ⟨4,rep ones n++L,R⟩ = some ⟨4,L,rep d0 n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have H := join0 (unwindAtom (rep ones n++L) R) (ih (d0++R))
    rw [Nat.mul_succ,Nat.add_comm (3*n) 3]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep d0 n) d0 R,rep_snoc d0 n] using H

theorem one_comm (n : Nat) (L : List Bool) :
    true::(rep ones n++L) = rep ones n++true::L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true::true::true::(true::(rep ones n++L)) =
      true::true::true::(rep ones n++true::L)
    rw [ih]

theorem push (k : Nat) (R : List Bool) (hg : Good R) :
    run0 table 8 (phase k (d1++d0++R)) = some (phase (k+1) R) := by
  obtain ⟨T,rfl⟩ := starts R hg
  unfold phase stack
  rw [show 2*(k+1)=2*k+2 by omega]
  exact pushAtom _ T

theorem finishNormalize (k : Nat) (R : List Bool) :
    run0 table (3*(2*k)+6) ⟨4,true::stack k,d1++R⟩ =
      some (phase 0 (pad k (d1++R))) := by
  unfold stack
  rw [one_comm]
  have H := unwind (2*k) (true::zz) (d1++R)
  have he : ∃ T, pad k (d1++R) = true::T := by
    cases k <;> exact ⟨_,rfl⟩
  obtain ⟨T,he⟩ := he
  change pad k (d1++R)=true::T at he
  change run0 table (3*(2*k)) ⟨4,rep ones (2*k)++true::zz,d1++R⟩ =
    some ⟨4,true::zz,pad k (d1++R)⟩ at H
  rw [he] at H ⊢
  exact join0 H (normalize T)

theorem stopZero (k : Nat) (R : List Bool) :
    run0 table (6+(3*(2*k)+6)) (phase k (d0++R)) =
      some (phase 0 (pad k (d1++R))) :=
  join0 (stopAtom (stack k) R) (finishNormalize k R)

theorem stopShort (k : Nat) :
    run0 table (6+(3*(2*k)+6)) (phase k [true]) =
      some (phase 0 (pad k d1)) := by
  simpa only [phase,List.append_nil] using join0 (shortAtom (stack k)) (finishNormalize k [])

theorem stopLong (k : Nat) :
    run0 table (8+3*(2*k+1)+12) (phase k d1) =
      some (phase 0 (d1++pad k d1)) := by
  have H1 := longAtom (stack k)
  have H2 := unwind (2*k+1) zz d1
  have H3 := low2 (rep d0 (2*k)++d1)
  have H := join0 (join0 H1 H2) (by simpa only [rep,List.append_assoc] using H3)
  exact H

theorem stopCap2 (k : Nat) :
    run0 table (7+3*(2*k+2)+12) (phase k (d1++d1)) =
      some (phase 0 (d1++d0++pad k [true])) := by
  have H1 := cap2Atom (stack k)
  have H2 := unwind (2*k+2) zz [true]
  have H3 := low2 (d0++rep d0 (2*k)++[true])
  have H := join0 (join0 H1 H2) (by simpa only [rep,List.append_assoc] using H3)
  simpa only [phase,pad,List.append_assoc] using H

theorem carry (R : List Bool) (hg : Good R) (k : Nat) :
    ∃ t R', 0<t ∧ Good R' ∧ run0 table t (phase k R) = some (phase 0 R') := by
  induction hg generalizing k with
  | short => exact ⟨6+(3*(2*k)+6),_,by omega,padGood k _ Good.long,stopShort k⟩
  | long => exact ⟨8+3*(2*k+1)+12,_,by omega,onePad k,stopLong k⟩
  | single b =>
    cases b with
    | false => exact ⟨6+(3*(2*k)+6),_,by omega,padGood k _ (Good.single true),stopZero k d1⟩
    | true => exact ⟨7+3*(2*k+2)+12,_,by omega,Good.pair true _ (padGood k _ Good.short),stopCap2 k⟩
  | pair b R hg ih =>
    cases b with
    | false => exact ⟨6+(3*(2*k)+6),_,by omega,padGood k _ (Good.pair true R hg),stopZero k (d0++R)⟩
    | true =>
      obtain ⟨t,R',ht,hg',hr⟩ := ih (k+1)
      exact ⟨8+t,R',by omega,hg',join0 (push k R hg) hr⟩

theorem arbitrary (n : Nat) :
    ∃ t R, n≤t ∧ Good R ∧ run0 table t ⟨0,[],[]⟩ = some (phase 0 R) := by
  induction n with
  | zero => exact ⟨18,d1,by omega,Good.long,first⟩
  | succ n ih =>
    obtain ⟨t,R,ht,hg,hr⟩ := ih
    obtain ⟨a,R',ha,hg',hs⟩ := carry R hg 0
    exact ⟨t+a,R',by omega,hg',join0 hr hs⟩

open BB6Coverage.Agent50Zipper
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,R,ht,hg,hr⟩ := arbitrary n
  have hz : (zrun table t start).map project = some (phase 0 R) :=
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

#print axioms carry
#print axioms arbitrary
#print axioms never
end BB6.Agent49.Box27D14V19CapCounter
