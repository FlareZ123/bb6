import SweepPumping
namespace BB6.Agent49.Box27D14V20Counter
open BB6Coverage BB6Coverage.Agent31Pump
set_option maxRecDepth 10000
def table (v : Fin 4) : PartialMachine := fun (q,b) =>
  match v.val, q.val, b with
  | 0, 0, false => some (some ⟨true, true, 1⟩)
  | 0, 0, true => some (some ⟨false, false, 0⟩)
  | 0, 1, false => some (some ⟨true, false, 2⟩)
  | 0, 1, true => none
  | 0, 2, false => some (some ⟨false, false, 3⟩)
  | 0, 2, true => some (some ⟨false, false, 3⟩)
  | 0, 3, false => some (some ⟨false, true, 3⟩)
  | 0, 3, true => some (some ⟨true, true, 4⟩)
  | 0, 4, false => some (some ⟨true, false, 0⟩)
  | 0, 4, true => some (some ⟨true, true, 5⟩)
  | 0, 5, false => some (some ⟨false, true, 1⟩)
  | 0, 5, true => some (some ⟨true, true, 3⟩)
  | 1, 0, false => some (some ⟨true, true, 1⟩)
  | 1, 0, true => some (some ⟨true, true, 3⟩)
  | 1, 1, false => some (some ⟨true, false, 2⟩)
  | 1, 1, true => none
  | 1, 2, false => some (some ⟨false, false, 3⟩)
  | 1, 2, true => some (some ⟨false, false, 3⟩)
  | 1, 3, false => some (some ⟨false, true, 3⟩)
  | 1, 3, true => some (some ⟨true, true, 4⟩)
  | 1, 4, false => some (some ⟨true, false, 5⟩)
  | 1, 4, true => some (some ⟨true, true, 0⟩)
  | 1, 5, false => some (some ⟨false, true, 1⟩)
  | 1, 5, true => some (some ⟨false, false, 5⟩)
  | 2, 0, false => some (some ⟨true, true, 1⟩)
  | 2, 0, true => some (some ⟨false, false, 0⟩)
  | 2, 1, false => some (some ⟨true, false, 2⟩)
  | 2, 1, true => none
  | 2, 2, false => some (some ⟨false, false, 3⟩)
  | 2, 2, true => some (some ⟨false, false, 3⟩)
  | 2, 3, false => some (some ⟨false, true, 3⟩)
  | 2, 3, true => some (some ⟨true, true, 4⟩)
  | 2, 4, false => some (some ⟨true, false, 0⟩)
  | 2, 4, true => some (some ⟨true, true, 5⟩)
  | 2, 5, false => some (some ⟨true, true, 1⟩)
  | 2, 5, true => some (some ⟨true, true, 3⟩)
  | 3, 0, false => some (some ⟨true, true, 1⟩)
  | 3, 0, true => some (some ⟨true, true, 3⟩)
  | 3, 1, false => some (some ⟨true, false, 2⟩)
  | 3, 1, true => none
  | 3, 2, false => some (some ⟨false, false, 3⟩)
  | 3, 2, true => some (some ⟨false, false, 3⟩)
  | 3, 3, false => some (some ⟨false, true, 3⟩)
  | 3, 3, true => some (some ⟨true, true, 4⟩)
  | 3, 4, false => some (some ⟨true, false, 5⟩)
  | 3, 4, true => some (some ⟨true, true, 0⟩)
  | 3, 5, false => some (some ⟨true, true, 1⟩)
  | 3, 5, true => some (some ⟨false, false, 5⟩)
  | _, _, _ => none

def qFront (v : Fin 4) : Fin 6 := if v.val % 2 = 0 then 0 else 5
def front (v : Fin 4) (R : List Bool) : Z0 := ⟨qFront v,[false,false],false::R⟩
inductive Good : List Bool → Prop
  | cap : Good [true]
  | cap2 (b : Bool) : Good [b,true,true]
  | digit (a b : Bool) (R : List Bool) : Good R → Good (a::b::b::R)

theorem first (v : Fin 4) : run0 (table v) 8 ⟨0,[],[]⟩ = some (front v [true]) := by
  revert v
  decide

theorem enter (v : Fin 4) (R : List Bool) :
    run0 (table v) 5 (front v R) = some ⟨3,[true,false,false],R⟩ := by
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hv with rfl|rfl|rfl|rfl <;> rfl

theorem zeroAtom (v : Fin 4) (L R : List Bool) :
    run0 (table v) 3 ⟨3,true::L,false::R⟩ = some ⟨qFront v,L,false::true::R⟩ := by
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hv with rfl|rfl|rfl|rfl <;> rfl

theorem oneAtom (v : Fin 4) (L R : List Bool) :
    run0 (table v) 9 ⟨3,true::L,true::false::false::R⟩ = some ⟨qFront v,L,false::false::true::true::R⟩ := by
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hv with rfl|rfl|rfl|rfl <;> rfl

theorem carryAtom (v : Fin 4) (L R : List Bool) :
    run0 (table v) 3 ⟨3,true::L,true::true::true::R⟩ = some ⟨3,true::true::true::true::L,R⟩ := by
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hv with rfl|rfl|rfl|rfl <;> rfl

theorem unwind (v : Fin 4) (L R : List Bool) :
    run0 (table v) 3 ⟨qFront v,true::true::true::L,false::R⟩ = some ⟨qFront v,L,false::false::false::false::R⟩ := by
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hv with rfl|rfl|rfl|rfl <;> rfl

theorem capAtom (v : Fin 4) (L : List Bool) :
    run0 (table v) 9 ⟨3,true::L,[true]⟩ = some ⟨qFront v,L,[false,false,true,true]⟩ := by
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hv with rfl|rfl|rfl|rfl <;> rfl

theorem cap2Atom (v : Fin 4) (L : List Bool) :
    run0 (table v) 9 ⟨3,true::L,[true,true,true]⟩ = some ⟨qFront v,L,[false,false,false,false,true]⟩ := by
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hv with rfl|rfl|rfl|rfl <;> rfl

theorem carry (v : Fin 4) (R : List Bool) (h : Good R) (L : List Bool) :
    ∃ t R', 0<t ∧ Good R' ∧
      run0 (table v) t ⟨3,true::L,R⟩ = some ⟨qFront v,L,false::R'⟩ := by
  induction h generalizing L with
  | cap =>
    exact ⟨9,_,by decide,Good.cap2 false,capAtom v L⟩
  | cap2 b =>
    cases b with
    | false => exact ⟨3,_,by decide,Good.cap2 true,zeroAtom v L _⟩
    | true => exact ⟨9,_,by decide,Good.digit false false _ Good.cap,cap2Atom v L⟩
  | digit a b R hg ih =>
    cases a with
    | false => exact ⟨3,_,by decide,Good.digit true b R hg,zeroAtom v L _⟩
    | true =>
      cases b with
      | false => exact ⟨9,_,by decide,Good.digit false true R hg,oneAtom v L R⟩
      | true =>
        obtain ⟨t,R',ht,hg',hr⟩ := ih (true::true::true::L)
        exact ⟨3+t+3,_,by omega,Good.digit false false R' hg',
          join0 (join0 (carryAtom v L R) hr) (unwind v L R')⟩

theorem next (v : Fin 4) (R : List Bool) (h : Good R) :
    ∃ t R', 0<t ∧ Good R' ∧ run0 (table v) t (front v R) = some (front v R') := by
  obtain ⟨t,R',ht,hg,hr⟩ := carry v R h [false,false]
  exact ⟨5+t,R',by omega,hg,join0 (enter v R) hr⟩

theorem arbitrary (v : Fin 4) (n : Nat) :
    ∃ t R, n≤t ∧ Good R ∧ run0 (table v) t ⟨0,[],[]⟩ = some (front v R) := by
  induction n with
  | zero => exact ⟨8,_,by omega,Good.cap,first v⟩
  | succ n ih =>
    obtain ⟨t,R,ht,hg,hr⟩ := ih
    obtain ⟨a,R',ha,hg',hs⟩ := next v R hg
    exact ⟨t+a,R',by omega,hg',join0 hr hs⟩

open BB6Coverage.Agent50Zipper

theorem never (v : Fin 4) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,R,ht,hg,hr⟩ := arbitrary v n
  have hz : (zrun (table v) t start).map project = some (front v R) :=
    (run_project (table v) t start).trans hr
  cases h : zrun (table v) t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound (table v) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms next
#print axioms arbitrary
#print axioms never
end BB6.Agent49.Box27D14V20Counter
