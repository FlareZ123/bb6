import SweepPumping
import Lean.Elab.Tactic.Omega

namespace BB6.Agent36Raw41Child013Leaf48
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨false,true,2⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨true,false,1⟩)
  | _,_ => none

def I : List Bool := [false,true]
def O : List Bool := [false,false]
def four : List Bool := [true,true,true,true]
def right (j : Nat) : List Bool := [true]++rep I j++four

def digits : List Bool → Bool → List Bool
  | [], false => []
  | [], true => [true]
  | b::bs, e => b::false::digits bs e

def B (l : List Bool) (j : Nat) : Z0 := ⟨1,l,right j⟩

/-- The zero-read macro repeatedly drains rightward 01 blocks into 00
blocks. Its entire left suffix remains untouched. -/
theorem sweep_one (L R : List Bool) :
    run0 table 2 ⟨2,[true]++L,I++R⟩ =
      some ⟨2,[true]++O++L,R⟩ := by rfl

theorem finish (L : List Bool) :
    run0 table 3 ⟨2,true::L,four⟩ =
      some (B L 0) := by rfl

theorem push (l : List Bool) (h : l.headD false = false) (j : Nat) :
    run0 table (1+2*j+3) (B l j) =
      some (B (rep O j ++ true::l.tail) 0) := by
  have h0 : run0 table 1 (B l j) =
      some ⟨2,[true,true]++l.tail,rep I j++four⟩ := by
    cases l with
    | nil => rfl
    | cons b bs =>
        cases b with
        | false => rfl
        | true => simp at h
  have h1 := sweepR table 2 [true] [] I O 2 sweep_one j (true::l.tail) four
  have h1' : run0 table (2*j) ⟨2,[true,true]++l.tail,rep I j++four⟩ =
      some ⟨2,[true]++rep O j++true::l.tail,four⟩ := by
    simpa only [List.nil_append,List.cons_append,List.append_assoc] using h1
  exact join0 (join0 h0 h1') (finish (rep O j++true::l.tail))

theorem pop_pair (L : List Bool) (j : Nat) :
    run0 table 2 (B (true::false::L) j) = some (B L (j+1)) := by rfl

theorem pop_end (j : Nat) :
    run0 table 2 (B [true] j) = some (B [] (j+1)) := by rfl

theorem zeros_digits (j : Nat) (bs : List Bool) (e : Bool) :
    rep O j ++ digits bs e = digits (List.replicate j false ++ bs) e := by
  induction j with
  | zero => rfl
  | succ j ih =>
      simpa only [rep,List.replicate_succ,List.cons_append,List.nil_append,digits,List.append_assoc,O] using
        congrArg (fun x => O ++ x) ih

inductive Safe : Z0 → Prop
  | mk (bs : List Bool) (e : Bool) (j : Nat) : Safe (B (digits bs e) j)

theorem closed {z : Z0} (h : Safe z) :
    ∃ t z', 0 < t ∧ run0 table t z = some z' ∧ Safe z' := by
  cases h with
  | mk bs e j =>
      cases bs with
      | nil =>
          cases e with
          | false =>
              have H := push [] (by rfl) j
              have H' : run0 table (1+2*j+3) (B (digits [] false) j) =
                  some (B (digits (List.replicate j false) true) 0) := by
                rw [← List.append_nil (List.replicate j false),← zeros_digits]
                exact H
              exact ⟨_,_,by omega,H',Safe.mk _ true 0⟩
          | true =>
              exact ⟨2,_,by decide,pop_end j,Safe.mk [] false (j+1)⟩
      | cons b bs =>
          cases b with
          | true =>
              exact ⟨2,_,by decide,pop_pair (digits bs e) j,Safe.mk bs e (j+1)⟩
          | false =>
              have H := push (false::false::digits bs e) (by rfl) j
              have H' : run0 table (1+2*j+3) (B (digits (false::bs) e) j) =
                  some (B (digits (List.replicate j false ++ true::bs) e) 0) := by
                rw [← zeros_digits]
                exact H
              exact ⟨_,_,by omega,H',Safe.mk _ e 0⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t z, k ≤ t ∧
      run0 table t ⟨0,[],[]⟩ = some z ∧ Safe z := by
    intro k
    induction k with
    | zero => exact ⟨25,B [false,false] 0,by decide,by rfl,Safe.mk [false] false 0⟩
    | succ k ih =>
        obtain ⟨t,z,ht,hr,hs⟩ := ih
        obtain ⟨s,z',hp,hstep,hs'⟩ := closed hs
        exact ⟨t+s,z',by omega,join0 hr hstep,hs'⟩
  intro n
  obtain ⟨t,c,ht,hr,_⟩ := arbitrary n
  have hz : (zrun table t Agent31Pump.start).map project = some c :=
    (run_project table t Agent31Pump.start).trans hr
  cases h : zrun table t Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
      have H := zrun_sound table m hm t Agent31Pump.start z h
      rw [Agent31Pump.start_embed] at H
      rw [show t=n+(t-n) by omega,run_append] at H
      cases he : run m n blank with
      | none => simp [he] at H
      | some c => rfl

#print axioms closed
#print axioms never
end BB6.Agent36Raw41Child013Leaf48
