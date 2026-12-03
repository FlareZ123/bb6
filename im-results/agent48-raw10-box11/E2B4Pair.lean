import SweepPumping
import Box11BranchCore

namespace BB6.Agent48E2B4Pair
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent49Box6 BB6.Agent48Box11Branch
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def table (alt : Bool) : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,true,5⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,if alt then 1 else 3⟩)
  | 5,false => some (some ⟨false,true,3⟩)
  | 5,true => some (some ⟨false,true,4⟩)
  | _,_ => none

abbrev X : List Bool := [false,true]
abbrev Y : List Bool := [true,false]
abbrev O (n : Nat) : List Bool := rep [true] n
def A (l r : List Bool) : Z0 := ⟨0,l,r⟩
def C (l r : List Bool) : Z0 := ⟨2,l,r⟩
def F (l r : List Bool) : Z0 := ⟨5,l,r⟩
def Lones (b : Nat) : List Bool := [false] ++ O b ++ [false]
def fs (b j : Nat) (R : List Bool) : Z0 := F (Lones b) (rep Y j ++ R)
def as (j : Nat) (R : List Bool) : Z0 := A [false,false] (rep Y j ++ R)
def cs (a b : Nat) : Z0 := A ([false,false] ++ rep X a ++ O b ++ [false]) []
def Reach (alt : Bool) (a b : Z0) : Prop := ∃ t, run0 (table alt) t a = some b
theorem reachJoin {alt : Bool} {a b c : Z0} (h : Reach alt a b) (g : Reach alt b c) :
    Reach alt a c := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨k,hk⟩ := g
  exact ⟨n+k,join0 hn hk⟩

theorem rep_add (P : List Bool) (n k : Nat) :
    rep P (n+k) = rep P n ++ rep P k := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem rot1 (n : Nat) (L : List Bool) :
    [true] ++ rep X n ++ L = rep Y n ++ [true] ++ L := by
  simpa only [X,Y,List.append_assoc,List.cons_append,List.nil_append] using
    congrArg (fun w : List Bool => w ++ L) (rotate true [false] n)

theorem rot0end (n : Nat) (L : List Bool) :
    [false] ++ rep Y n ++ [true] ++ L = rep X (n+1) ++ L := by
  have h := congrArg (fun w : List Bool => w ++ [true] ++ L) (rotate false [true] n)
  have he : rep X n ++ [false,true] = rep X (n+1) := by
    simpa only [rep] using rep_snoc X n
  simpa only [X,Y,List.append_assoc,List.cons_append,List.nil_append,← List.append_assoc (rep X n) [false,true] L,he] using h

theorem pair_ones (j : Nat) : rep [true,true] j = O (2*j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2*(j+1)=2*j+2 by omega]
    simp only [rep,ih,List.append_assoc,List.cons_append,List.nil_append]

theorem c_sweep (alt : Bool) (n : Nat) (L R : List Bool) :
    run0 (table alt) (2*n) (C (rep Y n ++ L) R) = some (C L (rep Y n ++ R)) := by
  simpa only [C,List.nil_append,List.append_assoc] using
    (sweepL (table alt) 2 [] [] Y Y 2 (by intro L R; cases alt <;> rfl) n L R)

theorem f_sweep (alt : Bool) (n : Nat) (L R : List Bool) :
    run0 (table alt) (2*n) (F ([false] ++ L) (rep Y n ++ R)) =
      some (F ([false] ++ rep Y n ++ L) R) := by
  simpa only [F,List.nil_append,List.append_assoc] using
    (sweepR (table alt) 5 [false] [] Y Y 2 (by intro L R; cases alt <;> rfl) n L R)

theorem a_sweep (alt : Bool) (n : Nat) (L R : List Bool) :
    run0 (table alt) (2*n) (A ([false] ++ L) (rep Y n ++ R)) =
      some (A ([false] ++ O (2*n) ++ L) R) := by
  simpa only [A,List.nil_append,List.append_assoc,pair_ones] using
    (sweepR (table alt) 0 [false] [] Y [true,true] 2 (by intro L R; cases alt <;> rfl) n L R)

theorem init (alt : Bool) (a b : Nat) :
    run0 (table alt) (2*a+9) (cs (a+2) (b+1)) =
      some (fs (b+1) (a+1) [false,true,false,true]) := by
  have h0 : run0 (table alt) 7 (cs (a+2) (b+1)) =
      some (C ([true] ++ rep X a ++ O (b+1) ++ [false]) [true,false,false,true,false,true]) := by
    cases alt <;> simp only [cs,rep,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  have hrot : [true] ++ rep X a ++ O (b+1) ++ [false] = rep Y a ++ [true] ++ O (b+1) ++ [false] := by
    simpa only [List.append_assoc] using rot1 a (O (b+1) ++ [false])
  rw [hrot] at h0
  have h1 := c_sweep alt a ([true] ++ O (b+1) ++ [false]) [true,false,false,true,false,true]
  have h2 : run0 (table alt) 2
      (C ([true] ++ O (b+1) ++ [false]) (rep Y a ++ [true,false,false,true,false,true])) =
      some (F (Lones (b+1)) (rep Y a ++ [true,false,false,true,false,true])) := by
    cases alt <;> simp only [Lones,rep,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  simp only [List.append_assoc] at h0 h1 h2
  have H := join0 (join0 h0 h1) h2
  have hr : rep Y a ++ [true,false,false,true,false,true] = rep Y (a+1) ++ [false,true,false,true] := by
    simpa only [rep,Y,List.append_assoc,List.cons_append,List.nil_append] using
      congrArg (fun w : List Bool => w ++ [false,true,false,true]) (rep_snoc Y a)
  rw [hr] at H
  simpa only [fs,show 7+2*a+2=2*a+9 by omega] using H

/-- Return from the right sweep, shifting one bit into the right reservoir. -/
theorem back (alt : Bool) (a : Nat) (L R : List Bool) :
    run0 (table alt) (4*a+7) (F ([false] ++ L) (rep Y (a+1) ++ [false] ++ R)) =
      some (C L (rep Y (a+1) ++ [false,true] ++ R)) := by
  have h0 := f_sweep alt (a+1) L ([false] ++ R)
  have h1 : run0 (table alt) 5
      (F ([false] ++ rep Y (a+1) ++ L) ([false] ++ R)) =
      some (C (rep Y a ++ L) ([true,false,false,true] ++ R)) := by
    cases alt <;> simp only [rep,Y,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  have h2 := c_sweep alt a L ([true,false,false,true] ++ R)
  have H := join0 (join0 h0 h1) h2
  have hr : rep Y a ++ ([true,false,false,true] ++ R) = rep Y (a+1) ++ [false,true] ++ R := by
    simpa only [rep,Y,List.append_assoc,List.cons_append,List.nil_append] using
      congrArg (fun w : List Bool => w ++ [false,true] ++ R) (rep_snoc Y a)
  rw [hr] at H
  simpa only [List.append_assoc,show 2*(a+1)+5+2*a=4*a+7 by omega] using H

theorem one (alt : Bool) (a b : Nat) (R : List Bool) :
    run0 (table alt) (4*a+9) (fs (b+2) (a+1) ([false] ++ R)) =
      some (fs (b+1) (a+1) ([false,true] ++ R)) := by
  have h0 := back alt a (O (b+2) ++ [false]) R
  have h1 : run0 (table alt) 2 (C (O (b+2) ++ [false]) (rep Y (a+1) ++ [false,true] ++ R)) =
      some (F (Lones (b+1)) (rep Y (a+1) ++ [false,true] ++ R)) := by
    cases alt <;> simp only [Lones,rep,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  have H := join0 h0 h1
  simpa only [fs,Lones,List.append_assoc,show 4*a+7+2=4*a+9 by omega] using H

theorem last (alt : Bool) (a : Nat) (R : List Bool) :
    run0 (table alt) (4*a+11) (fs 1 (a+1) ([false] ++ R)) =
      some (as (a+2) ([false,true] ++ R)) := by
  have h0 := back alt a [true,false] R
  have h1 : run0 (table alt) 4 (C [true,false] (rep Y (a+1) ++ [false,true] ++ R)) =
      some (as (a+2) ([false,true] ++ R)) := by
    cases alt <;> simp only [as,rep,Y,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  have H := join0 h0 h1
  simpa only [fs,Lones,rep,List.append_assoc,List.cons_append,List.nil_append,show 4*a+7+4=4*a+11 by omega] using H

theorem drain (alt : Bool) (a b : Nat) (R : List Bool) :
    Reach alt (fs (b+1) (a+1) ([false] ++ R))
      (as (a+2) ([false] ++ O (b+1) ++ R)) := by
  induction b generalizing R with
  | zero => exact ⟨4*a+11,last alt a R⟩
  | succ b ih =>
    have h0 := one alt a b R
    have h1 := ih ([true] ++ R)
    have H := reachJoin ⟨_,h0⟩ h1
    have hr : [false] ++ O (b+1) ++ ([true] ++ R) = [false] ++ O (b+2) ++ R := by
      have hh := congrArg (fun w : List Bool => [false] ++ w ++ R) (rep_snoc [true] (b+1))
      simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using hh
    rw [hr] at H
    simpa only [show b+1+1=b+2 by omega] using H

theorem drainWith (alt : Bool) (a b k : Nat) (R : List Bool) :
    Reach alt (fs (b+1) (a+1) ([false] ++ O k ++ R))
      (as (a+2) ([false] ++ O (b+1+k) ++ R)) := by
  have H := drain alt a b (O k ++ R)
  simpa only [rep_add,List.append_assoc] using H

theorem prepare (alt : Bool) (a b : Nat) (R : List Bool) :
    Reach alt (as (a+1) ([false] ++ O (b+1) ++ R))
      (fs (2*(a+1)) 0 (O (b+2) ++ R)) := by
  have h0 := a_sweep alt (a+1) [false] ([false] ++ O (b+1) ++ R)
  have h1 : run0 (table alt) 4 (A (Lones (2*(a+1))) ([false] ++ O (b+1) ++ R)) =
      some (fs (2*(a+1)) 0 (O (b+2) ++ R)) := by
    cases alt <;> simp only [fs,Lones,show 2*(a+1)=2*a+2 by omega,rep,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  refine ⟨2*(a+1)+4,?_⟩
  exact join0 h0 h1

theorem triple (alt : Bool) (j b : Nat) (R : List Bool) :
    run0 (table alt) (4*j+9) (fs (b+2) j ([true,true,true] ++ R)) =
      some (fs (b+1) (j+2) R) := by
  have h0 := f_sweep alt j (O (b+2) ++ [false]) ([true,true,true] ++ R)
  have h1 : run0 (table alt) 5 (F ([false] ++ rep Y j ++ O (b+2) ++ [false]) ([true,true,true] ++ R)) =
      some (C (rep Y (j+1) ++ O (b+2) ++ [false]) ([true,false] ++ R)) := by
    cases alt <;> simp only [rep,Y,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  have h2 := c_sweep alt (j+1) (O (b+2) ++ [false]) ([true,false] ++ R)
  have h3 : run0 (table alt) 2 (C (O (b+2) ++ [false]) (rep Y (j+2) ++ R)) =
      some (fs (b+1) (j+2) R) := by
    cases alt <;> simp only [fs,Lones,rep,Y,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  have hr : rep Y (j+1) ++ ([true,false] ++ R) = rep Y (j+2) ++ R := by
    simpa only [rep,Y,List.append_assoc,List.cons_append,List.nil_append] using
      congrArg (fun w : List Bool => w ++ R) (rep_snoc Y (j+1))
  rw [hr] at h2
  simp only [List.append_assoc] at h0 h1 h2 h3
  have H := join0 (join0 (join0 h0 h1) h2) h3
  simpa only [fs,Lones,List.append_assoc,show 2*j+5+2*(j+1)+2=4*j+9 by omega] using H

theorem drain3 (alt : Bool) (j b n : Nat) (R : List Bool) :
    Reach alt (fs (b+n+1) j (O (3*n) ++ R)) (fs (b+1) (j+2*n) R) := by
  induction n generalizing j with
  | zero => exact ⟨0,by simp [fs,rep,run0]⟩
  | succ n ih =>
    have h0 := triple alt j (b+n) (O (3*n) ++ R)
    have h1 := ih (j+2)
    have H := reachJoin ⟨_,h0⟩ h1
    rw [show b+(n+1)+1=b+n+2 by omega,show 3*(n+1)=3*n+3 by omega,
      show j+2*(n+1)=j+2+2*n by omega]
    simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using H

theorem finish (alt : Bool) (j b : Nat) :
    Reach alt (fs (b+1) j [true,true]) (cs (j+2) b) := by
  have h0 := f_sweep alt j (O (b+1) ++ [false]) [true,true]
  have h1 : run0 (table alt) 4 (F ([false] ++ rep Y j ++ O (b+1) ++ [false]) [true,true]) =
      some (A ([false,false,false,true,false] ++ rep Y j ++ [true] ++ O b ++ [false]) []) := by
    cases alt <;> simp only [rep,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
  have he : [false,false,false,true,false] ++ rep Y j ++ [true] ++ O b ++ [false] =
      [false,false] ++ rep X (j+2) ++ O b ++ [false] := by
    have H := rot0end j (O b ++ [false])
    simpa only [rep,X,List.append_assoc,List.cons_append,List.nil_append] using
      congrArg (fun w : List Bool => [false,false,false,true] ++ w) H
  rw [he] at h1
  refine ⟨2*j+4,?_⟩
  simp only [List.append_assoc] at h0 h1
  simpa only [fs,Lones,cs,List.append_assoc] using join0 h0 h1

def base (n : Nat) : Z0 := cs (2*n+2) (3*n+1)

theorem seed (alt : Bool) : run0 (table alt) 348 ⟨0,[],[]⟩ = some (base 2) := by
  cases alt <;> rfl

theorem growth (alt : Bool) (n : Nat) :
    ∃ t, 0<t ∧ run0 (table alt) t (base n) = some (base (n+1)) := by
  have h0 := init alt (2*n) (3*n)
  have h1 : Reach alt (fs (3*n+1) (2*n+1) [false,true,false,true])
      (as (2*n+2) ([false] ++ O (3*n+2) ++ [false,true])) := by
    simpa only [show O 1 = [true] by rfl,List.append_assoc,List.cons_append,List.nil_append,show 3*n+1+1=3*n+2 by omega] using drainWith alt (2*n) (3*n) 1 [false,true]
  have h2 := prepare alt (2*n+1) (3*n+1) [false,true]
  have h3 : Reach alt (fs (2*(2*n+2)) 0 (O (3*n+3) ++ [false,true]))
      (fs (3*n+3) (2*n+2) [false,true]) := by
    simpa only [show 3*n+2+(n+1)+1=2*(2*n+2) by omega,show 3*(n+1)=3*n+3 by omega,
      show 0+2*(n+1)=2*n+2 by omega,show 3*n+2+1=3*n+3 by omega] using drain3 alt 0 (3*n+2) (n+1) [false,true]
  have h4 : Reach alt (fs (3*n+3) (2*n+2) [false,true])
      (as (2*n+3) ([false] ++ O (3*n+4))) := by
    simpa only [show O 1 = [true] by rfl,List.append_assoc,List.cons_append,List.nil_append,List.append_nil,show 3*n+2+1=3*n+3 by omega,show 3*n+2+1+1=3*n+4 by omega,
      show 2*n+1+1=2*n+2 by omega,show 2*n+1+2=2*n+3 by omega] using drainWith alt (2*n+1) (3*n+2) 1 []
  have h5 : Reach alt (as (2*n+3) ([false] ++ O (3*n+4)))
      (fs (2*(2*n+3)) 0 (O (3*n+5))) := by
    simpa only [List.append_nil,show 2*n+2+1=2*n+3 by omega,
      show 3*n+3+1=3*n+4 by omega,show 3*n+3+2=3*n+5 by omega] using prepare alt (2*n+2) (3*n+3) []
  have h6 : Reach alt (fs (2*(2*n+3)) 0 (O (3*n+5)))
      (fs (3*n+5) (2*n+2) [true,true]) := by
    have H := drain3 alt 0 (3*n+4) (n+1) [true,true]
    have hr : O (3*(n+1)) ++ [true,true] = O (3*n+5) := by
      change rep [true] (3*(n+1)) ++ [true,true] = rep [true] (3*n+5)
      rw [show 3*n+5=3*(n+1)+2 by omega,rep_add]
      rfl
    simpa only [hr,show 3*n+4+(n+1)+1=2*(2*n+3) by omega,
      show 3*n+4+1=3*n+5 by omega,show 0+2*(n+1)=2*n+2 by omega] using H
  have h7 : Reach alt (fs (3*n+5) (2*n+2) [true,true]) (base (n+1)) := by
    have H := finish alt (2*n+2) (3*n+4)
    rw [show 3*n+4+1=3*n+5 by omega] at H
    simpa only [base,show 2*n+2+2=2*(n+1)+2 by omega,
      show 3*n+4=3*(n+1)+1 by omega] using H
  have h2' : Reach alt (as (2*n+2) ([false] ++ O (3*n+2) ++ [false,true]))
      (fs (2*(2*n+2)) 0 (O (3*n+3) ++ [false,true])) := by
    simpa only [show 2*n+1+1=2*n+2 by omega,show 3*n+1+1=3*n+2 by omega,
      show 3*n+1+2=3*n+3 by omega] using h2
  obtain ⟨t,ht⟩ := reachJoin (reachJoin (reachJoin (reachJoin (reachJoin (reachJoin h1 h2') h3) h4) h5) h6) h7
  exact ⟨2*(2*n)+9+t,by omega,join0 h0 ht⟩

theorem table_eq (alt : Bool) : table alt = fromCodes #[8,25,11,4,17,13,11,24,2,if alt then 5 else 13,14,18] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt; omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> cases alt <;> rfl

theorem never (alt : Bool) (m : Machine)
    (hm : compatible (fromCodes #[8,25,11,4,17,13,11,24,2,if alt then 5 else 13,14,18]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  have arbitrary : ∀ k, ∃ t j, k ≤ t ∧ run0 (table alt) t ⟨0,[],[]⟩ = some (base j) := by
    intro k
    induction k with
    | zero => exact ⟨348,2,by omega,seed alt⟩
    | succ k ih =>
      obtain ⟨t,j,ht,hr⟩ := ih
      obtain ⟨v,hv,hn⟩ := growth alt j
      exact ⟨t+v,j+1,by omega,join0 hr hn⟩
  intro n
  obtain ⟨t,j,ht,hr⟩ := arbitrary n
  have hz : (zrun (table alt) t start).map project = some (base j) :=
    (run_project (table alt) t start).trans hr
  cases h : zrun (table alt) t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound (table alt) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    change (run m n BB6Coverage.blank).bind (run m (t-n)) = some (embed z) at H
    cases he : run m n BB6Coverage.blank with
    | none => rw [he] at H; contradiction
    | some c => rfl

theorem never13 (m : Machine) (hm : compatible (fromCodes #[8,25,11,4,17,13,11,24,2,13,14,18]) m) : NeverHalts m := never false m hm
theorem never5 (m : Machine) (hm : compatible (fromCodes #[8,25,11,4,17,13,11,24,2,5,14,18]) m) : NeverHalts m := never true m hm
#print axioms growth
#print axioms never13
#print axioms never5
end BB6.Agent48E2B4Pair
