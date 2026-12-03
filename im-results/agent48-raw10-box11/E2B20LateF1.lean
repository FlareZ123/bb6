import SweepPumping
import Box11BranchCore

namespace BB6.Agent48LateF1
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent49Box6 BB6.Agent48Box11Branch
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def codes : Array Nat := #[8,21,11,20,17,13,11,13,2,22,20,25]

def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,5⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,4⟩)
  | 2,false => some (some ⟨false,false,4⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,false,3⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,true,4⟩)
  | _,_ => none

theorem table_eq : table = fromCodes codes := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt; omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl

/-- Each n encodes a left run of n+1 ones followed by zero. -/
def left : List Nat → List Bool
  | [] => []
  | n::ns => true :: (rep [true] n ++ false :: left ns)

def out : List Nat → List Bool
  | [] => []
  | n::ns => out ns ++ (true :: false :: rep [false] n)

def weight : List Nat → Nat
  | [] => 0
  | n::ns => n+2+weight ns

theorem out_len (ns : List Nat) : (out ns).length = weight ns := by
  have hl : ∀ n : Nat, (rep [false] n).length = n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [rep,ih]
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [out,weight,ih,hl]; omega

theorem sweepD (n : Nat) (L R : List Bool) :
    run0 table (n+1) ⟨3,rep [true] n ++ false::L,R⟩ =
      some ⟨2,L,true::(rep [false] n ++ R)⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    change run0 table (n+1) ⟨3,rep [true] n ++ false::L,false::R⟩ = _
    have h := ih (false::R)
    have hr : rep [false] n ++ false::R = rep [false] (n+1) ++ R := by
      simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using
        congrArg (fun x : List Bool => x ++ R) (rep_snoc [false] n)
    rw [← hr]
    exact h

theorem sweepC (n : Nat) (L R : List Bool) :
    run0 table (n+2) ⟨2,true::(rep [true] n ++ false::L),R⟩ =
      some ⟨2,L,(true::false::rep [false] n) ++ R⟩ := by
  change run0 table (n+1) ⟨3,rep [true] n ++ false::L,false::R⟩ = _
  have h := sweepD n L (false::R)
  have hr : rep [false] n ++ false::R = false::(rep [false] n ++ R) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      congrArg (fun x : List Bool => x ++ R) (rep_snoc [false] n)
  rw [hr] at h
  exact h

theorem sweep (ns : List Nat) (R : List Bool) :
    run0 table (weight ns+2) ⟨2,left ns,R⟩ =
      some ⟨0,[false,false],out ns ++ R⟩ := by
  induction ns generalizing R with
  | nil => rfl
  | cons n ns ih =>
    have h := join0 (sweepC n (left ns) R) (ih ((true::false::rep [false] n) ++ R))
    simpa only [left,out,weight,Nat.add_assoc,List.append_assoc] using h

inductive Phase where
  | a | b | e | f
  deriving DecidableEq, Repr

def frame (q : Phase) (ns : List Nat) (s : List Bool) : Z0 :=
  let b := s.headD false
  let r := s.tail
  match q with
  | .a => ⟨0,b::false::left ns,r⟩
  | .b => ⟨1,b::true::false::left ns,r⟩
  | .e => ⟨4,b::left ns,r⟩
  | .f => ⟨5,b::false::left ns,r⟩

theorem a0 (ns : List Nat) (s : List Bool) (hb : s.headD false = false) :
    run0 table 1 (frame .a ns s) = some (frame .b ns s.tail) := by
  cases s with
  | nil => rfl
  | cons b r => cases b <;> first | rfl | simp at hb

theorem a1 (n : Nat) (ns : List Nat) (s : List Bool) (hb : s.headD false = true) :
    run0 table 3 (frame .a (n::ns) s) = some (frame .a ((n+1)::ns) s.tail) := by
  cases s with
  | nil => simp at hb
  | cons b r => cases b <;> first | rfl | simp at hb

theorem b1 (ns : List Nat) (s : List Bool) (hb : s.headD false = true) :
    run0 table 1 (frame .b ns s) = some (frame .e (1::ns) s.tail) := by
  cases s with
  | nil => simp at hb
  | cons b r => cases b <;> first | rfl | simp at hb

theorem e0 (ns : List Nat) (s : List Bool) (hb : s.headD false = false) :
    run0 table 1 (frame .e ns s) = some (frame .a ns s.tail) := by
  cases s with
  | nil => rfl
  | cons b r => cases b <;> first | rfl | simp at hb

theorem e1 (ns : List Nat) (s : List Bool) (hb : s.headD false = true) :
    run0 table 1 (frame .e ns s) = some (frame .f ns s.tail) := by
  cases s with
  | nil => simp at hb
  | cons b r => cases b <;> first | rfl | simp at hb

theorem f0 (ns : List Nat) (s : List Bool) (hb : s.headD false = false) :
    run0 table 1 (frame .f ns s) = some (frame .e (0::ns) s.tail) := by
  cases s with
  | nil => rfl
  | cons b r => cases b <;> first | rfl | simp at hb

theorem b0 (ns : List Nat) (s : List Bool) (hb : s.headD false = false) :
    run0 table (weight ns+5) (frame .b ns s) =
      some (frame .a [] (false::(out ns ++ [true,false,true] ++ s.tail))) := by
  have h : run0 table 3 (frame .b ns s) =
      some ⟨2,left ns,[true,false,true] ++ s.tail⟩ := by
    cases s with
    | nil => rfl
    | cons b r => cases b <;> first | rfl | simp at hb
  have g := join0 h (sweep ns ([true,false,true] ++ s.tail))
  simpa only [show 3+(weight ns+2)=weight ns+5 by omega,frame,left,List.headD_cons,List.tail_cons,List.append_assoc] using g

inductive Outcome where
  | reset (time : Nat) (stream : List Bool)
  | hole (time : Nat)
  | invalid
  deriving DecidableEq, Repr

def advance (k : Nat) : Outcome → Outcome
  | .reset t s => .reset (k+t) s
  | .hole t => .hole (k+t)
  | .invalid => .invalid

/-- Exact ordinary time, with implicit blank bits supplied by headD. -/
def scan : Nat → Phase → List Nat → List Bool → Outcome
  | 0,_,_,_ => .invalid
  | fuel+1,q,ns,s =>
    match q,s.headD false with
    | .a,false => advance 1 (scan fuel .b ns s.tail)
    | .a,true => match ns with
      | [] => .invalid
      | n::rest => advance 3 (scan fuel .a ((n+1)::rest) s.tail)
    | .b,false => .reset (weight ns+5) (false::(out ns ++ [true,false,true] ++ s.tail))
    | .b,true => advance 1 (scan fuel .e (1::ns) s.tail)
    | .e,false => advance 1 (scan fuel .a ns s.tail)
    | .e,true => advance 1 (scan fuel .f ns s.tail)
    | .f,false => advance 1 (scan fuel .e (0::ns) s.tail)
    | .f,true => .hole 0

def Means (z : Z0) : Outcome → Prop
  | .reset t s => run0 table t z = some (frame .a [] s)
  | .hole t => ∃ a : Z0, run0 table t z = some a ∧ a.q=5 ∧ a.l.headD false=true
  | .invalid => True

theorem advance_sound {a b : Z0} {k : Nat} {o : Outcome}
    (h : run0 table k a = some b) (g : Means b o) :
    Means a (advance k o) := by
  cases o with
  | invalid => trivial
  | reset t s => exact join0 h g
  | hole t =>
    obtain ⟨z,hz,hq,hl⟩ := g
    exact ⟨z,join0 h hz,hq,hl⟩

theorem scan_sound (fuel : Nat) (q : Phase) (ns : List Nat) (s : List Bool) :
    Means (frame q ns s) (scan fuel q ns s) := by
  induction fuel generalizing q ns s with
  | zero => trivial
  | succ fuel ih =>
    cases q with
    | a =>
      cases hb : s.headD false with
      | false =>
        simp only [scan,hb]
        exact advance_sound (a0 ns s hb) (ih .b ns s.tail)
      | true =>
        cases ns with
        | nil => simp only [scan,hb]; trivial
        | cons n ns =>
          simp only [scan,hb]
          exact advance_sound (a1 n ns s hb) (ih .a ((n+1)::ns) s.tail)
    | b =>
      cases hb : s.headD false with
      | false =>
        simp only [scan,hb]
        exact b0 ns s hb
      | true =>
        simp only [scan,hb]
        exact advance_sound (b1 ns s hb) (ih .e (1::ns) s.tail)
    | e =>
      cases hb : s.headD false with
      | false =>
        simp only [scan,hb]
        exact advance_sound (e0 ns s hb) (ih .a ns s.tail)
      | true =>
        simp only [scan,hb]
        exact advance_sound (e1 ns s hb) (ih .f ns s.tail)
    | f =>
      cases hb : s.headD false with
      | false =>
        simp only [scan,hb]
        exact advance_sound (f0 ns s hb) (ih .e (0::ns) s.tail)
      | true =>
        simp only [scan,hb]
        exact ⟨frame .f ns s,rfl,rfl,by simpa only [frame,List.headD_cons] using hb⟩

theorem seed : run0 table 6 ⟨0,[],[]⟩ = some (frame .a [] [false,true,false,true]) := by rfl

#print axioms table_eq
#print axioms sweep
#print axioms scan_sound
#print axioms seed
end BB6.Agent48LateF1
