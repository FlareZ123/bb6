import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent29D122EFrameCounters
open BB6Coverage BB6Coverage.Agent31Pump

/-- Exact variants: A1/B1 = 0RB/0RA, 0RB/0RB, 1LD/0RB, 1LE/0RB. -/
inductive V where
  | bra | brb | ald | ale

def p (v : V) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some (match v with
    | .bra | .brb => ⟨false,true,1⟩
    | .ald => ⟨true,false,3⟩
    | .ale => ⟨true,false,4⟩))
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some (match v with
    | .bra => ⟨false,true,0⟩
    | _ => ⟨false,true,1⟩))
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => none
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,true,4⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨true,false,3⟩)
  | _,_ => none

def z0 : List Bool := [false,false,false,false,false]
def z1 : List Bool := [true,true,false,false,false]
def z2 : List Bool := [false,false,true,true,false]
def z3 : List Bool := [true,true,true,true,true]
def short1 : List Bool := [true,true,false]

def Lblock : V → List Bool
  | .bra | .brb => [false,false,true,false,false]
  | _ => z0

def Rblock : V → List Bool
  | .bra | .brb => z1
  | _ => z0

def Cdigit : V → List Bool
  | .bra | .brb => z2
  | _ => z3

def ccost : V → Nat
  | .bra | .brb => 9
  | _ => 5

def rcost : V → Nat
  | .bra | .brb => 7
  | _ => 5

def root (R : List Bool) : Z0 := ⟨4,[false,true,true],false::R⟩
def B (v : V) (k : Nat) (R : List Bool) : Z0 :=
  ⟨1,true::(rep (Lblock v) k++[true,true]),true::R⟩
def D (v : V) (k : Nat) (R : List Bool) : Z0 :=
  ⟨3,rep (Lblock v) k++[true,true],false::false::R⟩

theorem entry (v : V) : run0 (p v) 6 ⟨0,[],[]⟩ = some (root []) := by cases v <;> rfl

theorem begin (v : V) (R : List Bool) :
    run0 (p v) 8 (root R) = some (B v 0 R) := by cases v <;> rfl

theorem carry (v : V) (k : Nat) (R : List Bool) :
    run0 (p v) (ccost v) (B v k (Cdigit v++R)) = some (B v (k+1) R) := by cases v <;> rfl

theorem pre_nil (v : V) (k : Nat) : run0 (p v) 11 (B v k []) = some (D v k short1) := by
  cases v <;> rfl

theorem pre_short1 (v : V) (k : Nat) :
    run0 (p v) 15 (B v k short1) = some (D v k z2) := by cases v <;> rfl

theorem pre0 (v : V) (k : Nat) (R : List Bool) :
    run0 (p v) 11 (B v k (z0++R)) = some (D v k (z1++R)) := by cases v <;> rfl

theorem pre1 (v : V) (k : Nat) (R : List Bool) :
    run0 (p v) 15 (B v k (z1++R)) = some (D v k (z2++R)) := by cases v <;> rfl

def V4 (b : Bool) : V := if b then .ale else .ald
def V2 (b : Bool) : V := if b then .brb else .bra

def pc2 (b : Bool) : Nat := if b then 13 else 15

theorem pre2 (b : Bool) (k : Nat) (R : List Bool) :
    run0 (p (V4 b)) (pc2 b) (B (V4 b) k (z2++R)) = some (D (V4 b) k (z3++R)) := by
  cases b <;> rfl

theorem reset_one (v : V) (L R : List Bool) :
    run0 (p v) (rcost v) ⟨3,Lblock v++L,false::false::R⟩ =
    some ⟨3,L,false::false::(Rblock v++R)⟩ := by cases v <;> rfl

theorem reset (v : V) (k : Nat) (R : List Bool) :
    run0 (p v) (rcost v*k+1) (D v k R) = some (root (rep (Rblock v) k++R)) := by
  have h := sweepL (p v) 3 [] [false,false] (Lblock v) (Rblock v) (rcost v)
    (by intro L R; exact reset_one v L R) k [true,true] R
  have h' : run0 (p v) (rcost v*k) (D v k R) =
      some ⟨3,[true,true],false::false::(rep (Rblock v) k++R)⟩ := by
    simpa only [D,List.nil_append,List.cons_append] using h
  have e : run0 (p v) 1 ⟨3,[true,true],false::false::(rep (Rblock v) k++R)⟩ =
      some (root (rep (Rblock v) k++R)) := by cases v <;> rfl
  exact join0 h' e

def Live (v : V) (a b : Z0) : Prop := ∃ t, 0 < t ∧ run0 (p v) t a = some b

theorem live_of_run {v : V} {a b : Z0} {t : Nat} (ht : 0 < t)
    (h : run0 (p v) t a = some b) : Live v a b := ⟨t,ht,h⟩

theorem live_join {v : V} {a b c : Z0} (h : Live v a b) (g : Live v b c) : Live v a c := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨u,hu,g⟩ := g
  exact ⟨t+u,by omega,join0 h g⟩

theorem live_reset {v : V} {k : Nat} {I O : List Bool} {t : Nat} (ht : 0 < t)
    (h : run0 (p v) t (B v k I) = some (D v k O)) :
    Live v (B v k I) (root (rep (Rblock v) k++O)) :=
  live_join (live_of_run ht h) (live_of_run (by omega) (reset v k O))

theorem rep_more (P : List Bool) (n : Nat) (R : List Bool) :
    rep P (n+1)++R = rep P n++(P++R) := by
  change (P++rep P n)++R = _
  rw [← rep_snoc P n, List.append_assoc]

/-- Quadruple digits, least significant first; leading high zero is allowed. -/
inductive Quad where
  | zero | one | two | three
  | d0 : Quad → Quad
  | d1 : Quad → Quad
  | d2 : Quad → Quad
  | d3 : Quad → Quad

def enc4 : Quad → List Bool
  | .zero => []
  | .one => short1
  | .two => z2
  | .three => z3
  | .d0 q => z0++enc4 q
  | .d1 q => z1++enc4 q
  | .d2 q => z2++enc4 q
  | .d3 q => z3++enc4 q

def inc4 : Quad → Quad
  | .zero => .one
  | .one => .two
  | .two => .three
  | .three => .d0 .one
  | .d0 q => .d1 q
  | .d1 q => .d2 q
  | .d2 q => .d3 q
  | .d3 q => .d0 (inc4 q)

theorem step4 (b : Bool) (q : Quad) (k : Nat) :
    Live (V4 b) (B (V4 b) k (enc4 q)) (root (rep z0 k++enc4 (inc4 q))) := by
  have rb : Rblock (V4 b) = z0 := by cases b <;> rfl
  have cd : Cdigit (V4 b) = z3 := by cases b <;> rfl
  have cc : ccost (V4 b) = 5 := by cases b <;> rfl
  have pc : 0 < pc2 b := by cases b <;> decide
  induction q generalizing k with
  | zero => simpa only [enc4,inc4,rb] using live_reset (by omega) (pre_nil (V4 b) k)
  | one => simpa only [enc4,inc4,rb] using live_reset (by omega) (pre_short1 (V4 b) k)
  | two => simpa only [enc4,inc4,rb,List.append_nil] using live_reset pc (pre2 b k [])
  | three =>
    have h := carry (V4 b) k []
    rw [cd,cc,List.append_nil] at h
    have h' := live_join (live_of_run (by omega) h) (live_reset (by omega) (pre_nil (V4 b) (k+1)))
    simpa only [enc4,inc4,rb,rep_more] using h'
  | d0 q => simpa only [enc4,inc4,rb] using live_reset (by omega) (pre0 (V4 b) k (enc4 q))
  | d1 q => simpa only [enc4,inc4,rb] using live_reset (by omega) (pre1 (V4 b) k (enc4 q))
  | d2 q => simpa only [enc4,inc4,rb] using live_reset pc (pre2 b k (enc4 q))
  | d3 q ih =>
    have h := carry (V4 b) k (enc4 q)
    rw [cd,cc] at h
    have h' := live_join (live_of_run (by omega) h) (ih (k+1))
    simpa only [enc4,inc4,rep_more] using h'

/-- Bijective binary digits 1 and 2. The high digit 1 has short encoding. -/
def enc2 : List Bool → List Bool
  | [] => []
  | [false] => short1
  | false::x::xs => z1++enc2 (x::xs)
  | true::xs => z2++enc2 xs

def inc2 : List Bool → List Bool
  | [] => [false]
  | false::xs => true::xs
  | true::xs => false::inc2 xs

theorem inc2_nonempty (xs : List Bool) : inc2 xs ≠ [] := by cases xs with
  | nil => simp [inc2]
  | cons b xs => cases b <;> simp [inc2]

theorem enc2_inc_carry (xs : List Bool) : enc2 (false::inc2 xs) = z1++enc2 (inc2 xs) := by
  cases h : inc2 xs with
  | nil => exact False.elim (inc2_nonempty xs h)
  | cons b ys => rfl

theorem step2 (b : Bool) (xs : List Bool) (k : Nat) :
    Live (V2 b) (B (V2 b) k (enc2 xs)) (root (rep z1 k++enc2 (inc2 xs))) := by
  have rb : Rblock (V2 b) = z1 := by cases b <;> rfl
  have cd : Cdigit (V2 b) = z2 := by cases b <;> rfl
  have cc : ccost (V2 b) = 9 := by cases b <;> rfl
  induction xs generalizing k with
  | nil => simpa only [enc2,inc2,rb] using live_reset (by omega) (pre_nil (V2 b) k)
  | cons x xs ih =>
    cases x with
    | false =>
      cases xs with
      | nil => simpa only [enc2,inc2,rb,List.append_nil] using live_reset (by omega) (pre_short1 (V2 b) k)
      | cons y ys => simpa only [enc2,inc2,rb] using live_reset (by omega) (pre1 (V2 b) k (enc2 (y::ys)))
    | true =>
      have h := carry (V2 b) k (enc2 xs)
      rw [cd,cc] at h
      have h' := live_join (live_of_run (by omega) h) (ih (k+1))
      simpa only [enc2,inc2,enc2_inc_carry,rep_more] using h'

theorem root4 (b : Bool) (q : Quad) :
    Live (V4 b) (root (enc4 q)) (root (enc4 (inc4 q))) :=
  live_join (live_of_run (by omega) (begin (V4 b) (enc4 q))) (step4 b q 0)

theorem root2 (b : Bool) (xs : List Bool) :
    Live (V2 b) (root (enc2 xs)) (root (enc2 (inc2 xs))) :=
  live_join (live_of_run (by omega) (begin (V2 b) (enc2 xs))) (step2 b xs 0)

/-- A positive macro return for each element of an infinite inductive chain
    implies original blank-start nonhalting, without choosing macro clocks. -/
theorem never_of_live {v : V} (family : Nat → Z0)
    (first : run0 (p v) 6 ⟨0,[],[]⟩ = some (family 0))
    (grow : ∀ n, Live v (family n) (family (n+1)))
    (m : Machine) (hm : compatible (p v) m) : NeverHalts m := by
  have arb : ∀ n, ∃ t, n ≤ t ∧ run0 (p v) t ⟨0,[],[]⟩ = some (family n) := by
    intro n
    induction n with
    | zero => exact ⟨6,by omega,first⟩
    | succ n ih =>
      obtain ⟨t,ht,h⟩ := ih
      obtain ⟨u,hu,g⟩ := grow n
      exact ⟨t+u,by omega,join0 h g⟩
  intro n
  obtain ⟨t,ht,h⟩ := arb n
  have hz : (Agent50Zipper.zrun (p v) t start).map project = some (family n) :=
    (run_project (p v) t start).trans h
  cases he : Agent50Zipper.zrun (p v) t start with
  | none => simp [he] at hz
  | some w =>
    have H := Agent50Zipper.zrun_sound (p v) m hm t start w he
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he' : run m n blank with
    | none => simp [he'] at H
    | some c => rfl

def iter4 : Nat → Quad
  | 0 => .zero
  | n+1 => inc4 (iter4 n)
def iter2 : Nat → List Bool
  | 0 => []
  | n+1 => inc2 (iter2 n)

theorem never4 (b : Bool) (m : Machine) (hm : compatible (p (V4 b)) m) : NeverHalts m :=
  never_of_live (fun n => root (enc4 (iter4 n))) (entry (V4 b)) (fun n => root4 b (iter4 n)) m hm

theorem never2 (b : Bool) (m : Machine) (hm : compatible (p (V2 b)) m) : NeverHalts m :=
  never_of_live (fun n => root (enc2 (iter2 n))) (entry (V2 b)) (fun n => root2 b (iter2 n)) m hm

#print axioms step4
#print axioms step2
#print axioms never4
#print axioms never2
end BB6.Agent29D122EFrameCounters
