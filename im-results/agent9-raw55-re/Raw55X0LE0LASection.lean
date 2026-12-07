import Raw55X0LE0LACommon
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent25Raw55Section
open BB6Coverage BB6Coverage.Agent31Pump

/-- A core starts at A scanning 0, with right word 0::x. It
    finishes at E just to its left, leaving the arbitrary left tail
    unread. The final E0 move at the blank boundary gives right word
    0::y. All cost witnesses are positive. -/
def Ret (t : PartialMachine) (x y : List Bool) : Prop :=
  ∃ k : Nat, 0 < k ∧ ∀ L : List Bool,
    run0 t k ⟨0,false::L,false::x⟩ = some ⟨4,L,y⟩

def Safe (R : List Bool → List Bool → Prop) : Nat → List Bool → Prop
  | 0,_ => True
  | n+1,x => ∃ y, R x y ∧ Safe R n y

theorem safe_map (R S : List Bool → List Bool → Prop)
    (f : List Bool → List Bool)
    (lift : ∀ x y, R x y → S (f x) (f y))
    (n : Nat) (x : List Bool) (h : Safe R n x) : Safe S n (f x) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨y,hxy,hy⟩ := h
    exact ⟨f y,lift x y hxy,ih y hy⟩

theorem safe_mono (R : List Bool → List Bool → Prop)
    (m n : Nat) (x : List Bool) (hle : n ≤ m) (h : Safe R m x) : Safe R n x := by
  induction m generalizing n x with
  | zero =>
    cases n with
    | zero => trivial
    | succ n => omega
  | succ m ih =>
    cases n with
    | zero => trivial
    | succ n =>
      obtain ⟨y,hxy,hy⟩ := h
      exact ⟨y,hxy,ih n y (by omega) hy⟩

def p (x : List Bool) : List Bool := false::true::false::x
def one (x : List Bool) : List Bool := true::false::x
def three (x : List Bool) : List Bool := false::false::true::false::x
def four (x : List Bool) : List Bool := false::false::false::true::false::x

def frame (x : List Bool) : Z0 := ⟨0,[],false::x⟩

/-- E0 is the finishing blank-boundary move. A0 and E0 are given
    explicitly, so the lemma does not assume any other table slot. -/
theorem ret_run (t : PartialMachine)
    (hA : t (0,false) = some (some ⟨true,true,1⟩))
    (hE : t (4,false) = some (some ⟨false,false,0⟩))
    {x y : List Bool} (hxy : Ret t x y) :
    ∃ k, 0 < k ∧ run0 t k (frame x) = some (frame y) := by
  obtain ⟨k,hk,h⟩ := hxy
  have h1 : run0 t k (frame x) = some ⟨4,[],y⟩ := by
    cases k with
    | zero => omega
    | succ k => exact h []
  have h2 : run0 t 1 ⟨4,[],y⟩ = some (frame y) := by
    simp [run0,step0,move0,hE,frame]
  exact ⟨k+1,by omega,join0 h1 h2⟩

theorem safe_run (t : PartialMachine)
    (hA : t (0,false) = some (some ⟨true,true,1⟩))
    (hE : t (4,false) = some (some ⟨false,false,0⟩))
    (n : Nat) (x : List Bool) (h : Safe (Ret t) n x) :
    ∃ k, n ≤ k ∧ ∃ y, run0 t k (frame x) = some (frame y) := by
  induction n generalizing x with
  | zero => exact ⟨0,by omega,x,rfl⟩
  | succ n ih =>
    obtain ⟨y,hxy,hy⟩ := h
    obtain ⟨k,hk,hr⟩ := ret_run t hA hE hxy
    obtain ⟨j,hj,z,hz⟩ := ih y hy
    exact ⟨k+j,by omega,z,join0 hr hz⟩

open BB6Coverage.Agent50Zipper

/-- Finite-path amplification suffices for original-source nonhalting;
    no choice of an infinite return sequence is required. -/
theorem never_of_safe (t : PartialMachine)
    (hA : t (0,false) = some (some ⟨true,true,1⟩))
    (hE : t (4,false) = some (some ⟨false,false,0⟩))
    (entry : Nat) (x : List Bool)
    (seed : run0 t entry ⟨0,[],[]⟩ = some (frame x))
    (safe : ∀ n, Safe (Ret t) n x)
    (m : Machine) (hm : compatible t m) : NeverHalts m := by
  intro n
  obtain ⟨k,hk,y,hr⟩ := safe_run t hA hE n x (safe n)
  have hh := join0 seed hr
  have hz : (zrun t (entry+k) BB6Coverage.Agent31Pump.start).map project =
      some (frame y) :=
    (run_project t (entry+k) BB6Coverage.Agent31Pump.start).trans hh
  cases h : zrun t (entry+k) BB6Coverage.Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound t m hm (entry+k) BB6Coverage.Agent31Pump.start z h
    rw [start_embed] at H
    rw [show entry+k=n+(entry+k-n) by omega,run_append] at H
    cases he : run m n blank with
    | none =>
      change (run m n blank).bind (run m (entry+k-n)) = some (embed z) at H
      rw [he] at H
      contradiction
    | some c => rfl

#print axioms safe_map
#print axioms safe_mono
#print axioms never_of_safe
end BB6.Agent25Raw55Section
