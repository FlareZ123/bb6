import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30ZeroRELDLate118D1LE
open BB6Coverage BB6Coverage.Agent31Pump
open BB6Coverage.Agent50Zipper (zrun zrun_sound embed)

-- Raw30 / ZeroRE / 1LD discovery row 118, D1=1LE. Only F0 remains unassigned.
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,false,3⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,false,2⟩)
  | _,_ => none

def entry (w L : List Bool) : Z0 := ⟨1,w.headD false::L,w.tail⟩
def Ret (k : Nat) (q : Fin 6) (w v : List Bool) : Prop :=
  ∀ L : List Bool, run0 table k (entry w L) = some ⟨q,L,v⟩

theorem ret1 (X : List Bool) : Ret 1 1 (true::X) (false::X) := by
  intro L; rfl

theorem ret001 (X : List Bool) : Ret 5 4 (false::false::true::X) (true::true::true::X) := by
  intro L; rfl

theorem ret010 (X : List Bool) : Ret 5 1 (false::true::false::X) (false::true::true::X) := by
  intro L; rfl

theorem ret000 (X Y : List Bool) (k : Nat)
    (h : Ret k 1 (false::true::X) (false::Y)) :
    Ret (4+k) 1 (false::false::false::X) (false::false::Y) := by
  intro L
  have a : run0 table 3 (entry (false::false::false::X) L) =
      some (entry (false::true::X) (true::L)) := by rfl
  have b := h (true::L)
  have c : run0 table 1 ⟨1,true::L,false::Y⟩ =
      some ⟨1,L,false::false::Y⟩ := by rfl
  rw [show 4+k=3+k+1 by omega]
  exact join0 (join0 a b) c

theorem ret0111 (X Y : List Bool) (k : Nat)
    (h : Ret k 1 (false::true::true::X) (false::Y)) :
    Ret (8+k) 1 (false::true::true::true::X) (false::false::Y) := by
  intro L
  have a : run0 table 7 (entry (false::true::true::true::X) L) =
      some (entry (false::true::true::X) (true::L)) := by rfl
  have b := h (true::L)
  have c : run0 table 1 ⟨1,true::L,false::Y⟩ =
      some ⟨1,L,false::false::Y⟩ := by rfl
  rw [show 8+k=7+k+1 by omega]
  exact join0 (join0 a b) c

theorem ret0110 (X Y : List Bool) (k : Nat) (h : Ret k 1 X (false::Y)) :
    Ret (16+k) 1 (false::true::true::false::X) (false::false::false::true::true::Y) := by
  intro L
  have a : run0 table 4 (entry (false::true::true::false::X) L) =
      some (entry X (true::true::false::true::L)) := by cases X <;> rfl
  have b := h (true::true::false::true::L)
  have c : run0 table 12 ⟨1,true::true::false::true::L,false::Y⟩ =
      some ⟨1,L,false::false::false::true::true::Y⟩ := by rfl
  rw [show 16+k=4+k+12 by omega]
  exact join0 (join0 a b) c

-- Crucial escape from the nested exceptional return. The recursive input is
-- one bit shorter than 0110001X, despite the all-ones local expansion.
theorem retExceptional (X Y : List Bool) (k : Nat)
    (h : Ret k 1 (false::true::true::true::true::true::X) (false::Y)) :
    Ret (16+k) 1 (false::true::true::false::false::false::true::X) (false::false::Y) := by
  intro L
  have a : run0 table 15 (entry (false::true::true::false::false::false::true::X) L) =
      some (entry (false::true::true::true::true::true::X) (true::L)) := by rfl
  have b := h (true::L)
  have c : run0 table 1 ⟨1,true::L,false::Y⟩ =
      some ⟨1,L,false::false::Y⟩ := by rfl
  rw [show 16+k=15+k+1 by omega]
  exact join0 (join0 a b) c

def Good (w : List Bool) : Prop :=
  ∃ k : Nat, ∃ Y : List Bool, 0<k ∧ Ret k 1 w (false::Y)
def Exceptional (w : List Bool) : Prop := ∃ X : List Bool, w = false::false::true::X

theorem goodNil : Good [] := ⟨9,[false,true,true],by decide,by intro L; rfl⟩
theorem good0 : Good [false] := ⟨9,[false,true,true],by decide,by intro L; rfl⟩
theorem good00 : Good [false,false] := ⟨9,[false,true,true],by decide,by intro L; rfl⟩
theorem good01 : Good [false,true] := ⟨5,[true,true],by decide,by intro L; rfl⟩
theorem good011 : Good [false,true,true] :=
  ⟨25,[false,false,true,true,false,true,true],by decide,by intro L; rfl⟩

-- Strong return completeness on all finite-support tape words, not just
-- words observed on the particular blank trajectory.
theorem returnComplete (n : Nat) (w : List Bool) (hw : w.length ≤ n) :
    Good w ∨ Exceptional w := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => exact Or.inl goodNil
    | cons b X => simp at hw
  | succ n ih =>
    match w with
    | [] => exact Or.inl goodNil
    | true::X => exact Or.inl ⟨1,X,by decide,ret1 X⟩
    | [false] => exact Or.inl good0
    | [false,false] => exact Or.inl good00
    | [false,true] => exact Or.inl good01
    | [false,true,true] => exact Or.inl good011
    | false::false::true::X => exact Or.inr ⟨X,rfl⟩
    | false::true::false::X =>
      exact Or.inl ⟨5,true::true::X,by decide,ret010 X⟩
    | false::false::false::X =>
      have h := ih (false::true::X) (by simp only [List.length_cons] at hw ⊢; omega)
      rcases h with h | h
      · obtain ⟨k,Y,hk,hr⟩ := h
        exact Or.inl ⟨4+k,false::Y,by omega,ret000 X Y k hr⟩
      · obtain ⟨Z,hz⟩ := h
        simp at hz
    | false::true::true::true::X =>
      have h := ih (false::true::true::X) (by simp only [List.length_cons] at hw ⊢; omega)
      rcases h with h | h
      · obtain ⟨k,Y,hk,hr⟩ := h
        exact Or.inl ⟨8+k,false::Y,by omega,ret0111 X Y k hr⟩
      · obtain ⟨Z,hz⟩ := h
        simp at hz
    | false::true::true::false::X =>
      have h := ih X (by simp only [List.length_cons] at hw; omega)
      rcases h with h | h
      · obtain ⟨k,Y,hk,hr⟩ := h
        exact Or.inl ⟨16+k,false::false::true::true::Y,by omega,ret0110 X Y k hr⟩
      · obtain ⟨Z,hz⟩ := h
        subst X
        have h := ih (false::true::true::true::true::true::Z)
          (by simp only [List.length_cons] at hw ⊢; omega)
        rcases h with h | h
        · obtain ⟨k,Y,hk,hr⟩ := h
          exact Or.inl ⟨16+k,false::Y,by omega,retExceptional Z Y k hr⟩
        · obtain ⟨U,hu⟩ := h
          simp at hu

theorem blankReturn {k : Nat} {q : Fin 6} {R v : List Bool}
    (h : Ret k q (false::R) v) (hk : 0<k) :
    run0 table k ⟨1,[],R⟩ = some ⟨q,[],v⟩ := by
  cases k with
  | zero => omega
  | succ k => exact h []

-- Every right word admits a positive assigned-only return to a fresh B blank
-- on the left. The exceptional E return takes two extra left moves.
theorem boundary (R : List Bool) :
    ∃ k : Nat, ∃ v : List Bool, 0<k ∧ run0 table k ⟨1,[],R⟩ = some ⟨1,[],v⟩ := by
  rcases returnComplete (false::R).length (false::R) (by omega) with h | h
  · obtain ⟨k,Y,hk,hr⟩ := h
    exact ⟨k,false::Y,hk,blankReturn hr hk⟩
  · obtain ⟨X,hx⟩ := h
    have hr : Ret 5 4 (false::R) (true::true::true::X) := by
      rw [hx]; exact ret001 X
    have h1 := blankReturn hr (by decide)
    have h2 : run0 table 2 ⟨4,[],true::true::true::X⟩ =
        some ⟨1,[],true::true::true::true::true::X⟩ := by rfl
    exact ⟨7,true::true::true::true::true::X,by decide,join0 h1 h2⟩

theorem seed : run0 table 11 ⟨0,[],[]⟩ = some ⟨1,[],[false,false,false,true,true]⟩ := by decide

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t : Nat, ∃ R : List Bool, k ≤ t ∧
      run0 table t ⟨0,[],[]⟩ = some ⟨1,[],R⟩ := by
    intro k
    induction k with
    | zero => exact ⟨11,[false,false,false,true,true],by omega,seed⟩
    | succ k ih =>
      obtain ⟨t,R,ht,hr⟩ := ih
      obtain ⟨u,v,hu,hv⟩ := boundary R
      exact ⟨t+u,v,by omega,join0 hr hv⟩
  intro n
  obtain ⟨t,R,ht,hr⟩ := arbitrary n
  have hz : (zrun table t start).map project = some ⟨1,[],R⟩ :=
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

#print axioms returnComplete
#print axioms boundary
#print axioms never
end BB6.Agent32Raw30ZeroRELDLate118D1LE
