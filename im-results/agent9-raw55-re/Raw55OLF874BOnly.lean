import Raw55OLF874Macro

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9Raw55OLF874BOnly
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent9Raw55OLF874Macro
open BB6Coverage.Agent50Zipper

def B (L R : List Bool) : Z0 := ⟨1,L,R⟩
def D (L R : List Bool) : Z0 := ⟨3,L,R⟩
def alt := [false,true]
def revAlt := [true,false]

theorem pair_step (L R : List Bool) :
    run0 table 2 (D (true::L) (alt++R)) =
      some (D (true::revAlt++L) R) := by rfl

theorem pair_sweep (n : Nat) (L R : List Bool) :
    run0 table (2*n) (D (true::L) (rep alt n++R)) =
      some (D (true::rep revAlt n++L) R) := by
  exact sweepR table 3 [true] [] alt revAlt 2 pair_step n L R

theorem return00 (L R : List Bool) :
    run0 table 8 (B (false::L) (false::false::R)) =
      some (B (true::true::true::L) R) := by rfl

theorem return1 (n : Nat) (x : Bool) (L R : List Bool) :
    run0 table (6+2*n) (B (false::L) (alt++rep alt n++[true,x]++R)) =
      some (B ([x,true,true]++rep revAlt n++[false,true]++L) R) := by
  have a : run0 table 2 (B (false::L) (alt++rep alt n++[true,x]++R)) =
      some (D (true::false::true::L) (rep alt n++[true,x]++R)) := by rfl
  have b := pair_sweep n (false::true::L) ([true,x]++R)
  have c : run0 table 4 (D (true::rep revAlt n++[false,true]++L) ([true,x]++R)) =
      some (B ([x,true,true]++rep revAlt n++[false,true]++L) R) := by
    cases x <;> rfl
  simp only [List.append_assoc] at a b c ⊢
  have h := join0 (join0 a b) c
  rw [show 2+2*n+4=6+2*n by omega] at h
  exact h

theorem return00x (n : Nat) (x : Bool) (L R : List Bool) :
    run0 table (9+2*n) (B (false::L) (alt++rep alt n++[false,false,x]++R)) =
      some (B ([x,true,true,false]++rep revAlt n++[false,true]++L) R) := by
  have a : run0 table 2 (B (false::L) (alt++rep alt n++[false,false,x]++R)) =
      some (D (true::false::true::L) (rep alt n++[false,false,x]++R)) := by rfl
  have b := pair_sweep n (false::true::L) ([false,false,x]++R)
  have c : run0 table 7 (D (true::rep revAlt n++[false,true]++L) ([false,false,x]++R)) =
      some (B ([x,true,true,false]++rep revAlt n++[false,true]++L) R) := by
    cases x <;> rfl
  simp only [List.append_assoc] at a b c ⊢
  have h := join0 (join0 a b) c
  rw [show 2+2*n+7=9+2*n by omega] at h
  exact h

theorem right_shape (r : List Bool) :
    (∃ n x R, r++[false,false,false] = rep alt n++[true,x]++R) ∨
    (∃ n x R, r++[false,false,false] = rep alt n++[false,false,x]++R) := by
  cases r with
  | nil => exact Or.inr ⟨0,false,[],rfl⟩
  | cons a r =>
    cases a with
    | true =>
      cases r with
      | nil => exact Or.inl ⟨0,false,[false,false],rfl⟩
      | cons x r => exact Or.inl ⟨0,x,r++[false,false,false],rfl⟩
    | false =>
      cases r with
      | nil => exact Or.inr ⟨0,false,[false],rfl⟩
      | cons b r =>
        cases b with
        | false =>
          cases r with
          | nil => exact Or.inr ⟨0,false,[false,false],rfl⟩
          | cons x r => exact Or.inr ⟨0,x,r++[false,false,false],rfl⟩
        | true =>
          rcases right_shape r with ⟨n,x,R,h⟩ | ⟨n,x,R,h⟩
          · refine Or.inl ⟨n+1,x,R,?_⟩
            simpa only [rep,List.append_assoc,List.cons_append,alt,List.nil_append] using congrArg (fun z => alt++z) h
          · refine Or.inr ⟨n+1,x,R,?_⟩
            simpa only [rep,List.append_assoc,List.cons_append,alt,List.nil_append] using congrArg (fun z => alt++z) h
termination_by r.length
decreasing_by simp <;> omega

def BClosed (P : List Bool → List Bool → Prop) : Prop :=
  (∀ L R, P (true::true::L) R → P L (alt++R)) ∧
  (∀ L R, P (true::false::true::L) R → P L ([false,false,false]++R)) ∧
  (∀ L R, P (true::false::false::L) R → P (false::true::true::L) R) ∧
  (∀ L R, P (false::L) (false::false::R) → P (true::true::true::L) R) ∧
  (∀ n x L R, P (false::L) (alt++rep alt n++[true,x]++R) →
    P ([x,true,true]++rep revAlt n++[false,true]++L) R) ∧
  (∀ n x L R, P (false::L) (alt++rep alt n++[false,false,x]++R) →
    P ([x,true,true,false]++rep revAlt n++[false,true]++L) R)

theorem padded_progress (P : List Bool → List Bool → Prop)
    (hc : BClosed P)
    (hs : ∀ L R, ¬ P (false::L) (true::R))
    (l r : List Bool) (hl : 3 ≤ l.length)
    (h : P l (r++[false,false,false])) :
    ∃ k l' r', 0 < k ∧ run0 table k (B l (r++[false,false,false])) =
      some (B l' r') ∧ P l' r' := by
  rcases hc with ⟨h11,h101,h100,h00,h1,h00x⟩
  cases l with
  | nil => simp at hl
  | cons a l =>
    cases l with
    | nil => simp at hl
    | cons b l =>
      cases l with
      | nil => simp at hl
      | cons c l =>
        cases a with
        | true =>
          cases b with
          | true => exact ⟨2,c::l,alt++(r++[false,false,false]),by decide,rfl,h11 _ _ h⟩
          | false =>
            cases c with
            | true => exact ⟨5,l,[false,false,false]++(r++[false,false,false]),by decide,rfl,h101 _ _ h⟩
            | false => exact ⟨6,false::true::true::l,r++[false,false,false],by decide,rfl,h100 _ _ h⟩
        | false =>
          cases r with
          | nil => exact ⟨8,true::true::true::b::c::l,[false],by decide,rfl,h00 _ _ h⟩
          | cons x r =>
            cases x with
            | true => exact False.elim (hs _ _ h)
            | false =>
              cases r with
              | nil => exact ⟨8,true::true::true::b::c::l,[false,false],by decide,rfl,h00 _ _ h⟩
              | cons y r =>
                cases y with
                | false => exact ⟨8,true::true::true::b::c::l,r++[false,false,false],by decide,rfl,h00 _ _ h⟩
                | true =>
                  rcases right_shape r with ⟨n,x,R,he⟩ | ⟨n,x,R,he⟩
                  · have h' : P (false::b::c::l) (alt++rep alt n++[true,x]++R) := by
                      change P (false::b::c::l) (false::true::(r++[false,false,false])) at h
                      rw [he] at h
                      exact h
                    refine ⟨6+2*n,_,R,by omega,?_,h1 n x _ _ h'⟩
                    change run0 table (6+2*n) (B (false::b::c::l) (false::true::(r++[false,false,false]))) = _
                    rw [he]
                    exact return1 n x (b::c::l) R
                  · have h' : P (false::b::c::l) (alt++rep alt n++[false,false,x]++R) := by
                      change P (false::b::c::l) (false::true::(r++[false,false,false])) at h
                      rw [he] at h
                      exact h
                    refine ⟨9+2*n,_,R,by omega,?_,h00x n x _ _ h'⟩
                    change run0 table (9+2*n) (B (false::b::c::l) (false::true::(r++[false,false,false]))) = _
                    rw [he]
                    exact return00x n x (b::c::l) R

/-- B-only inductive language, with unbounded D excursions eliminated. -/
theorem never_of_bclosed (P : List Bool → List Bool → Prop)
    (hi : P [false,true] [])
    (hp : ∀ l r n k, P l r → P (l++List.replicate n false) (r++List.replicate k false))
    (hs : ∀ L R, ¬ P (false::L) (true::R))
    (hc : BClosed P)
    (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have live : ∀ n : Nat, ∃ (t : Nat) (z : Z), n ≤ t ∧ run m t blank = some (embed z) ∧
      z.q = 1 ∧ P z.l z.r := by
    intro n
    induction n with
    | zero =>
      have h := zrun_sound table m hm 1 start entry entry_run
      rw [start_embed] at h
      exact ⟨1,entry,by decide,h,rfl,hi⟩
    | succ n ih =>
      obtain ⟨t,z,ht,hr,hq,hP⟩ := ih
      let zp := padded z 3 3
      have hpad : P zp.l (z.r++[false,false,false]) := hp z.l z.r 3 3 hP
      have hl : 3 ≤ zp.l.length := by simp [zp,padded]
      obtain ⟨k,l',r',hk,hstep,hP'⟩ := padded_progress P hc hs zp.l z.r hl hpad
      have hproject : (zrun table k zp).map project = some (B l' r') := by
        rw [run_project]
        change run0 table k ⟨z.q,zp.l,zp.r⟩ = _
        rw [hq]
        exact hstep
      cases hz : zrun table k zp with
      | none => simp [hz] at hproject
      | some z' =>
        have he : project z' = B l' r' := by simpa [hz] using hproject
        have h1 := zrun_sound table m hm k zp z' hz
        rw [show embed zp = embed z from embed_padded z 3 3] at h1
        have h2 : run m (t+k) blank = some (embed z') := by
          rw [run_append,hr]
          exact h1
        have hq' : z'.q = 1 := congrArg Z0.q he
        have hl' : z'.l = l' := congrArg Z0.l he
        have hr' : z'.r = r' := congrArg Z0.r he
        refine ⟨t+k,z',by omega,h2,hq',?_⟩
        rw [hl',hr']
        exact hP'
  intro n
  obtain ⟨t,z,ht,hr,hq,hP⟩ := live n
  rw [show t=n+(t-n) by omega,run_append] at hr
  cases he : run m n blank with
  | none => simp [he] at hr
  | some _ => rfl

#print axioms return00
#print axioms return1
#print axioms return00x
#print axioms right_shape
#print axioms padded_progress
#print axioms never_of_bclosed
end BB6.Agent9Raw55OLF874BOnly
