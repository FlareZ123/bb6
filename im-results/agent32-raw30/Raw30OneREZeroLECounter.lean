import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30OneREZeroLE
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

/-- F0 is the only difference between the two hard machines. -/
def table (v : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => none
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨false,false,4⟩)
  | 4,true => some (some ⟨true,true,3⟩)
  | 5,false => some (some ⟨false,true,if v then 1 else 0⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

def base (v : Bool) : Nat := if v then 3 else 4

def E (n : Nat) (R : List Bool) : Z0 := ⟨4,rep [true] n ++ [false],R⟩

theorem reps_add (P : List Bool) (a b : Nat) : rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b = (a+b)+1 by omega, rep, ih]
    simp only [rep,List.append_assoc]

/-- Short return at the bottom of the carry stack. -/
theorem baseStep (v : Bool) (R : List Bool) :
    run0 (table v) (if v then 11 else 13) (E (base v) (false::R)) =
      some (E (base v+1) R) := by cases v <;> rfl

theorem clear (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) n ⟨5,rep [true] n ++ [false],R⟩ =
      some ⟨5,[false],rep [false] n ++ R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    change run0 (table v) n ⟨5,rep [true] n ++ [false],false::R⟩ = _
    rw [ih]
    change some (⟨5,[false],rep [false] n ++ ([false] ++ R)⟩ : Z0) = _
    rw [← List.append_assoc,rep_snoc]
    rfl

theorem enterClear (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) 3 (E (n+1) (false::R)) =
      some ⟨5,rep [true] n ++ [false],false::true::R⟩ := rfl

theorem finishClear (v : Bool) (R : List Bool) :
    run0 (table v) (base v+4) ⟨5,[false],rep [false] (base v+1) ++ R⟩ =
      some (E (base v) (false::R)) := by cases v <;> rfl

/-- Every non-bottom zero digit clears the carry, writing back a single one. -/
theorem reset (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) (3+(base v+k)+(base v+4)) (E (base v+k+1) (false::R)) =
      some (E (base v) (rep [false] (k+1) ++ true::R)) := by
  have h := join0 (enterClear v (base v+k) R) (clear v (base v+k) (false::true::R))
  rw [reps_add] at h
  have hf := finishClear v (rep [false] k ++ true::R)
  have he : rep [false] (base v) ++ rep [false] k ++ (false::true::R) =
      rep [false] (base v+1) ++ (rep [false] k ++ true::R) := by
    rw [reps_add]
    simp only [List.append_assoc]
    change rep [false] (base v) ++ (rep [false] k ++ ([false] ++ (true::R))) = _
    rw [← List.append_assoc (rep [false] k) [false] (true::R),rep_snoc]
    simp only [List.append_assoc]
    rfl
  rw [he] at h
  exact join0 h hf

/-- The two carry actions consume a one and a four-cell zero separator.
    The next first bit remains unread if zero; if one it is consumed too. -/
theorem carry0 (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) 9 (E (n+1) (true::false::false::false::false::false::R)) =
      some (E (n+1+5) (false::R)) := rfl

theorem carry1 (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) 8 (E (n+1) (true::false::false::false::false::true::R)) =
      some (E (n+1+6) R) := rfl

/-- Equivalence of finite words as zero-padded infinite tapes. -/
def PE (a b : List Bool) : Prop := ∀ n : Nat, a.getD n false = b.getD n false

theorem pe_refl (a : List Bool) : PE a a := fun _ => rfl
theorem pe_symm {a b : List Bool} (h : PE a b) : PE b a := fun n => (h n).symm
theorem pe_trans {a b c : List Bool} (h : PE a b) (g : PE b c) : PE a c :=
  fun n => (h n).trans (g n)
theorem pe_head {a b : List Bool} (h : PE a b) : a.headD false = b.headD false := by
  cases a <;> cases b <;> exact h 0
theorem pe_tail {a b : List Bool} (h : PE a b) : PE a.tail b.tail := by
  intro n
  cases a <;> cases b <;> exact h (n+1)
theorem pe_cons (x : Bool) {a b : List Bool} (h : PE a b) : PE (x::a) (x::b) := by
  intro n
  cases n with
  | zero => rfl
  | succ n => exact h n
theorem pe_append (p : List Bool) {a b : List Bool} (h : PE a b) :
    PE (p++a) (p++b) := by
  induction p with
  | nil => exact h
  | cons x p ih => exact pe_cons x ih
theorem pe_zeros (n : Nat) : PE (rep [false] n) [] := by
  induction n with
  | zero => exact pe_refl []
  | succ n ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i => exact ih i

def ZE (z z' : Z0) : Prop := z.q = z'.q ∧ PE z.l z'.l ∧ PE z.r z'.r
theorem ze_refl (z : Z0) : ZE z z := ⟨rfl,pe_refl _,pe_refl _⟩
theorem ze_trans {a b c : Z0} (h : ZE a b) (g : ZE b c) : ZE a c :=
  ⟨h.1.trans g.1,pe_trans h.2.1 g.2.1,pe_trans h.2.2 g.2.2⟩

theorem move_equiv (m : Move) {z z' : Z0} (h : ZE z z') :
    ZE (move0 m z) (move0 m z') := by
  cases e : m.right with
  | false =>
    simp only [move0,e,Bool.false_eq_true,ite_false]
    exact ⟨rfl,pe_tail h.2.1,pe_cons m.write h.2.2⟩
  | true =>
    simp only [move0,e,ite_true]
    have hr := pe_head h.2.2
    rw [hr]
    exact ⟨rfl,pe_cons _ (pe_cons _ (pe_tail h.2.1)),pe_tail h.2.2⟩

theorem step_equiv (p : PartialMachine) {z y z' : Z0}
    (h : ZE z y) (hs : step0 p z = some z') :
    ∃ y', step0 p y = some y' ∧ ZE z' y' := by
  unfold step0 at hs ⊢
  rw [← h.1,← pe_head h.2.1]
  cases e : (p (z.q,z.l.headD false)).bind id with
  | none => rw [e] at hs; contradiction
  | some m =>
    rw [e] at hs
    have hz : move0 m z = z' := Option.some.inj hs
    subst z'
    exact ⟨move0 m y,rfl,move_equiv m h⟩

theorem run_equiv (p : PartialMachine) (n : Nat) {z y z' : Z0}
    (h : ZE z y) (hs : run0 p n z = some z') :
    ∃ y', run0 p n y = some y' ∧ ZE z' y' := by
  induction n generalizing z y with
  | zero =>
    have hz : z = z' := Option.some.inj hs
    subst z'
    exact ⟨y,rfl,h⟩
  | succ n ih =>
    cases e : step0 p z with
    | none => simp [run0,e] at hs
    | some t =>
      have ht : run0 p n t = some z' := by simpa [run0,e] using hs
      obtain ⟨u,hu,he⟩ := step_equiv p h e
      obtain ⟨y',hy',hg⟩ := ih he ht
      exact ⟨y',by simp [run0,hu,hy'],hg⟩

def gap : List Bool := [false,false,false,false]
def encode : List (Bool × Bool) → List Bool
  | [] => []
  | (a,b)::ds => a::b::(gap ++ encode ds)

theorem enc_zero (k : Nat) (ds : List (Bool × Bool)) :
    encode (List.replicate k (false,false) ++ ds) =
      rep [false] (6*k) ++ encode ds := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    change false::false::(gap ++ encode (List.replicate k (false,false) ++ ds)) = _
    rw [ih,show 6*(k+1)=6+6*k by omega,reps_add]
    rfl

/-- First/second bit of the current pair. The unary left register records
    the number of six-cell pairs passed by the carry. The first phase never
    has a one at the next cell; a one was consumed by carry1 instead. -/
inductive Shape (v : Bool) : Z0 → Prop
  | first (k : Nat) (b : Bool) (ds : List (Bool × Bool)) :
      Shape v (E (base v+6*k) (false::b::(gap++encode ds)))
  | second (k : Nat) (b : Bool) (ds : List (Bool × Bool)) :
      Shape v (E (base v+6*k+1) (b::(gap++encode ds)))

theorem restart_shape (v : Bool) (k : Nat) (a b : Bool) (ds : List (Bool × Bool))
    (h : 0 < k ∨ a = false) :
    Shape v (E (base v) (encode (List.replicate k (false,false) ++ (a,b)::ds))) := by
  cases k with
  | zero =>
    have ha : a = false := h.resolve_left (by omega)
    subst a
    exact Shape.first 0 b ds
  | succ k =>
    exact Shape.first 0 false (List.replicate k (false,false) ++ (a,b)::ds)

theorem carry_zero (v : Bool) (k : Nat) (b : Bool) (ds : List (Bool × Bool)) :
    run0 (table v) 9 (E (base v+6*k+1) (true::(gap++encode ((false,b)::ds)))) =
      some (E (base v+6*(k+1)) (false::b::(gap++encode ds))) := by
  rw [show base v+6*(k+1) = base v+6*k+1+5 by omega]
  exact carry0 v (base v+6*k) (b::(gap++encode ds))

theorem carry_one (v : Bool) (k : Nat) (b : Bool) (ds : List (Bool × Bool)) :
    run0 (table v) 8 (E (base v+6*k+1) (true::(gap++encode ((true,b)::ds)))) =
      some (E (base v+6*(k+1)+1) (b::(gap++encode ds))) := by
  rw [show base v+6*(k+1)+1 = base v+6*k+1+6 by omega]
  exact carry1 v (base v+6*k) (b::(gap++encode ds))

/-- Each represented configuration can make a positive exact return to
    another represented configuration. One extra all-zero pair is supplied
    only when a carry reaches the finite word boundary. -/
theorem shape_next (v : Bool) {z : Z0} (h : Shape v z) :
    ∃ u z' t, ZE u z ∧ 0 < t ∧ run0 (table v) t u = some z' ∧ Shape v z' := by
  cases h with
  | first k b ds =>
    cases k with
    | zero =>
      exact ⟨_,_,if v then 11 else 13,ze_refl _,by cases v <;> decide,
        baseStep v _,Shape.second 0 b ds⟩
    | succ k =>
      let n := 6*(k+1)-1
      have hn : base v+6*(k+1) = base v+n+1 := by dsimp [n]; omega
      have hz := reset v n (b::(gap++encode ds))
      rw [← hn] at hz
      have he : rep [false] (n+1) ++ true::b::(gap++encode ds) =
          encode (List.replicate (k+1) (false,false) ++ (true,b)::ds) := by
        rw [enc_zero,show n+1=6*(k+1) by dsimp [n]; omega]
        rfl
      rw [he] at hz
      exact ⟨_,_,_,ze_refl _,by omega,hz,restart_shape v (k+1) true b ds (Or.inl (by omega))⟩
  | second k b ds =>
    cases b with
    | false =>
      have hz := reset v (6*k) (gap++encode ds)
      have he : rep [false] (6*k+1) ++ true::(gap++encode ds) =
          encode (List.replicate k (false,false) ++ (false,true)::ds) := by
        rw [enc_zero,reps_add]
        simp only [List.append_assoc]
        rfl
      rw [he] at hz
      exact ⟨_,_,_,ze_refl _,by omega,hz,restart_shape v k false true ds (Or.inr rfl)⟩
    | true =>
      cases ds with
      | nil =>
        let u := E (base v+6*k+1) (true::(gap++encode [(false,false)]))
        have hu : ZE u (E (base v+6*k+1) (true::(gap++encode []))) := by
          refine ⟨rfl,pe_refl _,?_⟩
          apply pe_cons
          apply pe_append
          exact pe_zeros 6
        exact ⟨u,_,9,hu,by decide,carry_zero v k false [],Shape.first (k+1) false []⟩
      | cons d ds =>
        rcases d with ⟨a,b⟩
        cases a with
        | false =>
          exact ⟨_,_,9,ze_refl _,by decide,carry_zero v k b ds,Shape.first (k+1) b ds⟩
        | true =>
          exact ⟨_,_,8,ze_refl _,by decide,carry_one v k b ds,Shape.second (k+1) b ds⟩

def Good (v : Bool) (z : Z0) : Prop := ∃ w, Shape v w ∧ ZE w z

theorem nextGood (v : Bool) {z : Z0} (h : Good v z) :
    ∃ t z', 0<t ∧ run0 (table v) t z = some z' ∧ Good v z' := by
  obtain ⟨w,hw,he⟩ := h
  obtain ⟨u,w',t,hu,ht,hr,hw'⟩ := shape_next v hw
  obtain ⟨z',hz',he'⟩ := run_equiv (table v) t (ze_trans hu he) hr
  exact ⟨t,z',ht,hz',w',hw',he'⟩

theorem seed (v : Bool) :
    run0 (table v) (if v then 20 else 35) ⟨0,[],[]⟩ =
      some (E (base v) [false,true]) := by cases v <;> rfl

theorem seedGood (v : Bool) : Good v (E (base v) [false,true]) := by
  refine ⟨_,Shape.first 0 true [],rfl,pe_refl _,?_⟩
  exact pe_cons false (pe_cons true (pe_zeros 4))

theorem prefixes (v : Bool) (n : Nat) :
    ∃ t z, n ≤ t ∧ run0 (table v) t ⟨0,[],[]⟩ = some z ∧ Good v z := by
  induction n with
  | zero => exact ⟨_,_,Nat.zero_le _,seed v,seedGood v⟩
  | succ n ih =>
    obtain ⟨t,z,ht,hr,hg⟩ := ih
    obtain ⟨s,z',hs,hr',hg'⟩ := nextGood v hg
    exact ⟨t+s,z',by omega,join0 hr hr',hg'⟩

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro a
  obtain ⟨t,z,ha,hr,_⟩ := prefixes v a
  have hz : (zrun (table v) t BB6Coverage.Agent31Pump.start).map project = some z :=
    (run_project (table v) t BB6Coverage.Agent31Pump.start).trans hr
  cases h : zrun (table v) t BB6Coverage.Agent31Pump.start with
  | none => simp [h] at hz
  | some w =>
    have H := zrun_sound (table v) m hm t BB6Coverage.Agent31Pump.start w h
    rw [start_embed] at H
    rw [show t=a+(t-a) by omega,run_append] at H
    cases he : run m a blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms run_equiv
#print axioms prefixes
#print axioms never
end BB6.Agent32Raw30OneREZeroLE
