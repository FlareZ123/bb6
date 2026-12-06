import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent7D116A1RunTokens
open BB6Coverage BB6Coverage.Agent31Pump Lean
syntax "w" str : term
macro_rules
  | `(w $s:str) => do
    let xs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else `(false)
    `([$xs.toArray,*])

def table : PartialMachine := fun s => match s.1.val, s.2 with
  | 0, false => some (some ⟨true,true,1⟩)
  | 0, true => none
  | 1, false => some (some ⟨true,true,2⟩)
  | 1, true => some (some ⟨true,true,4⟩)
  | 2, false => some (some ⟨false,true,3⟩)
  | 2, true => some (some ⟨true,false,3⟩)
  | 3, false => some (some ⟨false,false,3⟩)
  | 3, true => some (some ⟨true,false,4⟩)
  | 4, false => some (some ⟨true,true,5⟩)
  | 4, true => some (some ⟨false,false,4⟩)
  | 5, false => some (some ⟨false,true,2⟩)
  | 5, true => some (some ⟨false,true,0⟩)
  | _, _ => none

abbrev Z (n : Nat) := rep [false] n
abbrev O (n : Nat) := rep [true] n
def a (L R : List Bool) : Z0 := ⟨0,L,R⟩
def e (L R : List Bool) : Z0 := ⟨4,L,R⟩

/-- Finite words are interpreted as infinite zero-padded rays. -/
def RayEq (L R : List Bool) : Prop :=
  ∀ i : Nat, L[i]?.getD false = R[i]?.getD false

theorem ray_refl (L : List Bool) : RayEq L L := fun _ => rfl
theorem ray_symm {L R : List Bool} (h : RayEq L R) : RayEq R L := fun i => (h i).symm
theorem ray_trans {L R S : List Bool} (h : RayEq L R) (g : RayEq R S) : RayEq L S :=
  fun i => (h i).trans (g i)
theorem ray_cons (b : Bool) {L R : List Bool} (h : RayEq L R) :
    RayEq (b::L) (b::R) := by
  intro i
  cases i with
  | zero => rfl
  | succ i => exact h i
theorem ray_tail {L R : List Bool} (h : RayEq L R) : RayEq L.tail R.tail := by
  intro i
  simpa only [List.getElem?_tail] using h (i+1)
theorem ray_head {L R : List Bool} (h : RayEq L R) : L.headD false = R.headD false := by
  have hh := h 0
  cases L <;> cases R <;> exact hh
theorem ray_append (P : List Bool) {L R : List Bool} (h : RayEq L R) :
    RayEq (P++L) (P++R) := by
  induction P with
  | nil => exact h
  | cons b P ih => exact ray_cons b ih
theorem ray_zeros (n : Nat) : RayEq (Z n) [] := by
  intro i
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i
theorem ray_pad (L : List Bool) (n : Nat) : RayEq (L++Z n) L := by
  have h := ray_append L (ray_zeros n)
  simpa only [List.append_nil] using h

def Eq0 (x y : Z0) : Prop := x.q=y.q ∧ RayEq x.l y.l ∧ RayEq x.r y.r
theorem eq_refl (x : Z0) : Eq0 x x := ⟨rfl, ray_refl _, ray_refl _⟩
theorem eq_symm {x y : Z0} (h : Eq0 x y) : Eq0 y x :=
  ⟨h.1.symm, ray_symm h.2.1, ray_symm h.2.2⟩
theorem eq_trans {x y z : Z0} (h : Eq0 x y) (g : Eq0 y z) : Eq0 x z :=
  ⟨h.1.trans g.1,ray_trans h.2.1 g.2.1,ray_trans h.2.2 g.2.2⟩

theorem move_eq {x y : Z0} (h : Eq0 x y) (mv : Move) :
    Eq0 (move0 mv x) (move0 mv y) := by
  unfold move0
  split
  · exact ⟨rfl,by rw [ray_head h.2.2]; exact ray_cons _ (ray_cons _ (ray_tail h.2.1)),ray_tail h.2.2⟩
  · exact ⟨rfl,ray_tail h.2.1,ray_cons _ h.2.2⟩

theorem run_eq (p : PartialMachine) (n : Nat) {x y z : Z0}
    (h : Eq0 x y) (hr : run0 p n x = some z) :
    ∃ z', run0 p n y = some z' ∧ Eq0 z z' := by
  induction n generalizing x y z with
  | zero =>
    change some x = some z at hr
    cases hr
    exact ⟨y,rfl,h⟩
  | succ n ih =>
    have hp : (p (x.q,x.l.headD false)).bind id = (p (y.q,y.l.headD false)).bind id := by
      rw [h.1,ray_head h.2.1]
    change (Option.map (fun mv => move0 mv x) ((p (x.q,x.l.headD false)).bind id)).bind (run0 p n) = some z at hr
    change ∃ z', (Option.map (fun mv => move0 mv y) ((p (y.q,y.l.headD false)).bind id)).bind (run0 p n) = some z' ∧ Eq0 z z'
    rw [← hp]
    cases hh : (p (x.q,x.l.headD false)).bind id with
    | none => rw [hh] at hr; contradiction
    | some mv => rw [hh] at hr; exact ih (move_eq h mv) hr

def Reach (x y : Z0) : Prop :=
  ∃ k z, 0<k ∧ run0 table k x = some z ∧ Eq0 z y

theorem reach_exact {x y : Z0} {k : Nat} (h : 0<k)
    (hr : run0 table k x = some y) : Reach x y :=
  ⟨k,y,h,hr,eq_refl _⟩

theorem reach_congr {x y x' y' : Z0} (hx : Eq0 x x') (hy : Eq0 y y') :
    Reach x y → Reach x' y' := by
  rintro ⟨k,z,hk,hr,he⟩
  obtain ⟨z',hr',he'⟩ := run_eq table k hx hr
  exact ⟨k,z',hk,hr',eq_trans (eq_symm he') (eq_trans he hy)⟩

theorem reach_join {x y z : Z0} (h : Reach x y) (g : Reach y z) : Reach x z := by
  obtain ⟨k,v,hk,hr,he⟩ := h
  obtain ⟨l,vv,hl,hr',hw⟩ := g
  obtain ⟨w',hr'',he'⟩ := run_eq table l (eq_symm he) hr'
  exact ⟨k+l,w',by omega,join0 hr hr'',eq_trans (eq_symm he') hw⟩

/-- These windows partition every padded right ray at an A-section. -/
theorem a001 (L R : List Bool) (b : Bool) :
    run0 table 6 (a (w "00"++L) (w "001"++b::R)) =
      some (a (b::(w "01110"++L)) R) := rfl
theorem a101 (L R : List Bool) (b : Bool) :
    run0 table 4 (a (w "00"++L) (w "101"++b::R)) =
      some (a (b::(w "01110"++L)) R) := rfl
theorem a10001 (L R : List Bool) (b : Bool) :
    run0 table 8 (a (w "00"++L) (w "10001"++b::R)) =
      some (a (b::(w "0101110"++L)) R) := rfl
theorem a1001 (L R : List Bool) :
    run0 table 15 (a (w "00"++L) (w "1001"++R)) =
      some (a (w "00101"++L) (true::R)) := rfl
theorem a10000 (L R : List Bool) :
    run0 table 17 (a (w "00"++L) (w "10000"++R)) =
      some (a (w "00101"++L) (w "00"++R)) := rfl
theorem a000 (L R : List Bool) :
    run0 table 12 (a (w "00"++L) (w "000"++R)) =
      some (e L (w "10100"++R)) := rfl
theorem a01 (L R : List Bool) :
    run0 table 10 (a (w "00"++L) (w "01"++R)) =
      some (e L (w "1011"++R)) := rfl
theorem a11 (L R : List Bool) :
    run0 table 12 (a (w "00"++L) (w "11"++R)) =
      some (e L (w "1000"++R)) := rfl

theorem eEmpty (L R : List Bool) :
    run0 table 2 (e (false::L) (w "10"++R)) =
      some (a (w "001"++L) R) := rfl

theorem eOne (L R : List Bool) :
    run0 table 6 (e (w "10"++L) (w "10"++R)) =
      some (e L (w "1010"++R)) := rfl

theorem eTwo (L R : List Bool) :
    run0 table 8 (e (w "110"++L) (w "10"++R)) =
      some (a (w "00101"++L) R) := rfl

theorem eSweep (k : Nat) (L R : List Bool) :
    run0 table k (e (O k++L) R) = some (e L (Z k++R)) := by
  simpa only [e,List.nil_append,Nat.one_mul] using
    sweepL table 4 [] [] [true] [false] 1 (by intro L R; rfl) k L R

theorem eLarge (k : Nat) (L R : List Bool) :
    run0 table (k+10) (e (O (k+3)++false::L) (w "10"++R)) =
      some (e L (w "1000"++Z k++(w "10"++R))) := by
  have h := eSweep k (w "1110"++L) (w "10"++R)
  have he : run0 table 10 (e (w "1110"++L) (Z k++(w "10"++R))) =
      some (e L (w "1000"++Z k++(w "10"++R))) := by rfl
  have h' := join0 h he
  have hh (n : Nat) : O (n+1) = O n++[true] := by
    exact (rep_snoc [true] n).symm
  have hr : O (k+3) = O k++w "111" := by
    rw [hh (k+2),hh (k+1),hh k]
    simp only [List.append_assoc]
    rfl
  rw [hr]
  rw [List.append_assoc]
  exact h'

def lw : List Nat → List Bool
  | [] => []
  | n::L => O n++false::lw L
def gw : List Nat → List Bool
  | [] => []
  | n::G => Z n++true::gw G
def rwrd : List Nat → List Bool
  | [] => []
  | n::G => Z (n-1)++true::gw G
def AC (L G : List Nat) : Z0 := a (w "00"++lw L) (rwrd G)
def EC (L G : List Nat) : Z0 := e (lw L) (w "10"++rwrd G)
def bump : List Nat → List Nat
  | [] => [1,1]
  | n::L => 1::(n+1)::L
def RightGood (G : List Nat) : Prop := G.head? ≠ some 0

theorem gw_rwrd (G : List Nat) (hg : RightGood G) :
    RayEq (gw G) (false::rwrd G) := by
  cases G with
  | nil => exact ray_symm (ray_zeros 1)
  | cons n G =>
    cases n with
    | zero => exact False.elim (hg rfl)
    | succ n => exact ray_refl _

theorem lw_bump (L : List Nat) :
    RayEq (w "101"++lw L) (lw (bump L)) := by
  cases L with
  | nil => exact ray_symm (ray_pad (w "101") 1)
  | cons n L => exact ray_refl _

theorem ac3 (L G : List Nat) (hg : RightGood G) :
    Reach (AC L (3::G)) (AC (3::L) G) := by
  have h := reach_exact (by decide : 0<6) (a001 (lw L) (rwrd G) false)
  apply reach_congr _ _ h
  · exact ⟨rfl,ray_refl _,ray_append (w "001") (ray_symm (gw_rwrd G hg))⟩
  · exact eq_refl _

theorem ac11 (L G : List Nat) (hg : RightGood G) :
    Reach (AC L (1::1::G)) (AC (3::L) G) := by
  have h := reach_exact (by decide : 0<4) (a101 (lw L) (rwrd G) false)
  apply reach_congr _ _ h
  · exact ⟨rfl,ray_refl _,ray_append (w "101") (ray_symm (gw_rwrd G hg))⟩
  · exact eq_refl _

theorem ac13 (L G : List Nat) (hg : RightGood G) :
    Reach (AC L (1::3::G)) (AC (1::3::L) G) := by
  have h := reach_exact (by decide : 0<8) (a10001 (lw L) (rwrd G) false)
  apply reach_congr _ _ h
  · exact ⟨rfl,ray_refl _,ray_append (w "10001") (ray_symm (gw_rwrd G hg))⟩
  · exact eq_refl _

theorem ac12 (L G : List Nat) :
    Reach (AC L (1::2::G)) (AC (bump L) (1::G)) := by
  have h := reach_exact (by decide : 0<15) (a1001 (lw L) (gw G))
  apply reach_congr _ _ h
  · exact eq_refl _
  · exact ⟨rfl,ray_append (w "00") (lw_bump L),ray_refl _⟩

theorem ac1large (k : Nat) (L G : List Nat) :
    Reach (AC L (1::(k+4)::G)) (AC (bump L) ((k+3)::G)) := by
  have h := reach_exact (by decide : 0<17) (a10000 (lw L) (Z k++true::gw G))
  apply reach_congr _ _ h
  · exact eq_refl _
  · exact ⟨rfl,ray_append (w "00") (lw_bump L),ray_refl _⟩

theorem ac1end (L : List Nat) :
    Reach (AC L [1]) (AC (bump L) []) := by
  have h := reach_exact (by decide : 0<17) (a10000 (lw L) [])
  apply reach_congr _ _ h
  · exact ⟨rfl,ray_refl _,ray_pad [true] 4⟩
  · exact ⟨rfl,ray_append (w "00") (lw_bump L),ray_zeros 2⟩

theorem ac2 (L G : List Nat) :
    Reach (AC L (2::G)) (EC L (1::0::G)) :=
  reach_exact (by decide : 0<10) (a01 (lw L) (gw G))

theorem aclarge (k : Nat) (L G : List Nat) :
    Reach (AC L ((k+4)::G)) (EC L (1::(k+2)::G)) :=
  reach_exact (by decide : 0<12) (a000 (lw L) (Z k++true::gw G))

theorem acend (L : List Nat) :
    Reach (AC L []) (EC L [1]) := by
  have h := reach_exact (by decide : 0<12) (a000 (lw L) [])
  apply reach_congr _ _ h
  · exact ⟨rfl,ray_refl _,ray_zeros 3⟩
  · exact ⟨rfl,ray_refl _,ray_pad (w "101") 2⟩

theorem ac10 (k : Nat) (L G : List Nat) :
    Reach (AC L (1::0::k::G)) (EC L ((k+3)::G)) :=
  reach_exact (by decide : 0<12) (a11 (lw L) (Z k++true::gw G))

theorem ac10end (L : List Nat) :
    Reach (AC L [1,0]) (EC L []) := by
  have h := reach_exact (by decide : 0<12) (a11 (lw L) [])
  apply reach_congr _ _ h
  · exact eq_refl _
  · exact ⟨rfl,ray_refl _,ray_pad (w "10") 2⟩

theorem ec1 (L G : List Nat) (hg : RightGood G) :
    Reach (EC (1::L) G) (EC L (1::G)) := by
  have h := reach_exact (by decide : 0<6) (eOne (lw L) (rwrd G))
  apply reach_congr _ _ h
  · exact eq_refl _
  · exact ⟨rfl,ray_refl _,ray_append (w "101") (ray_symm (gw_rwrd G hg))⟩

theorem ec2 (L G : List Nat) :
    Reach (EC (2::L) G) (AC (bump L) G) := by
  have h := reach_exact (by decide : 0<8) (eTwo (lw L) (rwrd G))
  apply reach_congr _ _ h
  · exact eq_refl _
  · exact ⟨rfl,ray_append (w "00") (lw_bump L),ray_refl _⟩

theorem ecLarge (k : Nat) (L G : List Nat) (hg : RightGood G) :
    Reach (EC ((k+3)::L) G) (EC L ((k+3)::G)) := by
  have h := reach_exact (by omega : 0<k+10) (eLarge k (lw L) (rwrd G))
  apply reach_congr _ _ h
  · exact eq_refl _
  · refine ⟨rfl,ray_refl _,?_⟩
    have he := ray_append (w "1000"++Z k++[true]) (ray_symm (gw_rwrd G hg))
    change RayEq (w "1000"++Z k++(w "10"++rwrd G)) (w "10"++Z (k+2)++true::gw G)
    simp only [rep,List.append_assoc] at he ⊢
    exact he

theorem ecEnd (G : List Nat) :
    Reach (EC [] G) (AC [1] G) := by
  have h := reach_exact (by decide : 0<2) (eEmpty [] (rwrd G))
  apply reach_congr _ _ h
  · exact ⟨rfl,ray_zeros 1,ray_refl _⟩
  · exact ⟨rfl,ray_symm (ray_pad (w "001") 1),ray_refl _⟩

inductive Section where
  | A | E
  deriving DecidableEq, Repr
structure Tokens where
  mode : Section
  l : List Nat
  r : List Nat
  deriving DecidableEq, Repr

def conf (t : Tokens) : Z0 :=
  match t.mode with
  | .A => AC t.l t.r
  | .E => EC t.l t.r

/-- Exact guarded token steps, with no bound on run or stack length. -/
inductive Step : Tokens → Tokens → Prop
  | a3 (L G : List Nat) (hg : RightGood G) :
      Step ⟨.A,L,3::G⟩ ⟨.A,3::L,G⟩
  | a11 (L G : List Nat) (hg : RightGood G) :
      Step ⟨.A,L,1::1::G⟩ ⟨.A,3::L,G⟩
  | a13 (L G : List Nat) (hg : RightGood G) :
      Step ⟨.A,L,1::3::G⟩ ⟨.A,1::3::L,G⟩
  | a12 (L G : List Nat) :
      Step ⟨.A,L,1::2::G⟩ ⟨.A,bump L,1::G⟩
  | a1large (k : Nat) (L G : List Nat) :
      Step ⟨.A,L,1::(k+4)::G⟩ ⟨.A,bump L,(k+3)::G⟩
  | a1end (L : List Nat) :
      Step ⟨.A,L,[1]⟩ ⟨.A,bump L,[]⟩
  | a2 (L G : List Nat) :
      Step ⟨.A,L,2::G⟩ ⟨.E,L,1::0::G⟩
  | alarge (k : Nat) (L G : List Nat) :
      Step ⟨.A,L,(k+4)::G⟩ ⟨.E,L,1::(k+2)::G⟩
  | aend (L : List Nat) :
      Step ⟨.A,L,[]⟩ ⟨.E,L,[1]⟩
  | a10 (k : Nat) (L G : List Nat) :
      Step ⟨.A,L,1::0::k::G⟩ ⟨.E,L,(k+3)::G⟩
  | a10end (L : List Nat) :
      Step ⟨.A,L,[1,0]⟩ ⟨.E,L,[]⟩
  | e1 (L G : List Nat) (hg : RightGood G) :
      Step ⟨.E,1::L,G⟩ ⟨.E,L,1::G⟩
  | e2 (L G : List Nat) :
      Step ⟨.E,2::L,G⟩ ⟨.A,bump L,G⟩
  | eLarge (k : Nat) (L G : List Nat) (hg : RightGood G) :
      Step ⟨.E,(k+3)::L,G⟩ ⟨.E,L,(k+3)::G⟩
  | eEnd (G : List Nat) :
      Step ⟨.E,[],G⟩ ⟨.A,[1],G⟩

theorem step_sound {x y : Tokens} (h : Step x y) : Reach (conf x) (conf y) := by
  cases h with
  | a3 L G hg => exact ac3 L G hg
  | a11 L G hg => exact ac11 L G hg
  | a13 L G hg => exact ac13 L G hg
  | a12 L G => exact ac12 L G
  | a1large k L G => exact ac1large k L G
  | a1end L => exact ac1end L
  | a2 L G => exact ac2 L G
  | alarge k L G => exact aclarge k L G
  | aend L => exact acend L
  | a10 k L G => exact ac10 k L G
  | a10end L => exact ac10end L
  | e1 L G hg => exact ec1 L G hg
  | e2 L G => exact ec2 L G
  | eLarge k L G hg => exact ecLarge k L G hg
  | eEnd G => exact ecEnd G

def seed : Tokens := ⟨.A,[],[]⟩

theorem seed_eq : Eq0 (conf seed) ⟨0,[],[]⟩ :=
  ⟨rfl,ray_zeros 2,ray_refl _⟩

/-- Any total inductive invariant for the small rewrite system gives
    arbitrary primitive prefixes from the real blank tape. -/
theorem unbounded (I : Tokens → Prop) (h0 : I seed)
    (closed : ∀ t, I t → ∃ u, I u ∧ Step t u) :
    ∀ n : Nat, ∃ k z, n≤k ∧ run0 table k ⟨0,[],[]⟩ = some z := by
  have inv : ∀ n : Nat, ∃ k z t, n≤k ∧ run0 table k ⟨0,[],[]⟩ = some z ∧ I t ∧ Eq0 z (conf t) := by
    intro n
    induction n with
    | zero => exact ⟨0,⟨0,[],[]⟩,seed,by omega,rfl,h0,eq_symm seed_eq⟩
    | succ n ih =>
      obtain ⟨k,z,t,hk,hr,hi,he⟩ := ih
      obtain ⟨u,hu,hs⟩ := closed t hi
      obtain ⟨j,v,hj,hv,hev⟩ := step_sound hs
      obtain ⟨v',hv',he'⟩ := run_eq table j (eq_symm he) hv
      exact ⟨k+j,v',u,by omega,join0 hr hv',hu,eq_trans (eq_symm he') hev⟩
  intro n
  obtain ⟨k,z,t,hk,hr,_,_⟩ := inv n
  exact ⟨k,z,hk,hr⟩

/-- The remaining obligation is entirely token-level: prove an invariant
    containing the seed and admitting a positive successor. -/
theorem conditional_never (I : Tokens → Prop) (h0 : I seed)
    (closed : ∀ t, I t → ∃ u, I u ∧ Step t u)
    (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,z,ht,hr⟩ := unbounded I h0 closed n
  have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some z :=
    (run_project table t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some zz =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm t start zz h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms run_eq
#print axioms step_sound
#print axioms unbounded
#print axioms conditional_never
end BB6.Agent7D116A1RunTokens
