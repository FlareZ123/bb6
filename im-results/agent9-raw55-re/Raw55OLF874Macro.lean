import SweepPumping

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9Raw55OLF874Macro
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => none
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,true,3⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,false,1⟩)
  | _,_ => none

def ctl (q : Bool) : Fin 6 := if q then 3 else 1

structure Rule where
  src : Bool
  sl : List Bool
  sr : List Bool
  dst : Bool
  dl : List Bool
  dr : List Bool
  cost : Nat
  deriving DecidableEq

def b11 : Rule := ⟨false,[true,true],[],false,[],[false,true],2⟩
def b101 : Rule := ⟨false,[true,false,true],[],false,[],[false,false,false],5⟩
def b100 : Rule := ⟨false,[true,false,false],[],false,[false,true,true],[],6⟩
def b00 (x : Bool) : Rule := ⟨false,[false],[false,x],true,[x,false,true],[],2⟩
def d0 : Rule := ⟨true,[false],[],true,[],[true],1⟩
def d10 (x : Bool) : Rule := ⟨true,[true],[false,x],true,[x,true,false],[],2⟩
def d11 (x : Bool) : Rule := ⟨true,[true],[true,x],false,[x,true,true],[],4⟩

def rules : List Rule := [b11,b101,b100,b00 false,b00 true,d0,d10 false,d10 true,d11 false,d11 true]

theorem local_sound (a : Rule) (ha : a ∈ rules) (L R : List Bool) :
    0 < a.cost ∧ run0 table a.cost ⟨ctl a.src,a.sl++L,a.sr++R⟩ =
      some ⟨ctl a.dst,a.dl++L,a.dr++R⟩ := by
  simp only [rules,List.mem_cons,List.mem_nil_iff,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide,rfl⟩

def Lang := Bool → List Bool → List Bool → Prop

def Closed (P : Lang) : Prop :=
  ∀ a ∈ rules, ∀ L R, P a.src (a.sl++L) (a.sr++R) →
    P a.dst (a.dl++L) (a.dr++R)

def Progress (P : Lang) (q : Bool) (l r : List Bool) : Prop :=
  ∃ k q' l' r', 0 < k ∧ run0 table k ⟨ctl q,l,r⟩ = some ⟨ctl q',l',r'⟩ ∧ P q' l' r'

theorem take_rule (P : Lang) (hc : Closed P) (a : Rule) (ha : a ∈ rules)
    (L R : List Bool) (h : P a.src (a.sl++L) (a.sr++R)) :
    Progress P a.src (a.sl++L) (a.sr++R) :=
  ⟨a.cost,a.dst,a.dl++L,a.dr++R,(local_sound a ha L R).1,
   (local_sound a ha L R).2,hc a ha L R h⟩

theorem progress (P : Lang) (hc : Closed P)
    (hs : ∀ L R, ¬ P false (false::L) (true::R))
    (q : Bool) (l r : List Bool) (hl : 3 ≤ l.length) (hr : 2 ≤ r.length)
    (h : P q l r) : Progress P q l r := by
  cases l with
  | nil => simp at hl
  | cons a l =>
    cases l with
    | nil => simp at hl
    | cons b l =>
      cases l with
      | nil => simp at hl
      | cons c l =>
        cases r with
        | nil => simp at hr
        | cons x r =>
          cases r with
          | nil => simp at hr
          | cons y r =>
            cases q
            · cases a
              · cases x
                · cases y
                  · exact take_rule P hc (b00 false) (by decide) (b::c::l) r h
                  · exact take_rule P hc (b00 true) (by decide) (b::c::l) r h
                · exact False.elim (hs (b::c::l) (y::r) h)
              · cases b
                · cases c
                  · exact take_rule P hc b100 (by decide) l (x::y::r) h
                  · exact take_rule P hc b101 (by decide) l (x::y::r) h
                · exact take_rule P hc b11 (by decide) (c::l) (x::y::r) h
            · cases a
              · exact take_rule P hc d0 (by decide) (b::c::l) (x::y::r) h
              · cases x
                · cases y
                  · exact take_rule P hc (d10 false) (by decide) (b::c::l) r h
                  · exact take_rule P hc (d10 true) (by decide) (b::c::l) r h
                · cases y
                  · exact take_rule P hc (d11 false) (by decide) (b::c::l) r h
                  · exact take_rule P hc (d11 true) (by decide) (b::c::l) r h

theorem getD_replicate_zero (k n : Nat) :
    (List.replicate k false).getD n false = false := by
  induction k generalizing n with
  | zero => cases n <;> rfl
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simpa only [List.replicate_succ,List.getD_cons_succ] using ih n

theorem getD_pad (l : List Bool) (k n : Nat) :
    (l++List.replicate k false).getD n false = l.getD n false := by
  induction l generalizing n with
  | nil => simpa only [List.nil_append,List.getD_nil] using getD_replicate_zero k n
  | cons a l ih =>
    cases n with
    | zero => rfl
    | succ n => simpa only [List.cons_append,List.getD_cons_succ] using ih n

def padded (z : Z) (n k : Nat) : Z :=
  {z with l := z.l++List.replicate n false, r := z.r++List.replicate k false}

theorem embed_padded (z : Z) (n k : Nat) : embed (padded z n k) = embed z := by
  unfold embed
  congr 1
  funext x
  simp only [padded,atCell,getD_pad]

def entry : Z := ⟨1,1,[false,true],[]⟩

theorem entry_run : zrun table 1 start = some entry := by rfl

/-- An inductive language on the two macro controls proves all completions
    nonhalting. No hypothesis about the missing C1 transition is used.
    Padding is checked on the actual source tape semantics. -/
theorem never_of_macro (P : Lang)
    (hi : P false [false,true] [])
    (hp : ∀ q l r n k, P q l r → P q (l++List.replicate n false) (r++List.replicate k false))
    (hs : ∀ L R, ¬ P false (false::L) (true::R))
    (hc : Closed P)
    (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have live : ∀ n : Nat, ∃ (t : Nat) (z : Z) (q : Bool), n ≤ t ∧ run m t blank = some (embed z) ∧
      z.q = ctl q ∧ P q z.l z.r := by
    intro n
    induction n with
    | zero =>
      have h := zrun_sound table m hm 1 start entry entry_run
      rw [start_embed] at h
      exact ⟨1,entry,false,by decide,h,rfl,hi⟩
    | succ n ih =>
      obtain ⟨t,z,q,ht,hr,hq,hP⟩ := ih
      let zp := padded z 3 2
      have hpad : P q zp.l zp.r := hp q z.l z.r 3 2 hP
      have hl : 3 ≤ zp.l.length := by simp [zp,padded]
      have hrr : 2 ≤ zp.r.length := by simp [zp,padded]
      obtain ⟨k,q',l',r',hk,hstep,hP'⟩ := progress P hc hs q zp.l zp.r hl hrr hpad
      have hproject : (zrun table k zp).map project = some ⟨ctl q',l',r'⟩ := by
        rw [run_project]
        change run0 table k ⟨z.q,zp.l,zp.r⟩ = _
        rw [hq]
        exact hstep
      cases hz : zrun table k zp with
      | none => simp [hz] at hproject
      | some z' =>
        have he : project z' = ⟨ctl q',l',r'⟩ := by simpa [hz] using hproject
        have h1 := zrun_sound table m hm k zp z' hz
        rw [show embed zp = embed z from embed_padded z 3 2] at h1
        have h2 : run m (t+k) blank = some (embed z') := by
          rw [run_append,hr]
          exact h1
        have hq' : z'.q = ctl q' := congrArg Z0.q he
        have hl' : z'.l = l' := congrArg Z0.l he
        have hr' : z'.r = r' := congrArg Z0.r he
        refine ⟨t+k,z',q',by omega,h2,hq',?_⟩
        rw [hl',hr']
        exact hP'
  intro n
  obtain ⟨t,z,q,ht,hr,hq,hP⟩ := live n
  rw [show t=n+(t-n) by omega,run_append] at hr
  cases he : run m n blank with
  | none => simp [he] at hr
  | some _ => rfl

#print axioms local_sound
#print axioms never_of_macro
end BB6.Agent9Raw55OLF874Macro
