import H272ContApply

/- A reflected, backward-indexed continuation proof DAG. The input is
   compact data, not a series of generated tactic scripts. Every node
   checks only its local arithmetic and references to already certified
   metadata. A checked prefix can be extended in independent chunks. -/
namespace H272ContDAG
open H272Region H272Continuation H272Guard3 H272ContApply

structure Meta where
  reg : Poly
  z : Int
  c : Int
  ds : Int
  res : Int
  need : Nat
  jump : Nat
  alt : Int
  deriving Repr, DecidableEq

def Meta.Sound (m : Meta) : Prop :=
  Cont m.reg.Holds m.z m.c m.ds m.res m.need m.jump m.alt

inductive Act where
  | child (a : Letter) (back : Nat)
  | same (a : Letter) (d q : Nat)
  | alternate (a : Letter) (d q : Nat)
  deriving Repr

structure Node where
  info : Meta
  acts : List Act
  deriving Repr

def EnvSound (es : List Meta) : Prop :=
  ∀ (i : Nat) (m : Meta), es[i]? = some m → m.Sound

theorem empty_sound : EnvSound [] := by
  intro i m h
  simp at h

theorem cons_sound {es : List Meta} {m : Meta}
    (hs : EnvSound es) (hm : m.Sound) : EnvSound (m::es) := by
  intro i t ht
  cases i with
  | zero =>
    simp at ht
    subst t
    exact hm
  | succ i =>
    exact hs i t (by simpa using ht)

def checkAct (es : List Meta) (p : Meta) (off : Nat) : Act → Option Nat
  | .child a i =>
    match es[i]? with
    | none => none
    | some m =>
      if decide (m.z=p.z ∧ m.c=p.c+a.map.ds ∧ m.ds=p.ds ∧ m.res=p.res ∧
          off+m.need≤p.need ∧ (m.alt<0 ∨ 4*(off:Int)+m.alt≤p.alt)) &&
          letterAtCheck p.reg off m.need a && imageAtCheck p.reg m.reg off a.map
      then some m.jump else none
  | .same a d q =>
    if decide (terminalType a=some p.z ∧ p.c+a.map.ds=4*(d:Int) ∧
        off+(q-1)*d≤p.need) && letterAtCheck p.reg off ((q-1)*d) a
    then some (q*d) else none
  | .alternate a d q =>
    if decide (terminalType a=some (28-p.z) ∧ p.c+a.map.ds+p.ds=4*(d:Int) ∧
        0≤p.c+a.map.ds ∧ (p.c+a.map.ds)%4=p.res ∧ off+(q-1)*d≤p.need ∧
        4*(off:Int)+p.c+a.map.ds+4*(((q-1)*d:Nat):Int)≤p.alt) &&
        letterAtCheck p.reg off ((q-1)*d) a
    then some (q*d) else none

theorem act_sound {es : List Meta} {p : Meta} {off j : Nat} {a : Act}
    (hs : EnvSound es) (h : checkAct es p off a = some j)
    {B : Int} {l : Line} (hc : l.base.s=B+p.c) (hr : p.reg.Holds l)
    (hp : Prefix p.z B l p.need) (hd : Detour p.z B p.ds p.res p.alt) :
    Rch (resetPoint p.z (B+4*(off:Int))) (resetPoint p.z (B+4*((off+j:Nat):Int))) := by
  cases a with
  | child a i =>
    cases he : es[i]? with
    | none => simp [checkAct,he] at h
    | some m =>
      simp only [checkAct,he] at h
      split at h
      next hv =>
        simp only [Option.some.injEq] at h
        subst j
        obtain ⟨h0,hi⟩ := Bool.and_eq_true_iff.mp hv
        obtain ⟨h1,hg⟩ := Bool.and_eq_true_iff.mp h0
        obtain ⟨hz,hc',hds,hres,hn,ha⟩ := of_decide_eq_true h1
        have hm : Cont m.reg.Holds p.z (p.c+a.map.ds) p.ds p.res m.need m.jump m.alt := by
          simpa [Meta.Sound,hz,hc',hds,hres] using hs i m he
        exact child_at hm hg hi hn ha hc hr hp hd
      next => contradiction
  | same a d q =>
    simp only [checkAct] at h
    split at h
    next hv =>
      simp only [Option.some.injEq] at h
      subst j
      obtain ⟨h0,hg⟩ := Bool.and_eq_true_iff.mp hv
      obtain ⟨ht,hcost,hn⟩ := of_decide_eq_true h0
      exact same_at ht hcost hg hn hc hr hp hd
    next => contradiction
  | alternate a d q =>
    simp only [checkAct] at h
    split at h
    next hv =>
      simp only [Option.some.injEq] at h
      subst j
      obtain ⟨h0,hg⟩ := Bool.and_eq_true_iff.mp hv
      obtain ⟨ht,hcost,hdelta,hres,hn,ha⟩ := of_decide_eq_true h0
      exact alt_at ht hcost hdelta hres hg hn ha hc hr hp hd
    next => contradiction

def checkActs (es : List Meta) (p : Meta) (off : Nat) : List Act → Bool
  | [] => decide (off=p.jump)
  | a::as =>
    match checkAct es p off a with
    | none => false
    | some j => checkActs es p (off+j) as

theorem acts_sound {es : List Meta} {p : Meta} {as : List Act} {off : Nat}
    (hs : EnvSound es) (h : checkActs es p off as = true)
    {B : Int} {l : Line} (hc : l.base.s=B+p.c) (hr : p.reg.Holds l)
    (hp : Prefix p.z B l p.need) (hd : Detour p.z B p.ds p.res p.alt) :
    Rch (resetPoint p.z (B+4*(off:Int))) (resetPoint p.z (B+4*(p.jump:Int))) := by
  induction as generalizing off with
  | nil =>
    have he : off=p.jump := of_decide_eq_true h
    subst off
    exact rch_refl _
  | cons a as ih =>
    cases he : checkAct es p off a with
    | none => simp [checkActs,he] at h
    | some j =>
      have ht : checkActs es p (off+j) as = true := by simpa [checkActs,he] using h
      exact rch_trans (act_sound hs he hc hr hp hd) (ih ht)

def checkNode (es : List Meta) (n : Node) : Bool :=
  checkActs es n.info 0 n.acts

theorem node_sound {es : List Meta} {n : Node}
    (hs : EnvSound es) (h : checkNode es n = true) : n.info.Sound := by
  intro B l hc hr hp hd
  simpa using acts_sound hs h hc hr hp hd

def extend (es : List Meta) : List Node → List Meta
  | [] => es
  | n::ns => extend (n.info::es) ns

def checkNodes (es : List Meta) : List Node → Bool
  | [] => true
  | n::ns => checkNode es n && checkNodes (n.info::es) ns

theorem check_nodes_sound {es : List Meta} {ns : List Node}
    (hs : EnvSound es) (h : checkNodes es ns = true) :
    EnvSound (extend es ns) := by
  induction ns generalizing es with
  | nil => exact hs
  | cons n ns ih =>
    obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
    exact ih (cons_sound hs (node_sound hs h0)) h1

theorem env_root {es : List Meta} {i : Nat} {m : Meta} {B : Int}
    (hs : EnvSound es) (hm : es[i]? = some m) (hc : m.c=0)
    (hr : m.reg.mem (resetLine m.z B) = true)
    (hd : Detour m.z B m.ds m.res m.alt) :
    Rch (resetPoint m.z B) (resetPoint m.z (B+4*(m.jump:Int))) := by
  have ht := hs i m hm
  unfold Meta.Sound at ht
  rw [hc] at ht
  exact cont_root ht (mem_sound hr) hd

#print axioms act_sound
#print axioms check_nodes_sound
#print axioms env_root
end H272ContDAG
