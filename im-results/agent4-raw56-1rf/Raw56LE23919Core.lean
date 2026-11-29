import RunStack
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56.LE23919
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent4RunStack

/-- A ghost boundary represents a leftover leading one before the next
    gap. Its effective gap count is one greater than the physical gap. -/
def rightW : Bool → List Nat → List Bool
  | false, xs => enc rb xs
  | true, [] => [true]
  | true, a::xs => true :: ((rb a).tail ++ enc rb xs)
def leftW (xs : List Nat) : List Bool := false :: enc lb xs
def secW (g : Bool) (l r : List Nat) : Z0 := ⟨4,leftW l,rightW g r⟩

theorem rightW_append (g : Bool) (xs ys : List Nat) (h : xs = [] → ys = []) :
    rightW g (xs++ys) = rightW g xs ++ enc rb ys := by
  cases xs with
  | nil => rw [h rfl]; simp [enc]
  | cons a xs => cases g <;> simp [rightW,enc,enc_append,List.append_assoc]

theorem leftW_append (xs ys : List Nat) :
    leftW (xs++ys) = leftW xs ++ enc lb ys := by simp [leftW,enc_append]

structure PhaseRule where
  lp : List Nat
  rp : List Nat
  lo : List Nat
  ro : List Nat
  gi : Bool
  go : Bool
  cost : Nat
  deriving Repr

def PhaseRule.guard (w : PhaseRule) : Bool := w.rp.length != 3 || !w.ro.isEmpty

def PhaseRule.check (p : PartialMachine) (w : PhaseRule) : Bool :=
  0 < w.cost && (w.guard && match frun p (w.lp.length == 2) (w.rp.length == 3) w.cost (secW w.gi w.lp w.rp) with
  | none => false
  | some z => z.q == 4 && eqWord (w.lp.length == 2) z.l (leftW w.lo) && eqWord (w.rp.length == 3) z.r (rightW w.go w.ro))

theorem PhaseRule.sound {p : PartialMachine} {w : PhaseRule} (h : w.check p = true) (l r : List Nat)
    (hl : (w.lp.length == 2) = false → l = []) (hr : (w.rp.length == 3) = false → r = []) :
    ∃ z, 0 < w.cost ∧ run0 p w.cost (secW w.gi (w.lp++l) (w.rp++r)) = some z ∧
      ZEq z (secW w.go (w.lo++l) (w.ro++r)) := by
  simp only [PhaseRule.check,Bool.and_eq_true,decide_eq_true_eq] at h
  cases he : frun p (w.lp.length == 2) (w.rp.length == 3) w.cost (secW w.gi w.lp w.rp) with
  | none => simp [he] at h
  | some z =>
    simp only [he,Bool.and_eq_true,beq_iff_eq] at h
    have hL : (w.lp.length == 2) = false → enc lb l = [] := by intro hf; rw [hl hf]; rfl
    have hR : (w.rp.length == 3) = false → enc rb r = [] := by intro hf; rw [hr hf]; rfl
    have hrp : w.rp = [] → r = [] := by intro hf; apply hr; simp [hf]
    have hro : w.ro = [] → r = [] := by
      intro hf; apply hr
      have hg := h.2.1
      simpa [PhaseRule.guard,hf,bne_iff_ne] using hg
    have hs := frun_sound he (enc lb l) (enc rb r) hL hR
    refine ⟨extend z (enc lb l) (enc rb r),h.1,?_,?_⟩
    · simpa only [extend,secW,leftW_append,rightW_append _ _ _ hrp] using hs
    · exact ⟨h.2.2.1.1,by simpa only [extend,secW,leftW_append] using eqWord_sound h.2.2.1.2 (enc lb l) hL,
        by simpa only [extend,secW,rightW_append _ _ _ hro] using eqWord_sound h.2.2.2 (enc rb r) hR⟩

structure PhaseCert where
  L : Stack
  R : Stack
  size : Nat
  rows : Nat → List (Nat × PhaseRule)

def PhaseCert.row (c : PhaseCert) (i : Nat) : List (Nat × PhaseRule) := if i < c.size then c.rows i else []
def PhaseCert.allowed (c : PhaseCert) (i j : Nat) (g : Bool) : Bool :=
  (c.row i).any fun x => x.1 == j && x.2.gi == g

theorem PhaseCert.allowed_sound {c : PhaseCert} {i j g} (h : c.allowed i j g = true) :
    ∃ w, (j,w) ∈ c.row i ∧ w.gi = g := by
  obtain ⟨⟨t,w⟩,hm,he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,beq_iff_eq] at he
  exact ⟨w,he.1 ▸ hm,he.2⟩

def PhaseCert.checkPair (c : PhaseCert) (w : PhaseRule) (l r : List Nat × Nat) : Bool :=
  l.1 == w.lp && r.1 == w.rp &&
  (c.L.pushes w.lo l.2).any fun i => (c.R.pushes w.ro r.2).any fun j => c.allowed i j w.go

def PhaseCert.checkSec (p : PartialMachine) (c : PhaseCert) (i j : Nat) (w : PhaseRule) : Bool :=
  w.check p && (c.L.pops 2 i).all fun l => (c.R.pops 3 j).all fun r => c.checkPair w l r

def PhaseCert.checkRow (p : PartialMachine) (c : PhaseCert) (i : Nat) : Bool :=
  (c.row i).all fun (j,w) => c.checkSec p i j w

def PhaseCert.check (p : PartialMachine) (c : PhaseCert) : Bool :=
  (List.range c.size).all (c.checkRow p)

theorem PhaseCert.row_bound {c : PhaseCert} {i j w} (h : (j,w) ∈ c.row i) : i < c.size := by
  by_cases hn : i < c.size
  · exact hn
  · simp [PhaseCert.row,hn] at h

theorem PhaseCert.checked {p : PartialMachine} {c : PhaseCert} (h : c.check p = true) {i j w} (hm : (j,w) ∈ c.row i) : c.checkSec p i j w = true := by
  have hr := List.all_eq_true.mp h i (List.mem_range.mpr (PhaseCert.row_bound hm))
  exact List.all_eq_true.mp hr (j,w) hm

def PhaseCert.Inv (c : PhaseCert) (z : Z0) : Prop :=
  ∃ l r i j w, c.L.Tape l i ∧ c.R.Tape r j ∧ (j,w) ∈ c.row i ∧ ZEq z (secW w.gi l r)

theorem PhaseCert.closed {p : PartialMachine} {c : PhaseCert} (hc : c.check p = true) {z : Z0} (hz : c.Inv z) :
    ∃ k z', 0 < k ∧ run0 p k z = some z' ∧ c.Inv z' := by
  obtain ⟨l,r,i,j,w,hl,hr,hm,he⟩ := hz
  have h := PhaseCert.checked hc hm
  simp only [PhaseCert.checkSec,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨lp,lt,li,hel,hlt,hml,hlend⟩ := Stack.pops_complete hl 2
  obtain ⟨rp,rt,ri,her,hrt,hmr,hrend⟩ := Stack.pops_complete hr 3
  have hp := h.2 (lp,li) hml (rp,ri) hmr
  simp only [PhaseCert.checkPair,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at hp
  obtain ⟨⟨hlp,hrp⟩,i',hi',j',hj',ha⟩ := hp
  subst lp; subst rp; subst l; subst r
  have hL : (w.lp.length == 2) = false → lt = [] := by
    intro hf; apply hlend; simpa using hf
  have hR : (w.rp.length == 3) = false → rt = [] := by
    intro hf; apply hrend; simpa using hf
  obtain ⟨t,hk,ht,hte⟩ := PhaseRule.sound h.1 lt rt hL hR
  obtain ⟨z',hz',he'⟩ := runEq p w.cost he.symm ht
  obtain ⟨w',hw',hg⟩ := PhaseCert.allowed_sound ha
  have hzEq := he'.symm.trans hte
  rw [← hg] at hzEq
  exact ⟨w.cost,z',hk,hz',w.lo++lt,w.ro++rt,i',j',w',Stack.pushes_sound hlt _ hi',Stack.pushes_sound hrt _ hj',hw',hzEq⟩

theorem PhaseCert.entryInv {c : PhaseCert} {z : Z0} (h : ZEq z (secW false [] [259]))
    (hs : (c.R.pushes [259] 0).any (fun j => c.allowed 0 j false) = true) : c.Inv z := by
  obtain ⟨j,hj,hij⟩ := List.any_eq_true.mp hs
  obtain ⟨w,hw,hg⟩ := PhaseCert.allowed_sound hij
  rw [← hg] at h
  exact ⟨[],[259],0,j,w,.nil,Stack.pushes_sound .nil [259] hj,hw,h⟩

theorem PhaseCert.live {p : PartialMachine} {c : PhaseCert} (hc : c.check p = true) {entry : Nat} {z : Z0}
    (he : run0 p entry ⟨0,[],[]⟩ = some z) (hi : c.Inv z) (k : Nat) :
    ∃ t u, k ≤ t ∧ run0 p t ⟨0,[],[]⟩ = some u ∧ c.Inv u := by
  induction k with
  | zero => exact ⟨entry,z,by omega,he,hi⟩
  | succ k ih =>
    obtain ⟨t,u,ht,hu,hi'⟩ := ih
    obtain ⟨v,w,hv,hw,hwi⟩ := PhaseCert.closed hc hi'
    exact ⟨t+v,w,by omega,join0 hu hw,hwi⟩

open BB6Coverage.Agent50Zipper

theorem PhaseCert.never {p : PartialMachine} {c : PhaseCert} (hc : c.check p = true) {entry : Nat} {z : Z0}
    (he : run0 p entry ⟨0,[],[]⟩ = some z) (hi : c.Inv z)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro k
  obtain ⟨t,u,ht,hr,_⟩ := PhaseCert.live hc he hi k
  have hz : (zrun p t start).map project = some u := (run_project p t start).trans hr
  cases h : zrun p t start with
  | none => simp [h] at hz
  | some zz =>
    have H := zrun_sound p m hm t start zz h
    rw [start_embed] at H
    rw [show t=k+(t-k) by omega,run_append] at H
    cases he : run m k blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms PhaseRule.sound
#print axioms PhaseCert.closed
#print axioms PhaseCert.never
end BB6.Agent4Raw56.LE23919
