import FARCheck
import ExcursionCounterCore

set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace BB6.Agent3ExcursionCounter
open BB6Coverage BB6Coverage.FAR

inductive Variant where
  | one | two | three
  deriving DecidableEq

def table : Variant → PartialMachine
  | .one => fromCodes [7,12,11,14,14,5,0,16,20,7,24,13]
  | .two => fromCodes [7,12,11,14,14,5,0,16,20,7,24,7]
  | .three => fromCodes [7,12,11,14,14,5,0,16,22,7,24,15]

structure ZConfig where
  state : Fin 6
  left : List Bool
  right : List Bool
  deriving DecidableEq

def bitsL : List Nat → List Bool := List.flatMap fun b => [b/2%2=1, b%2=1]
def bitsR : List Nat → List Bool := List.flatMap fun b => [b%2=1, b/2%2=1]

def encode (c : BConfig) : ZConfig :=
  let l := bitsL c.left
  let r := bitsR c.right
  if c.leftEntry then ⟨⟨c.state%6, by omega⟩,l,r⟩
  else ⟨⟨c.state%6, by omega⟩,l.tail,l.headD false :: r⟩

def zstep (p : PartialMachine) (z : ZConfig) : Option ZConfig :=
  match p (z.state,z.right.headD false) with
  | some (some mv) => some (if mv.right then
        ⟨mv.next,mv.write::z.left,z.right.tail⟩
      else ⟨mv.next,z.left.tail,z.left.headD false::mv.write::z.right.tail⟩)
  | _ => none

def zrun (p : PartialMachine) : Nat → ZConfig → Option ZConfig
  | 0,z => some z
  | n+1,z => (zrun p n z).bind (zstep p)

def ZRep (c : Config) (z : ZConfig) : Prop := c.state=z.state ∧ Represents c z.left z.right

theorem zstep_sound (p : PartialMachine) (m : Machine) (hm : compatible p m)
    {c : Config} {z z' : ZConfig} (hr : ZRep c z) (hs : zstep p z = some z') :
    ∃ d, rawStep m c=some d ∧ ZRep d z' := by
  have hread : readSlot c = (z.state,z.right.headD false) := by
    simp [readSlot,hr.1,rep_read hr.2]
  unfold zstep at hs
  cases h : p (z.state,z.right.headD false) with
  | none => simp only [h] at hs; contradiction
  | some t =>
    cases t with
    | none => simp only [h] at hs; contradiction
    | some mv =>
      have hraw : rawStep m c = some (applyMove c mv) := by
        rw [rawStep,hread,hm _ _ h]
        rfl
      cases hd : mv.right with
      | false =>
        simp only [h,hd, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq] at hs
        subst z'
        exact ⟨_,hraw,rfl,rep_left hr.2 mv hd⟩
      | true =>
        simp only [h,hd, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq] at hs
        subst z'
        exact ⟨_,hraw,rfl,rep_right hr.2 mv hd⟩

theorem zrun_sound (p : PartialMachine) (m : Machine) (hm : compatible p m)
    (n : Nat) {c : Config} {z z' : ZConfig} (hr : ZRep c z) (hs : zrun p n z = some z') :
    ∃ d, run m n c=some d ∧ ZRep d z' := by
  induction n generalizing z' with
  | zero =>
    simp [zrun] at hs
    subst z'
    exact ⟨c,rfl,hr⟩
  | succ n ih =>
    cases h : zrun p n z with
    | none => simp [zrun,h] at hs
    | some y =>
      obtain ⟨d,hd,hy⟩ := ih h
      obtain ⟨e,he,hrep⟩ := zstep_sound p m hm hy (by simpa [zrun,h] using hs)
      exact ⟨e,by simp [run,hd,he],hrep⟩

def BRep (c : Config) (b : BConfig) : Prop := ZRep c (encode b)

def SourcePath (m : Machine) (a b : BConfig) : Prop :=
  ∀ c, BRep c a → ∃ n d, 0<n ∧ run m n c=some d ∧ BRep d b

theorem source_of_zrun (v : Variant) (m : Machine) (hm : compatible (table v) m)
    {a b : BConfig} {n : Nat} (hn : 0<n)
    (hs : zrun (table v) n (encode a) = some (encode b)) : SourcePath m a b := by
  intro c hc
  obtain ⟨d,hd,hr⟩ := zrun_sound _ m hm n hc hs
  exact ⟨n,d,hn,hd,hr⟩

theorem run_append (m : Machine) (a b : Nat) (c : Config) :
    run m (a+b) c = (run m a c).bind (run m b) := by
  induction b with
  | zero => cases h : run m a c <;> simp [run,h]
  | succ b ih =>
    rw [Nat.add_succ,run,ih]
    cases h : run m a c <;> simp [run,h]

theorem SourcePath.trans {m : Machine} {a b c : BConfig}
    (h₁ : SourcePath m a b) (h₂ : SourcePath m b c) : SourcePath m a c := by
  intro x hx
  obtain ⟨n,y,hn,hy,hrep⟩ := h₁ x hx
  obtain ⟨k,z,hk,hz,hrep'⟩ := h₂ y hrep
  exact ⟨n+k,z,by omega,by simp [run_append,hy,hz],hrep'⟩

-- Local two-block and one-block traces. These are checked by reduction with
-- arbitrary external stacks l and r, not by evaluating an authentic root prefix.
theorem local_rd3 (v : Variant) (l r) :
    zrun (table v) 3 (encode (R 3 (3::l) r)) = some (encode (L 2 (3::l) r)) := by
  cases v <;> rfl

theorem local_rd22 (v : Variant) (l r) :
    zrun (table v) (if v = .two then 9 else 11) (encode (R 3 (2::2::l) r)) = some (encode (L 1 (1::2::l) r)) := by
  cases v <;> rfl

theorem local_rd32 (v : Variant) (l r) :
    zrun (table v) (if v = .two then 9 else 11) (encode (R 3 (2::3::l) r)) = some (encode (L 1 (1::3::l) r)) := by
  cases v <;> rfl

theorem local_rd1 (v : Variant) (l r) :
    zrun (table v) 2 (encode (R 3 (1::l) r)) = some (encode (R 3 l (0::r))) := by
  cases v <;> rfl

theorem local_ra2 (v : Variant) (l r) :
    zrun (table v) 2 (encode (R 0 (2::l) r)) = some (encode (R 0 l (0::r))) := by
  cases v <;> rfl

theorem local_re1 (v : Variant) (l r) :
    zrun (table v) (if v = .two then 3 else 5) (encode (R 4 (1::l) r)) = some (encode (L 2 (3::l) r)) := by
  cases v <;> rfl

theorem local_lb0 (v : Variant) (l r) :
    zrun (table v) 3 (encode (L 1 l (0::r))) = some (encode (R 4 l (2::r))) := by
  cases v <;> rfl

theorem local_lb1 (v : Variant) (l r) :
    zrun (table v) 1 (encode (L 1 l (1::r))) = some (encode (R 3 l (1::r))) := by
  cases v <;> rfl

theorem local_lb2 (v : Variant) (l r) :
    zrun (table v) 2 (encode (L 1 l (2::r))) = some (encode (L 1 (1::l) r)) := by
  cases v <;> rfl

theorem local_lb3 (v : Variant) (l r) :
    zrun (table v) 1 (encode (L 1 l (3::r))) = some (encode (R 3 l (3::r))) := by
  cases v <;> rfl

theorem local_lc0 (v : Variant) (l r) :
    zrun (table v) 1 (encode (L 2 l (0::r))) = some (encode (R 3 l (1::r))) := by
  cases v <;> rfl

theorem local_lc1 (v : Variant) (l r) :
    zrun (table v) 2 (encode (L 2 l (1::r))) = some (encode (L 2 (2::l) r)) := by
  cases v <;> rfl

theorem local_lc2 (v : Variant) (l r) :
    zrun (table v) 1 (encode (L 2 l (2::r))) = some (encode (R 3 l (3::r))) := by
  cases v <;> rfl

theorem local_lc3 (v : Variant) (l r) :
    zrun (table v) 3 (encode (L 2 l (3::r))) = some (encode (R 0 l (2::r))) := by
  cases v <;> rfl

theorem local_ra13 (v : Variant) (l r) :
    zrun (table v) (if v = .two then 11 else 13) (encode (R 0 (3::1::l) r)) = some (encode (L 2 (2::3::l) r)) := by
  cases v <;> rfl

theorem local_ra23 (v : Variant) (l r) :
    zrun (table v) 9 (encode (R 0 (3::2::l) r)) = some (encode (L 1 (1::2::l) r)) := by
  cases v <;> rfl

theorem local_ra33 (v : Variant) (l r) :
    zrun (table v) 9 (encode (R 0 (3::3::l) r)) = some (encode (L 1 (1::3::l) r)) := by
  cases v <;> rfl

theorem local_blank (v : Variant) :
    zrun (table v) 2 (encode (L 0 [] [])) = some (encode (L 2 [3] [])) := by
  cases v <;> rfl

-- Grow uses the implicit blank beyond the written 1, so a trailing zero may
-- be explicit in the block representation but absent in the zipper run.
def growZ (l : List Nat) : ZConfig :=
  ⟨3,(bitsL l).tail,(bitsL l).headD false :: true :: []⟩

theorem local_grow (v : Variant) (l) :
    zrun (table v) 1 (encode (L 2 l [])) = some (growZ l) := by
  cases v <;> rfl

theorem grow_rep (c : Config) (l) (h : ZRep c (growZ l)) : BRep c (R 3 l [1]) := by
  refine ⟨h.1,h.2.1,?_⟩
  intro i
  rw [h.2.2 i]
  cases i with
  | zero => rfl
  | succ i => cases i with
    | zero => rfl
    | succ i => cases i <;> rfl

theorem path_sound (v : Variant) (m : Machine) (hm : compatible (table v) m)
    {a b : BConfig} (h : Path a b) : SourcePath m a b := by
  induction h with
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rd3 l r => exact source_of_zrun v m hm (by decide) (local_rd3 v l r)
  | rd22 l r => exact source_of_zrun v m hm (by cases v <;> decide) (local_rd22 v l r)
  | rd32 l r => exact source_of_zrun v m hm (by cases v <;> decide) (local_rd32 v l r)
  | rd1 l r => exact source_of_zrun v m hm (by decide) (local_rd1 v l r)
  | ra2 l r => exact source_of_zrun v m hm (by decide) (local_ra2 v l r)
  | re1 l r => exact source_of_zrun v m hm (by cases v <;> decide) (local_re1 v l r)
  | lb0 l r => exact source_of_zrun v m hm (by decide) (local_lb0 v l r)
  | lb1 l r => exact source_of_zrun v m hm (by decide) (local_lb1 v l r)
  | lb2 l r => exact source_of_zrun v m hm (by decide) (local_lb2 v l r)
  | lb3 l r => exact source_of_zrun v m hm (by decide) (local_lb3 v l r)
  | lc0 l r => exact source_of_zrun v m hm (by decide) (local_lc0 v l r)
  | lc1 l r => exact source_of_zrun v m hm (by decide) (local_lc1 v l r)
  | lc2 l r => exact source_of_zrun v m hm (by decide) (local_lc2 v l r)
  | lc3 l r => exact source_of_zrun v m hm (by decide) (local_lc3 v l r)
  | ra13 l r => exact source_of_zrun v m hm (by cases v <;> decide) (local_ra13 v l r)
  | ra23 l r => exact source_of_zrun v m hm (by decide) (local_ra23 v l r)
  | ra33 l r => exact source_of_zrun v m hm (by decide) (local_ra33 v l r)
  | blank => exact source_of_zrun v m hm (by decide) (local_blank v)
  | grow l =>
    intro c hc
    obtain ⟨d,hd,hr⟩ := zrun_sound _ m hm 1 hc (local_grow v l)
    exact ⟨1,d,by decide,hd,grow_rep d l hr⟩

theorem checkpoints (v : Variant) (m : Machine) (hm : compatible (table v) m) :
    ∀ k, ∃ n c, k+1 ≤ n ∧ run m n blank = some c ∧ BRep c (L 2 (canon k []) []) := by
  intro k
  induction k with
  | zero =>
    have hb : BRep blank (L 0 [] []) := ⟨rfl,rep_blank⟩
    obtain ⟨n,c,hn,hc,hr⟩ := path_sound v m hm root blank hb
    exact ⟨n,c,by omega,hc,hr⟩
  | succ k ih =>
    obtain ⟨n,c,hn,hc,hr⟩ := ih
    obtain ⟨j,d,hj,hd,hrep⟩ := path_sound v m hm (grow_canon k) c hr
    exact ⟨n+j,d,by omega,by simp [run_append,hc,hd],hrep⟩

theorem never (v : Variant) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro k
  obtain ⟨n,c,hn,hc,_⟩ := checkpoints v m hm k
  cases hk : run m k blank with
  | some d => rfl
  | none =>
    have he : n = k+(n-k) := by omega
    have hnone : run m n blank = none := by
      rw [he]
      exact run_none_add m blank k (n-k) hk
    simp [hc] at hnone

theorem cover (v : Variant) : Cover NeverHalts (table v) := .leaf _ (never v)

theorem coverOne : Cover NeverHalts (fromCodes [7,12,11,14,14,5,0,16,20,7,24,13]) := cover .one
theorem coverTwo : Cover NeverHalts (fromCodes [7,12,11,14,14,5,0,16,20,7,24,7]) := cover .two
theorem coverThree : Cover NeverHalts (fromCodes [7,12,11,14,14,5,0,16,22,7,24,15]) := cover .three

#print axioms coverOne
#print axioms coverTwo
#print axioms coverThree
end BB6.Agent3ExcursionCounter
