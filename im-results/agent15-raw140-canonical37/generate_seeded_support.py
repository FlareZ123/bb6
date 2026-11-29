"""Generate a proof-preserving reached-configuration variant of BlockFAR.

The ordinary blank-seed checker has an extra blank-acceptance conjunct.
The new variant checks the same closure rows but proves reachability and
membership of a finite concrete entry by an independent block walk.
The generated proof copies the original closure lemma with the weaker
base check; Lean checks the whole source, including the copied lemma.
"""
from pathlib import Path
import re
import subprocess
import sys

DIR=Path(__file__).resolve().parent
BLOCK=DIR.parent/"agent13-block-far"

def specialize_seed(width):
    suffix="" if width==3 else str(width)
    source=(BLOCK/f"BlockFAR{suffix}.lean").read_text()
    a=source.index("theorem Data.closed ")
    z=source.index("/-- Finite certificate soundness",a)
    closure=source[a:z].replace("theorem Data.closed ","theorem Data.seedClosed ").replace("C.Valid M","C.SeedValid M").replace("Data.baseCheck","Data.seedBaseCheck").replace("hb.1.1","hb.1")
    assert "C.Valid M" not in closure and "hb.1.1" not in closure
    ns="BB6BlockFAR"+suffix
    body=f"""import BlockFAR{suffix}
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace {ns}

def Data.seedBaseCheck {{d n}} (C : Data d n) : Bool :=
  decide (C.push C.start Sym.zero = some C.start) &&
    (List.finRange (n+1)).all C.zeroCheck

def Data.SeedValid {{d n}} (C : Data d n) (M : Table) : Prop :=
  C.seedBaseCheck = true ∧ C.predCheck = true ∧ C.rowsCheck M = true

"""+closure+"""
-- Constructive membership checking for a specified finite block word.
def Data.acceptCheck {d n} (C : Data d n) : List Sym → Node n → Bool
  | [],v => C.zero v
  | a::r,v => (C.targets v a).any (C.acceptCheck r)

theorem Data.acceptCheck_sound {d n} (C : Data d n) (r : List Sym) (v : Node n)
    (h : C.acceptCheck r v = true) : C.accept r v := by
  induction r generalizing v with
  | nil => exact h
  | cons a r ih =>
    obtain ⟨t,ht,he⟩ := List.any_eq_true.mp h
    exact ⟨t,ht,ih t he⟩

def Data.entryCheck {d n} (C : Data d n) (c : BlockConfig) : Bool :=
  match C.leftVal c.l with
  | none => false
  | some l => C.acceptCheck c.r (C.control l c.q c.dir)

theorem Data.entryCheck_sound {d n} (C : Data d n) (c : BlockConfig)
    (h : C.entryCheck c = true) : C.Invariant c := by
  cases he : C.leftVal c.l with
  | none => simp [Data.entryCheck,he] at h
  | some l =>
    exact ⟨l,he,C.acceptCheck_sound _ _ (by simpa [Data.entryCheck,he] using h)⟩

deriving instance DecidableEq for BlockConfig

/-- Finite block-entry walk including its exact primitive cost. -/
def seedWalk (M : Table) : Nat → BlockConfig → Option (Nat × BlockConfig)
  | 0,c => some (0,c)
  | n+1,c => do
    let e ← blockExit M c.q c.dir (c.r.headD Sym.zero)
    let (k,d) ← seedWalk M n (c.next e.q e.dir e.w)
    pure (e.steps+k,d)

theorem seedWalk_sound (M : Table) (n : Nat) (c : BlockConfig) (k : Nat) (d : BlockConfig)
    (h : seedWalk M n c = some (k,d)) : run M k c.render = some d.render := by
  induction n generalizing c k d with
  | zero =>
    simp [seedWalk] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | succ n ih =>
    rw [seedWalk] at h
    cases he : blockExit M c.q c.dir (c.r.headD Sym.zero) with
    | none => rw [he] at h; contradiction
    | some e =>
      rw [he] at h
      change ((seedWalk M n (c.next e.q e.dir e.w)).bind fun x => some (e.steps+x.1,x.2)) = some (k,d) at h
      cases hw : seedWalk M n (c.next e.q e.dir e.w) with
      | none => rw [hw] at h; contradiction
      | some pair =>
        rcases pair with ⟨j,y⟩
        rw [hw] at h
        change some (e.steps+j,y) = some (k,d) at h
        obtain ⟨hk,hd⟩ := Prod.mk.inj (Option.some.inj h)
        subst k
        subst d
        rw [run_add,(macro_sound M c e he).2]
        exact ih _ _ _ hw

/-- An arbitrary checked reachable entry suffices. No claim is made about
    the behaviour from any other configuration or from an unverified seed. -/
theorem Data.seedSound {d n} (C : Data d n) (M : Table) (h : C.SeedValid M)
    (i k : Nat) (c : BlockConfig)
    (hw : seedWalk M i blockBlank = some (k,c))
    (hc : C.entryCheck c = true) :
    ∀ t, ∃ x, run M t primBlank = some x := by
  have hr := seedWalk_sound M i blockBlank k c hw
  rw [render_blank] at hr
  have hf := forever_of_invariant M C.Invariant (C.seedClosed M h) c (C.entryCheck_sound c hc)
  intro t
  by_cases ht : k ≤ t
  · obtain ⟨x,hx⟩ := hf (t-k)
    refine ⟨x,?_⟩
    rw [show t=k+(t-k) by omega,run_add,hr]
    exact hx
  · rw [show k=t+(k-t) by omega,run_add] at hr
    cases hp : run M t primBlank with
    | none => simp [hp] at hr
    | some x => exact ⟨x,rfl⟩

#print axioms Data.seedClosed
#print axioms seedWalk_sound
#print axioms Data.seedSound
end """+ns+"\n"
    (DIR/f"SeededBlockFAR{suffix}.lean").write_text(body)

if __name__=="__main__":
    widths=list(map(int,sys.argv[1:])) or [2,4,5]
    others=[w for w in widths if w not in (2,3)]
    if others:
        subprocess.run([sys.executable,str(BLOCK/"specialize.py"),*map(str,others)],check=True)
    for w in widths: specialize_seed(w)
