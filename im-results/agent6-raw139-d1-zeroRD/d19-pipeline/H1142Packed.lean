import H1142RightDriver

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent6H1142

/-- Packed zipper encoding, adapted from agent13-raw120-late1341/PackedZipper.
    This version adds extensional equality of decoded tapes, needed for
    replacing the seed's left half by an explicitly padded stock. -/
def pack : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * pack bs

theorem pack_head (xs : List Bool) : pack xs % 2 = (xs.headD false).toNat := by
  cases xs with
  | nil => rfl
  | cons b bs => cases b <;> simp [pack, Bool.toNat] <;> omega

theorem pack_tail (xs : List Bool) : pack xs / 2 = pack xs.tail := by
  cases xs with
  | nil => rfl
  | cons b bs => cases b <;> simp [pack, Bool.toNat] <;> omega

theorem pack_getD {xs ys : List Bool} (h : pack xs = pack ys) (i : Nat) :
    xs.getD i false = ys.getD i false := by
  induction i generalizing xs ys with
  | zero =>
    have hh : (xs.headD false).toNat = (ys.headD false).toNat := by
      rw [← pack_head,← pack_head,h]
    rw [← headD_getD,← headD_getD]
    cases hx : xs.headD false <;> cases hy : ys.headD false <;> rw [hx,hy] at hh <;> contradiction
  | succ i ih =>
    rw [← getD_tail,← getD_tail]
    apply ih
    rw [← pack_tail,← pack_tail,h]

structure Packed where
  q : Fin 6
  l : Nat
  r : Nat
  deriving DecidableEq, Repr

def encode (z : Z) : Packed := ⟨z.q, pack z.l, pack z.r⟩
def readP (z : Packed) : Slot := (z.q, z.l % 2 == 1)

theorem encode_read (z : Z) : readP (encode z) = (z.q, z.l.headD false) := by
  unfold readP encode
  rw [pack_head]
  cases z.l.headD false <;> rfl

def moveP (mv : Move) (z : Packed) : Packed :=
  if mv.right then
    ⟨mv.next, z.r % 2 + 2 * (mv.write.toNat + 2 * (z.l / 2)), z.r / 2⟩
  else
    ⟨mv.next, z.l / 2, mv.write.toNat + 2 * z.r⟩

theorem encode_move (mv : Move) (z : Z) : encode (move mv z) = moveP mv (encode z) := by
  cases h : mv.right <;> simp [encode, move, moveP, h, pack, pack_head, pack_tail]

def stepP (p : PartialMachine) (z : Packed) : Option Packed :=
  ((p (readP z)).bind id).map (fun mv => moveP mv z)

theorem encode_step (p : PartialMachine) (z : Z) :
    (step p z).map encode = stepP p (encode z) := by
  unfold step stepP
  rw [encode_read]
  cases h : (p (z.q,z.l.headD false)).bind id with
  | none => rfl
  | some mv => simp [encode_move]

def runP (p : PartialMachine) : Nat → Packed → Option Packed
  | 0,z => some z
  | n+1,z => (stepP p z).bind (runP p n)

theorem encode_run (p : PartialMachine) (n : Nat) (z : Z) :
    (zrun p n z).map encode = runP p n (encode z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [zrun,runP,← encode_step]
    cases h : step p z with
    | none => rfl
    | some t => exact ih t

theorem runP_add (p : PartialMachine) (n k : Nat) (z : Packed) :
    runP p (n+k) z = (runP p n z).bind (runP p k) := by
  induction n generalizing z with
  | zero => simp [runP]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [runP]
    cases stepP p z with
    | none => rfl
    | some t => exact ih t

theorem joinP {p : PartialMachine} {n k : Nat} {a b c : Packed}
    (h : runP p n a = some b) (g : runP p k b = some c) :
    runP p (n+k) a = some c := by
  rw [runP_add,h]; exact g

theorem encode_embed {z w : Z} (hh : z.h = w.h) (he : encode z = encode w) :
    embed z = embed w := by
  have hq : z.q = w.q := congrArg Packed.q he
  have hl : pack z.l = pack w.l := congrArg Packed.l he
  have hr : pack z.r = pack w.r := congrArg Packed.r he
  unfold embed
  rw [hq,hh]
  congr 1
  funext x
  simp only [atCell,hh,pack_getD hl,pack_getD hr]

#print axioms encode_embed
#print axioms encode_run
end BB6.Agent6H1142.Interaction
