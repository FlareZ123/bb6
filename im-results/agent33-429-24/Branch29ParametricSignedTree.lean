import SignedSource

/-!
# Kernel-checked parametric branch-29 signed-block certificate

The checker splits an affine parameter only enough to make u mod 32 and D mod 16
constant.  It then explores the exact F/EF/SF block tree.  Every terminal family
must be Bad; non-Bad families must remain Safe and have at least one child.

This file currently certifies the finite symbolic computation for the 30 nonexceptional
source-root residues.  The separate theorem connecting this family checker to
Signed429.Closed is the next formalization step.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace BB429Branch29Parametric

structure Affine where
  uA : Nat
  uB : Nat
  dA : Nat
  dB : Nat
deriving DecidableEq, Repr

def lcmNat (a b : Nat) : Nat :=
  a / Nat.gcd a b * b

def period (f : Affine) : Nat :=
  lcmNat (32 / Nat.gcd f.uA 32) (16 / Nat.gcd f.dA 16)

def refine (f : Affine) (p r : Nat) : Affine :=
  ⟨f.uA * p, f.uA * r + f.uB, f.dA * p, f.dA * r + f.dB⟩

def aMod (u m : Nat) : Nat :=
  (m - ((u + 3) % m)) % m

def bMod (u d m : Nat) : Nat :=
  (6 + m - ((4 * u + d) % m)) % m

def allowed (u d : Nat) : Bool :=
  let x := aMod u 8
  let y := bMod u d 4
  (x == 0 && (y == 0 || y == 2)) ||
  (x == 1 && (y == 0 || y == 1 || y == 2)) ||
  (x == 2 && y == 2) ||
  (x == 3 && (y == 1 || y == 2 || y == 3)) ||
  (x == 4 && y == 2) ||
  (x == 5) ||
  (x == 6 && y == 2) ||
  (x == 7 && (y == 2 || y == 3))

def bad (u d : Nat) : Bool :=
  (!allowed u d) ||
  (aMod u 2 == 0 && bMod u d 8 != 2) ||
  (aMod u 8 == 7 && bMod u d 8 == 7) ||
  ((aMod u 16 == 1 || aMod u 16 == 5) && bMod u d 8 == 6) ||
  (aMod u 32 == 5 && bMod u d 16 == 1)

def safeFamily (f : Affine) : Bool :=
  if f.uB == 0 then false
  else if f.dB < 2 then false
  else if f.dA == 0 then f.dB != 4
  else if f.dB == 4 then false
  else if f.dB < 4 then (4 - f.dB) % f.dA != 0
  else true

def fChild (f : Affine) : Affine :=
  ⟨f.uA / 2, f.uB / 2, f.dA + 3 * f.uA, f.dB + 3 * f.uB + 3⟩

def efChild (f : Affine) : Affine :=
  ⟨f.uA + f.dA / 8, f.uB + (f.dB + 8) / 8,
    f.dA / 4, f.dB / 4 + 4⟩

def sfChild (f : Affine) : Affine :=
  ⟨f.uA + f.dA / 8, f.uB + (f.dB + 20) / 8,
    f.dA / 4, f.dB / 4 - 1⟩

def children (f : Affine) : List Affine :=
  if f.uB % 2 == 0 then
    [fChild f] ++ (if f.dB % 8 == 4 then [sfChild f] else [])
  else if f.dB % 8 == 0 then
    [efChild f]
  else
    []

def familyCert : Nat → Affine → Bool
  | 0, _ => false
  | fuel + 1, f =>
      let p := period f
      (List.range p).all fun r =>
        let g := refine f p r
        if bad g.uB g.dB then true
        else if !safeFamily g then false
        else
          let cs := children g
          (!cs.isEmpty) && cs.all (familyCert fuel)

def initial (r : Nat) : Affine :=
  ⟨294912, 144 * (r + 1), 589824, 288 * (r + 1) + 18⟩

def roster30 : List Nat :=
  [63,126,254,278,319,383,398,463,639,719,767,870,894,1023,1046,
   1071,1126,1174,1199,1231,1327,1382,1430,1599,1638,1678,1855,
   1934,1967,2046]

def all30 : Bool :=
  roster30.all fun r => familyCert 32 (initial r)

/-- The finite symbolic splitter closes every nonexceptional residue family,
for every value of its unbounded natural parameter. -/
theorem all30_true : all30 = true := by
  decide +kernel

end BB429Branch29Parametric
