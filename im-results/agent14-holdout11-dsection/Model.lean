import Lean
namespace BB6Coverage
structure Move where
  write : Bool
  right : Bool
  next : Fin 6
abbrev PartialMachine := (Fin 6 × Bool) → Option (Option Move)
namespace Agent31Pump
structure Z0 where
  q : Fin 6
  l : List Bool
  r : List Bool
  deriving DecidableEq, Repr
def move0 (mv : Move) (z : Z0) : Z0 :=
  if mv.right then
    ⟨mv.next,z.r.headD false::mv.write::z.l.tail,z.r.tail⟩
  else ⟨mv.next,z.l.tail,mv.write::z.r⟩
def step0 (p : PartialMachine) (z : Z0) : Option Z0 :=
  ((p (z.q,z.l.headD false)).bind id).map (fun mv => move0 mv z)
def run0 (p : PartialMachine) : Nat → Z0 → Option Z0
  | 0,z => some z
  | n+1,z => (step0 p z).bind (run0 p n)
end Agent31Pump
end BB6Coverage
