"""Emit a Lean proof bank for discovered linear growth leaves.

Discovery is untrusted. Each literal symbolic atom and the resulting growth
theorem is checked by Lean, and OrbitTree checks exact row equality at use.
"""
from pathlib import Path
import sweep_synth as synth

def write_bank(prefix, proofs, out):
    out=Path(out)
    imports=['Box27ReturnBank']
    entries=[]
    if prefix=="Box27Orbit02V20":
        mod="Box27D02V20QuinaryCounter"
        imports.append(mod)
        ns="BB6.Agent49."+mod
        entries.append(f"fromNever B {ns}.table {ns}.never")
    if prefix=="Box27Orbit02V18":
        mod="Box27D02V18BinaryCounter"
        imports.append(mod)
        ns="BB6.Agent49."+mod
        entries.append(f"fromNever B {ns}.table {ns}.never")
    if prefix=="Box27Orbit02V06":
        mod="Box27D02V06AlternatingCounter"
        imports.append(mod)
        ns="BB6.Agent49."+mod
        entries.extend(f"fromNever B ({ns}.table {v}) ({ns}.never {v})" for v in ["false","true"])
    if prefix=="Box27Orbit02V06":
        mod="Box27D02V06FourPhase"
        imports.append(mod)
        ns="BB6.Agent49."+mod
        entries.append(f"fromNever B {ns}.table {ns}.never")
    if prefix=="Box27Orbit02V06":
        mod="Box27D02V06NestedEight"
        imports.append(mod)
        ns="BB6.Agent49."+mod
        entries.append(f"fromNever B {ns}.table {ns}.never")
    if prefix=="Box27Orbit02V06":
        mod="Box27D02V06Exponential"
        imports.append(mod)
        ns="BB6.Agent49."+mod
        entries.append(f"fromNever B {ns}.table {ns}.never")
    if prefix=="Box27Orbit02V06":
        mod="Box27D02V06SafeSweep"
        imports.append(mod)
        ns="BB6.Agent49."+mod
        entries.extend(f"fromNever B ({ns}.table {v}) ({ns}.never {v})" for v in ["false","true"])
    if prefix=="Box27Orbit02V06":
        mod="Box27D02V06Doubling"
        imports.append(mod)
        ns="BB6.Agent49."+mod
        entries.extend(f"fromNever B ({ns}.table {v}) ({ns}.never {v})" for v in ["false","true"])
    if prefix=="Box27Orbit03V06":
        mod="Box27D03V06Unary"
        imports.append(mod)
        ns="BB6.Agent49."+mod
        entries.extend(f"fromNever B ({ns}.table {v}) ({ns}.never {v})" for v in ["false","true"])
    if prefix=="Box27Orbit14V03":
        imports.extend(["Box27D14V03Counter","Box27D14V03CapCounter","Box27D14V03QuadCounter"])
        ns="BB6.Agent49.Box27D14V03Counter"
        entries.extend(f"fromNever B ({ns}.table .{v}) ({ns}.never .{v})" for v in
                       ["eLeft","aLeft","eRight","dLeft","bLeft"])
        for mod in ["Box27D14V03CapCounter","Box27D14V03QuadCounter"]:
            ns="BB6.Agent49."+mod
            entries.append(f"fromNever B {ns}.table {ns}.never")
    if prefix=="Box27Orbit14V20":
        imports.extend(["Box27D14V20Counter","Box27D14V20Trit"])
        ns="BB6.Agent49.Box27D14V20Counter"
        entries.extend(f"fromNever B ({ns}.table {v}) ({ns}.never {v})" for v in range(4))
        ns="BB6.Agent49.Box27D14V20Trit"
        entries.extend(f"fromNever B ({ns}.table {v}) ({ns}.never {v})" for v in ["false","true"])
    if prefix=="Box27Orbit16V01":
        mod="Box27D16V01Counter"
        imports.append(mod)
        ns="BB6.Agent49."+mod
        entries.append(f"fromNever B {ns}.table {ns}.never")
    if prefix=="Box27Orbit16V17":
        imports.extend(["Box27D16V17Counter","Box27D16V17RightCounter","Box27D16V17OffsetCounter"])
        ns="BB6.Agent49.Box27D16V17Counter"
        entries.extend(f"fromNever B ({ns}.table .{v}) ({ns}.never .{v})" for v in ["a","b"])
        for mod in ["Box27D16V17RightCounter","Box27D16V17OffsetCounter"]:
            ns="BB6.Agent49."+mod
            entries.append(f"fromNever B {ns}.table {ns}.never")
    if prefix=="Box27Orbit16V20":
        mod="Box27D16V20PairedCounter"
        imports.append(mod)
        ns="BB6.Agent49."+mod
        entries.append(f"fromNever B {ns}.table {ns}.never")
    for lo in range(0,len(proofs),16):
        mod=f'{prefix}Synth{lo//16:03d}'
        imports.append(mod)
        source=synth.HEADER
        for i,(row,res) in enumerate(proofs[lo:lo+16],start=lo):
            source+=synth.emit(row,res,i)
            ns=f'BB6.Agent49.{mod}.R{i:03d}'
            entries.append(f'fromNever B {ns}.p {ns}.never')
        source+='end BB6.Agent49.Box27LinearSweeps\n'
        (out/(mod+'.lean')).write_text(source.replace('Box27LinearSweeps',mod))
    mod=prefix+'Bank'
    source=''.join(f'import {m}\n' for m in imports)+f'''set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.{mod}
open BB6Coverage BB6.Agent49.Box27ProofBank

def bank (B : Nat) : Array (Certified B) := BB6.Agent49.Box27ReturnBank.bank B ++ #[
  '''+',\n  '.join(entries)+f'''
]

def known (B : Nat) : Array PartialMachine := tables B (bank B)

theorem knownGood (B : Nat) :
    ∀ (i : Nat) (q : PartialMachine), (known B)[i]? = some q →
      BB6.Agent49.Box27Slice.Good B q := by
  intro i q h
  exact tables_good B (bank B) i q h

#print axioms knownGood
end BB6.Agent49.{mod}
'''
    (out/(mod+'.lean')).write_text(source)
