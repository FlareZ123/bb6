#!/usr/bin/env python3
"""Assemble the complete Raw139 D0=1LF Cover from the 206 certified regions.

The balanced interval proof avoids a single 206-way disjunction and a
context containing all 206 potentially enormous audit propositions.
Every leaf proves the exact region table and audit identity in Lean.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path


def build(plan: dict | None = None) -> str:
    if plan is not None and len(plan["ordinary_regions"]) != 206:
        raise ValueError("expected exactly 206 ordinary regions")
    lines = [
        *(f"import D0LF1OrdinaryShard{i}" for i in range(16)),
        "import Raw139D0LF1ConditionalSpine",
        "import F067RayComplete",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
        "open BB6Coverage",
        "namespace BB6.Agent3D0LF1Aggregate",
        "",
        "def audits : BB6.Agent3D0LF1Spine.Audits := fun i =>",
        "  match i.val with",
    ]
    for i in range(205):
        lines.append(f"  | {i} => BB6.Agent3D0LF1Ordinary.tR{i}")
    lines.append("  | _ => BB6.Agent3D0LF1Ordinary.tR205")
    s = "\n".join(lines) + "\n"
    s += """
theorem f067_table_eq :
    BB6.Agent3D0LF1Spine.pF067 = BB6.Agent3F067.ctr :=
  BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)

theorem safe3506 : BB6.Agent3D0LF1Spine.Safe3506 := by
  intro m hm
  have hm' : BB6Coverage.compatible BB6.Agent3F067.ctr m := by
    rw [← f067_table_eq]
    exact hm
  exact BB6.Agent3F067.f067_weighted_cover.sound m hm'


open BB6.Agent3D0LF1Spine BB6.Agent3D0LF1Ordinary
open BB6.Agent48PackedPrefix BB6.Agent3PackedAudit BB6.Agent3Raw139D0OneLFTarget
set_option maxHeartbeats 2000000

-- Each theorem transports one already-certified packed audit, without reducing it.
def auditOK (i : Fin 206) : Prop :=
  packedPrefixCheck finiteBound (regionTable i) (audits i) = true

private theorem intervalSingle (P : Fin 206 → Prop) (n : Nat) (hn : n < 206)
    (h : P ⟨n, hn⟩) : ∀ i : Fin 206, n ≤ i.val → i.val < n+1 → P i := by
  intro i hl hh
  have he : i = ⟨n, hn⟩ := Fin.ext (by change i.val = n; omega)
  exact he ▸ h

private theorem intervalSplit (P : Fin 206 → Prop) (lo mid hi : Nat)
    (hl : ∀ i : Fin 206, lo ≤ i.val → i.val < mid → P i)
    (hr : ∀ i : Fin 206, mid ≤ i.val → i.val < hi → P i) :
    ∀ i : Fin 206, lo ≤ i.val → i.val < hi → P i := by
  intro i hlo hhi
  by_cases h : i.val < mid
  · exact hl i hlo h
  · exact hr i (Nat.le_of_not_gt h) hhi
"""
    for i in range(206):
        s += f"""
private theorem checkedR{i} : auditOK (⟨{i}, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨{i}, by decide⟩ : Fin 206) = pR{i} := rfl
  have ha : audits (⟨{i}, by decide⟩ : Fin 206) = tR{i} := rfl
  rw [hp, ha]
  exact hR{i}
"""

    def node(lo: int, hi: int) -> str:
        nonlocal s
        name = f"checkedRange{lo}_{hi}"
        typ = f"∀ i : Fin 206, {lo} ≤ i.val → i.val < {hi} → auditOK i"
        if hi - lo == 1:
            proof = f"intervalSingle auditOK {lo} (by decide) checkedR{lo}"
        else:
            mid = (lo + hi) // 2
            left, right = node(lo, mid), node(mid, hi)
            proof = f"intervalSplit auditOK {lo} {mid} {hi} {left} {right}"
        s += f"\nprivate theorem {name} : {typ} :=\n  {proof}\n"
        return name

    root = node(0, 206)
    s += f"""
theorem checkedAudits : BB6.Agent3D0LF1Spine.CheckedAudits audits := by
  intro i
  exact {root} i (Nat.zero_le _) i.isLt

"""
    s += """theorem parent_cover :
    BB6Coverage.Cover
      (BB6.Agent13BlankDelay.WeightedBound BB6.Agent3Raw139D0OneLFTarget.largeBound)
      BB6.Agent3D0LF1Spine.pRoot :=
  BB6.Agent3D0LF1Spine.parent_cover_conditional audits checkedAudits safe3506

theorem parent_champion_cover :
    BB6Coverage.Cover
      (BB6.Agent13BlankDelay.WeightedBound (BB6ChampionArithmetic.proposedTM63Moves + 7))
      BB6.Agent3D0LF1Spine.pRoot := by
  exact BB6.Agent3Raw139D0OneLFTarget.lift_hybrid_cover
    BB6.Agent3D0LF1Spine.pRoot parent_cover

#print axioms parent_champion_cover
end BB6.Agent3D0LF1Aggregate
"""
    return s


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("plan", type=Path, nargs="?", help="optional replay plan")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    plan = json.loads(args.plan.read_text(encoding="utf-8")) if args.plan else None
    source = build(plan)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(source, encoding="utf-8")
    print(f"Wrote {args.output} ({len(source.encode('utf-8'))} bytes), 206 region proofs")


if __name__ == "__main__":
    main()
