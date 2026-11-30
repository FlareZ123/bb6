"""Emit explicit packed-zipper checkpoints for an exact last-hole audit leaf.

The simulator supplies witnesses only. Each block is independently checked in
Lean, and the original zipCheck is recovered through a semantic theorem.
"""

BLOCK = 512


def emit_long_last(p, name, table, steps, slot_index, bound, slot_text, audit):
    raw = table.replace("_", "")
    moves = [raw[i:i+3] for i in range(0, len(raw), 3)]
    assert len(moves) == 12 and moves.count("---") == 1
    assert moves[slot_index] == "---"
    q = h = left = right = 0
    states = [(0, q, h, left, right)]
    for n in range(steps):
        mv = moves[2*q + left % 2]
        assert mv != "---", (n, mv)
        w, direction, next_q = int(mv[0]), mv[1], ord(mv[2])-ord("A")
        if direction == "R":
            left, right = right % 2 + 2*w + 4*(left//2), right//2
            h += 1
        else:
            assert direction == "L"
            left, right = left//2, w + 2*right
            h -= 1
        q = next_q
        if (n+1) % BLOCK == 0 or n+1 == steps:
            states.append((n+1, q, h, left, right))
    assert 2*q + left % 2 == slot_index
    assert states[-1][0] == steps
    ns = "BB6.Agent16PackedZip"
    helper = "BB6.Agent9Raw55LongQuery"
    start = "BB6Coverage.Agent31Pump.start"
    out = [f"def t_{name} : Audit := {audit}\n"]
    for j, (n,q,h,left,right) in enumerate(states):
        z = f"z_{name}_{j}"
        out.append(f"def {z} : {ns}.Packed := ⟨{q}, ({h}), {left}, {right}⟩\n")
        run = f"r_{name}_{j}"
        if j == 0:
            out.append(f"theorem {run} : {ns}.prun {p} 0 ({ns}.pack {start}) = some {z} := by decide\n")
            continue
        prev = f"z_{name}_{j-1}"
        block = f"b_{name}_{j}"
        k = n - states[j-1][0]
        out.append(f"theorem {block} : {ns}.prun {p} {k} {prev} = some {z} := by decide\n")
        if steps >= 30000:
            prior_n = states[j-1][0]
            out.append(f"theorem {run} : {ns}.prun {p} {n} ({ns}.pack {start}) = some {z} :=\n  BB6.Agent9Raw55IndexedLongQuery.append_at {p} {prior_n} {k} {n} ({ns}.pack {start}) {prev} {z} (by decide) r_{name}_{j-1} {block}\n")
        else:
            out.append(f"theorem {run} : {ns}.prun {p} {n} ({ns}.pack {start}) = some {z} :=\n  {helper}.append r_{name}_{j-1} {block}\n")
    j = len(states)-1
    out.append(f"theorem c_{name} : zipCheck {bound} {p} t_{name} = true :=\n  {helper}.last_of_run {bound} {p} {steps} {slot_text} z_{name}_{j} r_{name}_{j}\n    (by decide) (by decide) (by decide) (by decide)\n")
    return "".join(out)
