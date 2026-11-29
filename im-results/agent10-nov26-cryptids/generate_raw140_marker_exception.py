"""Generate the fixed C-counter -> prep31 transduction used by Raw140 siblings 43/74.

The input frame X is arbitrary.  The generated Lean proof consists only of
block-step/sweep lemmas, so Lean checks the complete 143-step transition.
"""
from generate_raw140_marker_low import C, ONE, ZERO, block_exit, push, pop, fmt, symbols, cfg

SIMP = (
    "U,List.replicate_succ,List.replicate_zero,List.cons_append,List.append_assoc,"
    "List.append_nil,List.nil_append,Bool.false_eq_true,ite_false,ite_true,rep_cons,"
    "Szero,left_zero,right_zero,Nat.zero_add,Nat.add_zero,Nat.add_mul,Nat.mul_add,Nat.mul_comm"
)
MARKED = [2, 3] + [2] * 7 + [3, 1]


def derive():
    left = [(3, ONE), "X"]
    right = symbols(MARKED)
    q, direction = 1, 0
    body = []
    total = ZERO
    for _ in range(1000):
        if (
            (q, direction) == (4, 1)
            and left == [(2, ONE), (6, C(0, 0, 7)), (7, ONE), "X"]
            and right == symbols([3, 3, 1])
        ):
            return left, right, body, total

        before = cfg(q, direction, left, right)
        side = right if direction else left
        if side and side[0] == "X":
            raise RuntimeError(("unexpectedly read the arbitrary frame", q, direction, left, right))

        symbol, count = side[0] if side else (0, ONE)
        transition = block_exit(q, direction, symbol)
        if transition is None:
            raise RuntimeError(("undefined transition", q, direction, left, right))

        next_q, next_direction, written, cost = transition
        move = "R" if direction else "L"
        sweep = (next_q, next_direction) == (q, direction) and count != ONE and bool(side)
        repetitions = count if sweep else ONE
        pop(side, repetitions)
        left_text, right_text = fmt(left), fmt(right)

        if sweep:
            lemma = (
                f"sweep{move} base {q} (S {symbol}) (S {written}) "
                f"{cost} {repetitions.lean()} {left_text} {right_text} (by rfl)"
            )
        else:
            lemma = (
                f"step{move} base {q} {next_q} {str(bool(next_direction)).lower()} "
                f"(S {symbol}) (S {written}) {cost} {left_text} {right_text} (by rfl)"
            )

        q, direction = next_q, next_direction
        push(left if direction else right, written, repetitions)
        after = cfg(q, direction, left, right)
        body.append((before, repetitions * cost, lemma, after))
        total += repetitions * cost

    raise RuntimeError(("transition limit", q, direction, left, right, total))


def emit():
    left, right, body, total = derive()
    start = cfg(1, 0, [(3, ONE), "X"], symbols(MARKED))
    end = cfg(4, 1, left, right)

    print("import Raw140BMarker")
    print("namespace Raw140BMarkerExceptional")
    print("open BB6BlockFAR Raw140Orbit Raw140Extra")
    print("set_option maxRecDepth 100000")
    print("set_option maxHeartbeats 0")
    print("set_option linter.unusedSimpArgs false")
    print("attribute [local irreducible] boundary run")
    print()
    print(
        f"theorem cCounterToPrep31 (X : List Sym) :\n"
        f"    run base {total.lean()} ({start}) = some ({end}) := by"
    )
    for i, (before, cost, lemma, after) in enumerate(body):
        print(
            f"  have h{i} : run base {cost.lean()} ({before}) = some ({after}) := by\n"
            f"    simpa only [{SIMP}] using {lemma}"
        )
    print("  have h := h0")
    for i in range(1, len(body)):
        print(f"  replace h := join h h{i}")
    costs = "+".join(cost.lean() for _, cost, _, _ in body)
    print(f"  rw [show ({costs}) = {total.lean()} by omega] at h")
    print("  exact h")
    print("#print axioms cCounterToPrep31")
    print("end Raw140BMarkerExceptional")


if __name__ == "__main__":
    emit()
