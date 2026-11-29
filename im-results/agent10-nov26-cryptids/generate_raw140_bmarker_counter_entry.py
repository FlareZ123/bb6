#!/usr/bin/env python3
"""Generate fixed, source-checked bridges from four ordinary B-marker frontiers
into the Raw14042 C-counter.  The block-level path is independently replayed
by Lean; this script is only a certificate generator.
"""
from generate_raw140_marker_low import C, ONE, ZERO, push, pop, block_exit, fmt, cfg, symbols

SIMP = (
    "U,List.replicate_succ,List.replicate_zero,List.cons_append,"
    "List.append_assoc,List.append_nil,List.nil_append,Bool.false_eq_true,"
    "ite_false,ite_true,rep_cons,Szero,left_zero,right_zero,Nat.zero_add,"
    "Nat.add_zero,Nat.add_mul,Nat.mul_add,Nat.mul_comm"
)


def derive(name, first_three, second_three, tail, out_three):
    L = [
        (1, C(0, 0, 2)),
        (3, C(0, 0, first_three)),
        (1, ONE),
        (3, C(0, 0, second_three)),
        (5, C(0, 0, 2)),
    ]
    R = symbols(tail)
    q, d = 4, 1
    body, total = [], ZERO
    targetL = [
        (2, ONE),
        (7, ONE),
        (3, C(0, 0, out_three)),
        (2, ONE),
    ]
    targetR = [
        (3, ONE),
        (2, C(0, 0, 8)),
        (3, ONE),
        (2, ONE),
    ]
    for _ in range(10000):
        if (q, d) == (4, 1) and L == targetL and R == targetR:
            return cfg(4, 1, [
                (1, C(0, 0, 2)),
                (3, C(0, 0, first_three)),
                (1, ONE),
                (3, C(0, 0, second_three)),
                (5, C(0, 0, 2)),
            ], symbols(tail)), cfg(q, d, L, R), body, total
        pre = cfg(q, d, L, R)
        side = R if d else L
        if side and side[0] == "X":
            raise RuntimeError(f"{name}: unexpectedly read left frame")
        a, c = side[0] if side else (0, ONE)
        e = block_exit(q, d, a)
        if e is None:
            raise RuntimeError(f"{name}: undefined at {pre}")
        r, z, b, v = e
        sweep = (r, z) == (q, d) and c != ONE and bool(side)
        n = c if sweep else ONE
        pop(side, n)
        l0, r0 = fmt(L), fmt(R)
        dr = "R" if d else "L"
        if sweep:
            lemma = f"sweep{dr} base {q} (S {a}) (S {b}) {v} {n.lean()} {l0} {r0} (by rfl)"
        else:
            lemma = f"step{dr} base {q} {r} {str(bool(z)).lower()} (S {a}) (S {b}) {v} {l0} {r0} (by rfl)"
        q, d = r, z
        push(L if z else R, b, n)
        co = n * v
        total += co
        body.append((pre, co, lemma, cfg(q, d, L, R)))
    raise RuntimeError(f"{name}: did not reach the C-counter target")


def derive_frame(name, first_three, second_three, tail):
    # Stop at the first read of the opaque left frame.  This proves a
    # frame-preserving prefix for every X, not merely for X = [].
    L = [
        (1, C(0, 0, 2)),
        (3, C(0, 0, first_three)),
        (1, ONE),
        (3, C(0, 0, second_three)),
        (5, C(0, 0, 2)),
        "X",
    ]
    R = symbols(tail)
    q, d = 4, 1
    body, total = [], ZERO
    for _ in range(10000):
        if (q, d) == (4, 0) and L == ["X"]:
            return cfg(4, 1, [
                (1, C(0, 0, 2)),
                (3, C(0, 0, first_three)),
                (1, ONE),
                (3, C(0, 0, second_three)),
                (5, C(0, 0, 2)),
                "X",
            ], symbols(tail)), cfg(q, d, L, R), body, total
        pre = cfg(q, d, L, R)
        side = R if d else L
        if side and side[0] == "X":
            raise RuntimeError(f"{name}: crossed the left frame before target")
        a, c = side[0] if side else (0, ONE)
        e = block_exit(q, d, a)
        if e is None:
            raise RuntimeError(f"{name}: undefined before left-frame boundary at {pre}")
        r, z, b, v = e
        sweep = (r, z) == (q, d) and c != ONE and bool(side)
        n = c if sweep else ONE
        pop(side, n)
        l0, r0 = fmt(L), fmt(R)
        dr = "R" if d else "L"
        if sweep:
            lemma = f"sweep{dr} base {q} (S {a}) (S {b}) {v} {n.lean()} {l0} {r0} (by rfl)"
        else:
            lemma = f"step{dr} base {q} {r} {str(bool(z)).lower()} (S {a}) (S {b}) {v} {l0} {r0} (by rfl)"
        q, d = r, z
        push(L if z else R, b, n)
        co = n * v
        total += co
        body.append((pre, co, lemma, cfg(q, d, L, R)))
    raise RuntimeError(f"{name}: did not reach the left-frame boundary")


def emit_frame(name, first_three, second_three, tail, expected_cost):
    start, end, body, total = derive_frame(name, first_three, second_three, tail)
    if total.lean() != str(expected_cost):
        raise RuntimeError(f"{name} frame: cost changed: {total.lean()} != {expected_cost}")
    print(f"theorem raw_{name}_frame (X : List Sym) :")
    print(f"    run base {total.lean()} ({start}) = some ({end}) := by")
    for i, (pre, co, lemma, post) in enumerate(body):
        print(f"  have h{i} : run base {co.lean()} ({pre}) = some ({post}) := by")
        print(f"    simpa only [{SIMP}] using {lemma}")
    print("  have h := h0")
    for i in range(1, len(body)):
        print(f"  replace h := join h h{i}")
    sum_expr = " + ".join(co.lean() for _, co, _, _ in body)
    print(f"  rw [show ({sum_expr}) = {total.lean()} by omega] at h")
    print("  exact h\n")
    return end, total.lean()

def emit_path(name, first_three, second_three, tail, out_three, expected_cost):
    start, end, body, total = derive(name, first_three, second_three, tail, out_three)
    if total.lean() != str(expected_cost):
        raise RuntimeError(f"{name}: cost changed: {total.lean()} != {expected_cost}")
    print(f"theorem raw_{name} :")
    print(f"    run base {total.lean()} ({start}) = some ({end}) := by")
    for i, (pre, co, lemma, post) in enumerate(body):
        print(f"  have h{i} : run base {co.lean()} ({pre}) = some ({post}) := by")
        print(f"    simpa only [{SIMP}] using {lemma}")
    print("  have h := h0")
    for i in range(1, len(body)):
        print(f"  replace h := join h h{i}")
    sum_expr = " + ".join(co.lean() for _, co, _, _ in body)
    print(f"  rw [show ({sum_expr}) = {total.lean()} by omega] at h")
    print("  exact h\n")


def emit():
    print("""import Raw140BMarkerCover
import Raw14042Counter
import Raw14042CGeneral
import Raw14042BGeneral

namespace Raw140BMarkerCounterEntry
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140Double Raw140VariantTransfer
open Raw140BMarker Raw140BMarkerCover Raw14042Counter Raw14042CGeneral Raw14042BGeneral
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
attribute [local irreducible] boundary run
""")
    frames = {}
    frames["6421"] = emit_frame("6421", 4, 5, [4, 2], 695)
    frames["64464"] = emit_frame("64464", 4, 5, [2, 1, 5], 797)
    frames["6446221"] = emit_frame("6446221", 6, 5, [4, 2], 789)
    emit_path("6421", 4, 5, [4, 2], 19, 2815)
    emit_path("64464", 4, 5, [2, 1, 5], 23, 3535)
    emit_path("6446221", 6, 5, [4, 2], 21, 2983)
    print("""
theorem frontier6421_to_frame (X : List Sym) :
    Reach base (frontier 1 0 7 0 .s6421 X)
      (""" + frames["6421"][0] + """) := by
  refine ⟨695, ?_⟩
  simpa [frontier, exceptional, lowJ, lowA, lowB, lowTail] using raw_6421_frame X

theorem frontier6405_to_frame (X : List Sym) :
    Reach base (frontier 1 0 7 0 .s6405 X)
      (""" + frames["6421"][0] + """) := by
  simpa [frontier, exceptional, lowJ, lowA, lowB, lowTail] using
    frontier6421_to_frame X

theorem frontier64464_to_frame (X : List Sym) :
    Reach base (frontier 1 0 7 1 .s64 X)
      (""" + frames["64464"][0] + """) := by
  refine ⟨797, ?_⟩
  simpa [frontier, exceptional, lowJ, lowA, lowB, lowTail] using raw_64464_frame X

theorem frontier6446221_to_frame (X : List Sym) :
    Reach base (frontier 1 0 7 1 .s6221 X)
      (""" + frames["6446221"][0] + """) := by
  refine ⟨789, ?_⟩
  simpa [frontier, exceptional, lowJ, lowA, lowB, lowTail] using raw_6446221_frame X

theorem frontier6421_to_bGeneral (j n : Nat) (X : List Sym) :
    Reach base (frontier 1 0 7 0 .s6421 (U 3 (j+1) ++ AB (n+1) ++ X))
      (boundary 4 true (S 3::S 3::S 3::X)
        (S 1::(TA n ++ U 1 j ++ U 1 8 ++ S 5::U 1 4 ++ S 5::S 2::S 1::S 5::[]))) := by
  simpa only [List.append_assoc] using
    (Reach.trans
      (frontier6421_to_frame (U 3 (j+1) ++ AB (n+1) ++ X))
      (Raw14042BGeneral.exitFront j n X
        (U 1 8 ++ [S 5] ++ U 1 4 ++ [S 5, S 2, S 1, S 5])))

theorem frontier6405_to_bGeneral (j n : Nat) (X : List Sym) :
    Reach base (frontier 1 0 7 0 .s6405 (U 3 (j+1) ++ AB (n+1) ++ X))
      (boundary 4 true (S 3::S 3::S 3::X)
        (S 1::(TA n ++ U 1 j ++ U 1 8 ++ S 5::U 1 4 ++ S 5::S 2::S 1::S 5::[]))) := by
  simpa [frontier, exceptional, lowJ, lowA, lowB, lowTail] using
    frontier6421_to_bGeneral j n X

theorem frontier64464_to_bGeneral (j n : Nat) (X : List Sym) :
    Reach base (frontier 1 0 7 1 .s64 (U 3 (j+1) ++ AB (n+1) ++ X))
      (boundary 4 true (S 3::S 3::S 3::X)
        (S 1::(TA n ++ U 1 j ++ U 1 8 ++ S 5::U 1 6 ++ S 5::S 5::S 4::S 2::[]))) := by
  simpa only [List.append_assoc] using
    (Reach.trans
      (frontier64464_to_frame (U 3 (j+1) ++ AB (n+1) ++ X))
      (Raw14042BGeneral.exitFront j n X
        (U 1 8 ++ [S 5] ++ U 1 6 ++ [S 5, S 5, S 4, S 2])))

theorem frontier6446221_to_bGeneral (j n : Nat) (X : List Sym) :
    Reach base (frontier 1 0 7 1 .s6221 (U 3 (j+1) ++ AB (n+1) ++ X))
      (boundary 4 true (S 3::S 3::S 3::X)
        (S 1::(TA n ++ U 1 j ++ U 1 8 ++ S 5::U 1 6 ++ S 5::S 2::S 1::S 5::[]))) := by
  simpa only [List.append_assoc] using
    (Reach.trans
      (frontier6446221_to_frame (U 3 (j+1) ++ AB (n+1) ++ X))
      (Raw14042BGeneral.exitFront j n X
        (U 1 8 ++ [S 5] ++ U 1 6 ++ [S 5, S 2, S 1, S 5])))

theorem frontier6421_to_counter :
    Reach base (frontier 1 0 7 0 .s6421 [])
      (counterCfg 8 0 (U 3 19 ++ [S 2]) .c32) := by
  refine ⟨2815, ?_⟩
  simpa [frontier, exceptional, lowJ, lowA, lowB, lowTail,
    counterCfg, cword, T] using raw_6421

theorem frontier6405_to_counter :
    Reach base (frontier 1 0 7 0 .s6405 [])
      (counterCfg 8 0 (U 3 19 ++ [S 2]) .c32) := by
  simpa [frontier, exceptional, lowJ, lowA, lowB, lowTail,
    counterCfg, cword, T] using frontier6421_to_counter

theorem frontier64464_to_counter :
    Reach base (frontier 1 0 7 1 .s64 [])
      (counterCfg 8 0 (U 3 23 ++ [S 2]) .c32) := by
  refine ⟨3535, ?_⟩
  simpa [frontier, exceptional, lowJ, lowA, lowB, lowTail,
    counterCfg, cword, T] using raw_64464

theorem frontier6446221_to_counter :
    Reach base (frontier 1 0 7 1 .s6221 [])
      (counterCfg 8 0 (U 3 21 ++ [S 2]) .c32) := by
  refine ⟨2983, ?_⟩
  simpa [frontier, exceptional, lowJ, lowA, lowB, lowTail,
    counterCfg, cword, T] using raw_6446221

theorem frontier6421_counter_iter :
    Reach base (counterCfg 8 0 (U 3 19 ++ [S 2]) .c32)
      (counterCfg 27 3 [S 2] .c315) := by
  simpa [turn, next, ccarry] using
    (Raw14042Counter.counterIter 19 8 0 [S 2] .c32)

theorem frontier64464_counter_iter :
    Reach base (counterCfg 8 0 (U 3 23 ++ [S 2]) .c32)
      (counterCfg 31 4 [S 2] .c31) := by
  simpa [turn, next, ccarry] using
    (Raw14042Counter.counterIter 23 8 0 [S 2] .c32)

theorem frontier6446221_counter_iter :
    Reach base (counterCfg 8 0 (U 3 21 ++ [S 2]) .c32)
      (counterCfg 29 3 [S 2] .c3242) := by
  simpa [turn, next, ccarry] using
    (Raw14042Counter.counterIter 21 8 0 [S 2] .c32)

theorem frontier6421_deplete :
    Reach base (counterCfg 27 3 [S 2] .c315)
      (boundary 1 false [] (U 2 31 ++ T 3 ++ cword .c325)) := by
  simpa [ccarry, next, cword, T] using
    (Raw14042CGeneral.depleteC 27 3 .c315)

theorem frontier64464_deplete :
    Reach base (counterCfg 31 4 [S 2] .c31)
      (boundary 1 false [] (U 2 35 ++ T 4 ++ cword .c32)) := by
  simpa [ccarry, next, cword, T] using
    (Raw14042CGeneral.depleteC 31 4 .c31)

theorem frontier6446221_deplete :
    Reach base (counterCfg 29 3 [S 2] .c3242)
      (boundary 1 false [] (U 2 33 ++ T 3 ++ cword .c35221)) := by
  simpa [ccarry, next, cword, T] using
    (Raw14042CGeneral.depleteC 29 3 .c3242)

theorem frontier6421_to_depleted :
    Reach base (frontier 1 0 7 0 .s6421 [])
      (boundary 1 false [] (U 2 31 ++ T 3 ++ cword .c325)) := by
  exact Reach.trans frontier6421_to_counter
    (Reach.trans frontier6421_counter_iter frontier6421_deplete)

theorem frontier6405_to_depleted :
    Reach base (frontier 1 0 7 0 .s6405 [])
      (boundary 1 false [] (U 2 31 ++ T 3 ++ cword .c325)) := by
  exact Reach.trans frontier6405_to_counter
    (Reach.trans frontier6421_counter_iter frontier6421_deplete)

theorem frontier64464_to_depleted :
    Reach base (frontier 1 0 7 1 .s64 [])
      (boundary 1 false [] (U 2 35 ++ T 4 ++ cword .c32)) := by
  exact Reach.trans frontier64464_to_counter
    (Reach.trans frontier64464_counter_iter frontier64464_deplete)

theorem frontier6446221_to_depleted :
    Reach base (frontier 1 0 7 1 .s6221 [])
      (boundary 1 false [] (U 2 33 ++ T 3 ++ cword .c35221)) := by
  exact Reach.trans frontier6446221_to_counter
    (Reach.trans frontier6446221_counter_iter frontier6446221_deplete)

#print axioms frontier6421_to_bGeneral
#print axioms frontier6405_to_bGeneral
#print axioms frontier64464_to_bGeneral
#print axioms frontier6446221_to_bGeneral
#print axioms raw_6421_frame
#print axioms raw_64464_frame
#print axioms raw_6446221_frame
#print axioms frontier6421_to_frame
#print axioms frontier6405_to_frame
#print axioms frontier64464_to_frame
#print axioms frontier6446221_to_frame
#print axioms raw_6421
#print axioms raw_64464
#print axioms raw_6446221
#print axioms frontier6421_to_depleted
#print axioms frontier6405_to_depleted
#print axioms frontier64464_to_depleted
#print axioms frontier6446221_to_depleted
end Raw140BMarkerCounterEntry
""")


if __name__ == "__main__":
    emit()
