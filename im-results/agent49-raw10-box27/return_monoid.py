"""Return-language transition monoid descriptors for two-stack FAR.

A descriptor stores the transformation induced by the whole trimmed stack word
(read nearest cell first) on a small grammar DFA, plus a bounded near-end suffix.
The grammar is a discovery heuristic, not a premise of the FAR certificate.
Pushing a bit prepends its DFA transition, i.e. composes on the right.
The blank stack is stationary under zero push, as in the original checker.
"""

# Seven live DFA states for sampled D2/20 returns; state 7 is the dead state.
# Initial 0, accepting 0,1,5. Acceptance is not used by the FAR algorithm.
RETURN_DFAS = {
    "d2v20": ((7,1),(2,3),(7,1),(4,7),(7,5),(6,1),(2,3),(7,7)),
}

def return_monoid(name, k):
    T = RETURN_DFAS[name]
    identity = tuple(range(len(T)))
    mask = (1 << k) - 1
    def push(x, b):
        f, suffix, empty = x
        if empty and b == 0:
            return x
        return tuple(f[T[i][b]] for i in range(len(T))), ((suffix << 1) | b) & mask, False
    return (identity, 0, True), push
