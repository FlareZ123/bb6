"""Exact extension of the cap302 clean-boundary graph, with causal merges.

Uses the existing compressed grammar evaluator. Finite results only.
Run: python f368_excursion_refine.py
"""
from collections import Counter
from heapq import heappop, heappush
from f368_short_hazard import ev, split
from f368_bounded_pending import close

def main():
    S, hazard = close(302)
    assert hazard is None and len(S) == 457
    roster = sorted(S)
    edges = {}
    totals = Counter()
    exceptional = []
    exits = set()
    seeds = {}
    for i, s in enumerate(roster):
        v, tail = split(ev(2, s))
        assert v in ("U", "UU", "UUU") and tail[0] in "Bb"
        marker, w = tail[0], tail[1:]
        seeds[s] = w
        adj = {}
        t = split(ev(0, s))[1]
        assert t in S
        adj[t] = 1
        for k in range(1, 513):
            # The outer marker is fixed; only its enclosed word evolves.
            g = ev(1, w) if marker == "B" else "C" + w
            t = None if g is None else split(g)[1]
            kind = "halt" if t is None else "inside" if t in S else "exit"
            if k <= 302:
                assert kind == "inside"
                adj[t] = min(adj.get(t, k+1), k+1)
            else:
                totals[k, kind] += 1
                if kind == "halt":
                    exceptional.append((i, k))
                elif kind == "exit":
                    exits.add(i)
            if k < 512:
                w = ev(0, w)
                assert w is not None, (i, k)
        edges[s] = adj

    expected = [(41,307),(75,382),(83,307),(142,406),(209,455),
                (217,307),(218,307),(256,307),(260,303),(274,388),
                (298,307),(343,350),(390,344)]
    assert exceptional == expected
    assert exits == {33,450,451,452,453,454,455,456}
    counts = {x: sum(totals[k,x] for k in range(303,513))
              for x in ("inside","halt","exit")}
    assert counts == {"inside":94305,"halt":13,"exit":1652}
    assert [totals[303,x] for x in ("inside","halt","exit")] == [455,1,1]
    print(counts, exceptional, sorted(exits))

    # Shortest possible number of sections to each suffix in the capped graph.
    dist = {"":0}
    heap = [(0,"")]
    while heap:
        d, s = heappop(heap)
        if d != dist[s]:
            continue
        for t, cost in edges[s].items():
            if d+cost < dist.get(t, float("inf")):
                dist[t] = d+cost
                heappush(heap,(d+cost,t))
    assert len(dist) == 457

    root = {}
    w = ""
    for j in range(2048):
        assert w not in root
        root[w] = j
        w = ev(0,w)
        assert w is not None
    matches = []
    for i,s in enumerate(roster):
        w = seeds[s]
        for a in range(129):
            if w in root:
                b = root[w]
                assert b <= dist[s]+a
                matches.append((i,a,b,dist[s]))
                break
            w = ev(0,w)
            if w is None:
                break
    assert len(matches) == 35
    assert sum(a == 0 for _,a,_,_ in matches) == 34
    assert max(a for _,a,_,_ in matches) == 7
    assert max(b for _,_,b,_ in matches) == 39
    print("causal merges",matches)

if __name__ == "__main__":
    main()
