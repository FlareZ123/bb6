"""Exact integer clean-boundary degree-drift certificate for F368.

Run beside agent45-raw0-far/f368_bounded_pending.py (or add that directory
to PYTHONPATH). No numpy, floating point, or solver assumptions.
"""
from f368_bounded_pending import close, step
from f368_short_hazard import ev, split

CAP = 302

def graph():
    states, hazard = close(CAP)
    assert hazard is None and len(states) == 457
    states = sorted(states)
    index = {s:i for i,s in enumerate(states)}
    edges = []
    for i,s in enumerate(states):
        w, A = s, 0
        for k in range(CAP+1):
            result = split(ev(0,w))
            assert result is not None
            v,t = result
            m = len(v)
            g = A-k+m
            assert g >= 0 and t in index
            edges.append((i,index[t],k+1,g))
            if k < CAP:
                p = split(ev(2,w))
                assert p is not None
                v,w = p
                assert v and set(v) == {'U'} and w.startswith(('B','b'))
                if k:
                    assert v == 'U'
                A += len(v)
    assert len(edges) == 138471
    return states,index,edges

def root_potential(states,edges,phase_cost):
    """Shortest integer-weight distances from AA; verify every edge inequality."""
    D = [None]*len(states)
    D[0] = 0
    for _ in range(len(states)):
        N = D.copy()
        for i,j,n,g in edges:
            if D[i] is None:
                continue
            cost = phase_cost(n,g)
            candidate = D[i]+cost
            if N[j] is None or candidate < N[j]:
                N[j] = candidate
        if N == D:
            break
        D = N
    else:
        raise AssertionError('potential did not converge')
    assert all(x is not None for x in D) and D[0] == 0
    assert all(D[j] <= D[i]+phase_cost(n,g) for i,j,n,g in edges)
    return D

def main():
    states,index,edges = graph()
    assert states[0] == ''
    D = root_potential(states,edges,lambda n,g:5*g-4*n)
    B = root_potential(states,edges,lambda n,g:g-1)
    assert (min(D),max(D)) == (-1214,360)
    assert (min(B),max(B)) == (0,554)
    assert sum(g == 0 for i,j,n,g in edges) == 2121
    zs = {i for i,j,n,g in edges if g == 0}
    zt = {j for i,j,n,g in edges if g == 0}
    assert not (zs & zt)
    edge_set = set(edges)
    AA,C = index[''],index['C']
    assert (AA,C,4,3) in edge_set and (C,AA,1,1) in edge_set
    assert (AA,AA,1,1) in edge_set
    print('states',len(states),'edges',len(edges),
          'phase potential range',min(D),max(D),
          'block potential range',min(B),max(B),
          'zero growth edges',2121)
    print('sharp abstract cycles: AA --P^3D--> C --D--> AA (4 degree / 5 phases); AA --D--> AA (1 degree / block)')

if __name__ == '__main__':
    main()
