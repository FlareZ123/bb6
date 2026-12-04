#!/usr/bin/env python3
"""Independent primitive replay of the H361 prepared carry counterexample."""
T = [(1,1,1),(0,-1,4),(1,-1,2),(0,1,0),(1,-1,3),(0,1,2),
     (1,-1,4),(1,-1,5),(1,-1,0),(0,-1,2),(0,-1,0),None]

def W(v): return ''.join('1'+'01'*x for x in v)
def Q(x): return '01'*(x-2)+'00110'
def bits(w): return int(w[::-1] or '0', 2)

def consume(q, l, w, cap=5_000_000, marks=()):
    """Read finite word from its first cell; stop at first right exit or F1.
    l stores near-head-first left bits at the low end; scanned bit excluded."""
    r, a, pos, seen = bits(w[1:]), int(w[0]), 0, {}
    marks = set(marks)
    for n in range(1, cap+1):
        tr = T[2*q+a]
        if tr is None: return q, l, n-1, pos, a, seen
        b, d, q = tr
        if d == 1:
            l = (l<<1)|b
            pos += 1
            if pos in marks and pos not in seen: seen[pos] = (q,l,n)
            if pos == len(w): return q,l,n,pos,None,seen
            a, r = r&1, r>>1
        else:
            r = (r<<1)|b
            a, l = l&1, l>>1
            pos -= 1
    raise AssertionError("primitive cap exhausted")

def check():
    xs = [2,2,5,3,3,2,10]
    word = '00'+''.join(Q(x) for x in xs)
    marks = [2,7,12,23,30,37,42,58,59,60,61,62,63]
    q,l,n,pos,a,seen = consume(2,0,word,marks=marks)
    expected = [
      (2,1,0,[3],16),(7,2,3,[14],367),(12,2,3,[8,10],556),
      (23,2,3,[32,31,30],12339),(30,1,0,[9,7,32,31,22],14172),
      (37,2,3,[17,7,32,31,18],15169),
      (42,2,3,[8,17,7,32,31,14],16230),
      (58,1,0,[8,119,32,73,23,0],91216),
      (59,2,3,[7,119,32,73,23,0],91219),
      (60,2,5,[48,87,895],1431110),
      (61,2,6,[48,87,895],1431111),
      (62,2,7,[48,87,895],1431112)]
    for p,s,z,v,k in expected:
        assert seen[p] == (s,bits('0'*z+W(v)),k),(p,seen[p])
    assert (q,l,n,pos,a)==(0,bits('01010100'+W([48,87,895])),1431127,63,None)
    # Prepared input: all interior exponents >=2; last=0.
    q,l,n,pos,a,_=consume(2,bits('000'+W([3,10,2,3,3,5,2,2,0])),'0')
    assert (q,l,n,pos,a)==(0,bits('0'+W([4,3])+'00'+W([48,87,895])),1431231,1,None)
    total=n
    clocks=[1,3,79,1,3,29]
    for i,k in enumerate(clocks):
        q,l,n,pos,a,_=consume(q,l,'0')
        assert n==k
        total+=n
        if i==2: assert (q,l)==(0,bits('0'+W([4,4,1,48,87,895])))
        if i==4: assert (q,l)==(2,bits('000'+W([4,4,1,48,87,895])))
    assert (q,a,pos,total)==(5,1,-25,1431347)
    print("prepared F1 reached after",total,"defined transitions")
    # Arbitrary-tail framed gateway: a sentinel proves no deeper cell is read.
    q,L,R=2,[0]*8+[1,'opaque'],list(map(int,'01001100101'))
    for i in range(158):
        b0=L[0] if L else 0
        assert b0 in (0,1)
        b,d,q=T[2*q+b0]
        if d==1: L,R=[R[0] if R else 0,b]+L[1:],R[1:]
        else: L,R=L[1:],[b]+R
    assert (q,L,R)==(5,[1,'opaque'],list(map(int,'1100101001100101001100101')))
    assert T[2*q+L[0]] is None
    print("158-step arbitrary-tail gateway checked")

if __name__ == '__main__': check()
