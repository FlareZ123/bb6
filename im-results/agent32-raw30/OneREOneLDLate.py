#!/usr/bin/env python3
"""Independent exact primitive witnesses for 1RE/1LD rows 45 and 46."""
ROWS = {
    45: ("1RB0LB1RC1RA0RD1RE1LB1LD1LD1RF---0RC", 2110746),
    46: ("1RB1RB1RC1RA0RD1RE1LB1LD1LD1RF---0RC", 1411912),
}
def query(table, limit):
    tr = [(int(table[i]), table[i+1] == "R", ord(table[i+2])-65)
          if table[i] != "-" else None for i in range(0,36,3)]
    L,R,q,sl,sr = [],[],0,0,0
    epochs=[]
    for i in range(limit+1):
        if q==3 and sl==0 and sr>0 and sr==len(R):
            epochs.append((i,sr))
        b=L.pop() if L else 0
        sl-=b
        m=tr[2*q+b]
        if m is None: return i,q,b,epochs
        w,d,q=m
        if d:
            bit=R.pop() if R else 0
            sr-=bit
            L.extend([w,bit]);sl+=w+bit
        else:
            R.append(w);sr+=w
    raise AssertionError("query not reached")
if __name__ == "__main__":
    for row,(table,expected) in ROWS.items():
        t,q,b,epochs=query(table,expected)
        assert (t,q,b)==(expected,5,0)
        print(row,t,"F0",epochs)
