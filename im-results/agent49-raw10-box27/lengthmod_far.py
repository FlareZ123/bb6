"""Length-modulo stack descriptors, independent of the existing suffix/run descriptors."""
def lengthmod(k,n):
    mask=(1<<k)-1
    def push(s,b):
        if s==(-1,0):return (1%n,b) if b else s
        return ((s[0]+1)%n,((s[1]<<1)|b)&mask)
    return (-1,0),push
def search(row,learn):
    for n in (2,3,4,5,6,7,8):
        for k in range(1,9):
            c=learn(row,lengthmod(k,n),30000)
            if c:return f'm{k},{n}',c
    return None,None
