"""Emit an independently checked bitset-BiDFA certificate for extended block leaves."""
from collections import defaultdict
from run42 import discover
from minimize132 import minimize

def arr(xs): return '#['+','.join(map(str,xs))+']'
def b(x): return str(bool(x)).lower()

def cert_run_bitset(i,t,row):
    kind,*p,n=row
    p=tuple(map(int,p));n=int(n)
    if kind=='block2':
        assert len(p)==10
        d,num,e,states=discover(t,'block',p[:5],max(20000,n+1),right=('block',p[5:]))
    else:
        d,num,e,states=discover(t,kind,p,max(20000,n+1))
    assert num==n
    d,num,e,states=minimize(d,e,states)
    def graph(side):
        incoming=[[] for _ in range(len(d[side])//2)]
        for dst,bit,src in e[side]:incoming[dst].append(f'({b(bit)},{src})')
        return f'⟨{arr(d[side])},{arr("["+",".join(x)+"]" for x in incoming)}⟩'
    rows=[defaultdict(set) for _ in range(12)]
    for q,a,l,r in states:rows[2*q+a][l].add(r)
    rowtxt='\n'.join(f'def row{j} : Array BB6.Agent47BitsetBiDFA.Row := '+arr(f'⟨{sum(1<<r for r in row[k])},[{",".join(map(str,sorted(row[k])))}]⟩' for k in range(max(row,default=-1)+1)) for j,row in enumerate(rows))
    codes=[24 if t[j]=='-' else 4*(ord(t[j+2])-65)+2*int(t[j])+int(t[j+1]=='R') for j in range(0,36,3)]
    pre=''
    chunks=[]
    for j,row in enumerate(rows):
        q,a=j//2,b(j%2)
        size=max(row,default=-1)+1
        if size==0:
            chunks.append(f'theorem rc{j} : BB6.Agent47BitsetBiDFA.rowCheck table cert {q} {a} = true := by decide')
            continue
        ranges=[(x,min(16,size-x)) for x in range(0,size,16)]
        for k,(st,ln) in enumerate(ranges):
            chunks.append(f'theorem ck{j}_{k} : BB6.Agent47BitsetBiDFA.chunkCheck table cert {q} {a} {st} {ln} = true := by decide')
        proof='\n'.join(f'  · exact ck{j}_{k}' for k in range(len(ranges)))
        rc=' | '.join(['rfl']*len(ranges))
        chunkList='['+','.join(f'({st},{ln})' for st,ln in ranges)+']'
        chunks.append(f"""theorem rc{j} : BB6.Agent47BitsetBiDFA.rowCheck table cert {q} {a} = true := by
  apply BB6.Agent47BitsetBiDFA.rowCheck_of_chunks table cert {q} {a} {chunkList} (by decide)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with {rc}
{proof}""")
    checks='\n'.join(chunks)
    cases='\n'.join(f'  · exact rc{j}' for j in range(12))
    return f'''namespace M{i}
def table : PartialMachine := FAR.fromCodes {codes}
def graph0 : BB6.Agent32FastBiDFA.Graph := {graph(0)}
def graph1 : BB6.Agent32FastBiDFA.Graph := {graph(1)}
{pre}
{rowtxt}
def cert : BB6.Agent47BitsetBiDFA.Cert := ⟨graph0,graph1,#[{','.join(f'row{j}' for j in range(12))}]⟩
{checks}
theorem checked : BB6.Agent47BitsetBiDFA.check table cert = true := by
  apply BB6.Agent47BitsetBiDFA.check_of_rows (by decide) (by decide) (by decide)
  intro q a
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a
{cases}
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  weighted_never 0 m (BB6.Agent47BitsetBiDFA.never table cert checked m hm)
end M{i}
'''

if __name__=='__main__':
    from pathlib import Path
    import sys
    i=int(sys.argv[1]);table=dict(map(str.split,Path('F0-1LA.final').read_text().splitlines()))[str(i)]
    row=sys.argv[2:]
    content='import PackedCut\nimport BitsetBiDFA\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace BB6.Agent47Raw132RFLACompact\nopen BB6Coverage BB6.Agent13BlankDelay\n'+cert_run_bitset(i,table,row)+f'#print axioms M{i}.safe\nend BB6.Agent47Raw132RFLACompact\n'
    Path('hardproof',f'Bitset{i}.lean').write_text(content)
