from pathlib import Path
import re,ast,sys

def run(p,n):
 q,h,l,r=0,0,[],[]
 for _ in range(n):
  b=l[0] if l else 0; v=p[2*q+b];assert v<24
  q,w,d=v//4,v//2%2,v%2
  if d:h+=1;l=[r[0] if r else 0,w]+l[1:];r=r[1:]
  else:h-=1;l=l[1:];r=[w]+r
 return q,h,l,r

def zlit(z):
 q,h,l,r=z
 bs=lambda xs:'['+','.join(str(bool(x)).lower() for x in xs)+']'
 return f'⟨{q},({h}),{bs(l)},{bs(r)}⟩'

for file in map(Path,sys.argv[1:]):
 s=file.read_text()
 if 'import ZeroLASplit' in s or 'def tree : Cut := .split' not in s:continue
 p=ast.literal_eval(re.search(r'def table : PartialMachine := FAR.fromCodes (\[[^\n]+\])',s)[1]); n=int(re.search(r'def tree : Cut := .split (\d+)',s)[1]); z=zlit(run(p,n))
 s=s.replace('import ZeroLAPrefix','import ZeroLASplit',1)
 s=s.replace('  (BB6.Agent43.Raw54ZeroLA.prefixCheck_eq _ _ _ _).symm.trans (by decide)',f'''  apply (BB6.Agent43.Raw54ZeroLA.prefixCheck_eq _ _ _ _).symm.trans
  unfold BB6.Agent43.Raw54ZeroLA.prefixCheck tree
  apply BB6.Agent43.Raw54ZeroLA.splitAt_of _ _ _ _ _ _ _ _ {z}
  · decide
  · decide
  · intro mv
    rcases mv with ⟨w,r,q⟩
    rcases BB6.Agent43.Raw54ZeroLA.fin6_cases q with h|h|h|h|h|h <;> subst q
    all_goals cases w <;> cases r <;> decide''')
 file.write_text(s)
