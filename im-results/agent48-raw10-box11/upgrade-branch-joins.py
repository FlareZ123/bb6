"""Upgrade the partition emitter to checked data-driven joins."""
from pathlib import Path
p=Path("emit_branch.py")
s=p.read_text()
a=s.index("s=''.join(f'import {prefix}Shard")
b=s.index("s+=f'''theorem source_weighted",a)
replacement="""# Join modules import only needed preceding proofs.
owner={n.id:f'{prefix}Shard{i}' for i,part in enumerate(files) for n,_ in part}
joinfiles=[]
for offset in range(0,len(joins),12):
 chunk=joins[offset:offset+12];mod=f'{prefix}Join{len(joinfiles)}';joinfiles.append(mod)
 ids={x.id for n in chunk for x in n.kids};local={n.id for n in chunk}
 deps=sorted({owner[i] for i in ids-local})
 s='import Box11Join\\n'+''.join(f'import {d}\\n' for d in deps)+header+'open BB6.Agent48Box11Join\\n'
 for n in chunk:
  slot=f'({n.s//2},{str(bool(n.s%2)).lower()})'
  rn=f'rowsJoin{n.id}'
  s+=f'def {rn} : Array (BoundRow {B}) := #[\\n'+',\\n'.join(f'⟨{codes(x.t)},node{x.id}⟩' for x in n.kids)+'\\n]\\n'
  s+=f'theorem joinCheck{n.id} : joinCheck {codes(n.t)} {slot} {rn} = true := by decide +kernel\\n'
  s+=sig(n)+f'\\n  joinRows_sound _ {slot} {rn} (by rfl) joinCheck{n.id} m hm hp\\n'
  owner[n.id]=mod
 Path(mod+'.lean').write_text(s+f'end BB6.Agent48{prefix}\\n')
s=f'import {owner[root.id]}\\n'+header
"""
p.write_text(s[:a]+replacement+s[b:])
p=Path("compile_branch.py")
s=p.read_text()
needle="stage(prefix+'Shard*.lean',2)"
assert s.count(needle)==1
p.write_text(s.replace(needle,needle+"\nstage(prefix+'Join*.lean',1)"))
