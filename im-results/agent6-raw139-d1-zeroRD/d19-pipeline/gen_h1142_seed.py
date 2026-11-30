"""Untrusted witness generator. Every generated block is checked by Lean's kernel.
Run in the directory containing H1142FastPacked.lean and its imports.
"""
from pathlib import Path

CODES = [7, 21, 11, 16, 14, 8, 19, 13, 6, 1, 11, 24]
END = 51622
CHUNK = 500
GROUP = 4
HEADER = '''set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent6H1142
'''
TAIL = 'end BB6.Agent6H1142.Interaction\n'

def lit(q, l, r):
    return f'⟨{q},{l},{r}⟩'

def main():
    q = l = r = 0
    before = lit(q, l, r)
    group_before = before
    last = group_start = count = group = 0
    groups = []
    parts = []
    for t in range(1, END + 1):
        code = CODES[2*q+(l&1)]
        assert code < 24
        q, write, right = code//4, (code//2)%2, code%2
        if right:
            l = (r&1) + 2*(write+2*(l>>1))
            r >>= 1
        else:
            l >>= 1
            r = write+2*r
        if t % CHUNK != 0 and t != END:
            continue
        after = lit(q,l,r)
        count += 1
        name = f'hTrace{group}_{count}'
        parts.append(f'theorem {name} : runP p {t-last} {before} = some {after} := by\n  rw [← runF_eq]; rfl\n')
        before = after
        last = t
        if count == GROUP or t == END:
            proof = f'hTrace{group}_1'
            for j in range(2,count+1):
                proof = f'joinP ({proof}) hTrace{group}_{j}'
            mod = f'H1142SeedGroup{group}'
            parts.append(f'theorem hGroup{group} : runP p {t-group_start} {group_before} = some {after} :=\n  {proof}\n')
            Path(mod+'.lean').write_text('import H1142FastPacked\n'+HEADER+''.join(parts)+TAIL)
            groups.append((mod, t, after))
            group += 1
            group_before, group_start, count, parts = after,t,0,[]
    imports = ''.join(f'import {m}\n' for m,_,_ in groups)
    output = [imports,HEADER]
    prev, prior = 0, '⟨0,0,0⟩'
    for i, (_,t,after) in enumerate(groups):
        if i == 0:
            output.append(f'theorem hPrefix{i} : runP p {t} ⟨0,0,0⟩ = some {after} := hGroup0\n')
        else:
            output.append(f'theorem hPrefix{i} : runP p {t} ⟨0,0,0⟩ = some {after} := by\n  have H := @joinP p {prev} {t-prev} ⟨0,0,0⟩ {prior} {after} hPrefix{i-1} hGroup{i}\n  rw [show {prev}+{t-prev} = {t} by rfl] at H\n  exact H\n')
        prev, prior = t, after
    output.append(f'theorem packed_entry : runP p {END} (encode start) = some {after} := hPrefix{group-1}\n#print axioms packed_entry\n'+TAIL)
    Path('H1142PackedTrace.lean').write_text(''.join(output))
    print('\n'.join(m for m,_,_ in groups))

if __name__ == '__main__':
    main()
