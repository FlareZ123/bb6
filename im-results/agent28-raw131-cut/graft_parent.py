from pathlib import Path
import sys
base,trace,out,manifest=map(Path,sys.argv[1:5]);out.mkdir(parents=True,exist_ok=True)
entries={}
for line in manifest.read_text().splitlines():
    _,_,i,literal,_,_=line.split()
    assert literal not in entries
    entries[literal]=f'{int(i):05d}'
assert len(entries)==len(set(entries.values()))
s=(base/'emit.py').read_text()
def edit(old,new):
    global s
    assert s.count(old)==1,old
    s=s.replace(old,new)
edit('used=set()',f'used=set()\nnew={entries!r}\nnew_used=set()')
edit('        return ".unresolved"','''        if table in new:
            assert table not in new_used
            new_used.add(table)
            r='BB6.Agent28Raw131.R'+new[table]
            return f'.bounded {r}.p 1000 ({r}.bound)'
        return ".unresolved"''')
edit('assert used==set(far),set(far)-used','assert used==set(far),set(far)-used\nassert new_used==set(new),set(new)-new_used')
edit('namespace BB6.Agent46Raw131\nopen BB6Coverage','namespace BB6.Agent28Raw131Graft\nopen BB6.Agent46Raw131\nopen BB6Coverage')
edit('text="import Raw131Base\\nimport Raw131FAR\\n"+header', 'text="import Raw131Base\\nimport Raw131FAR\\n"+"".join(f"import Raw131Closed{j}\\n" for j in new.values() if f"BB6.Agent28Raw131.R{j}.p" in render(t))+header')
edit('text+="end BB6.Agent46Raw131\\n"','text+="end BB6.Agent28Raw131Graft\\n"')
edit('f"Raw131Kid{i:02}.lean"','f"Raw131GraftKid{i:02}.lean"')
old_argv=sys.argv;sys.argv=[str(base/'emit.py'),str(trace),str(out)]
exec(compile(s,str(base/'emit.py'),'exec'),{'__file__':str(base/'emit.py'),'__name__':'__main__'})
sys.argv=old_argv
s=(base/'Raw131.lean').read_text().replace('import Raw131Kid','import Raw131GraftKid').replace('namespace BB6.Agent46Raw131\n','namespace BB6.Agent28Raw131Graft\nopen BB6.Agent46Raw131\n').replace('end BB6.Agent46Raw131','end BB6.Agent28Raw131Graft')
assert s.count('= 3724 :=')==1 and s.count('= 36367187500 :=')==1
s=s.replace('= 3724 :=',f'= {3724-len(entries)} :=').replace('= 36367187500 :=',f'= {(3724-len(entries))*25**5} :=')
(out/'Raw131Graft.lean').write_text(s)
print(f'Exact grafts: {len(entries)}; residual cylinders {3724-len(entries)}')
