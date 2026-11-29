"""Keep small canonical-cut subtrees in the parent module, preserving all original checks.

Apply once after extracting packed-tools.tar.xz. This only changes source partitioning;
every generated direct or imported child still proves its exact checkAt equation.
"""
from pathlib import Path

p = Path("emit_packed.py")
s = p.read_text()
old = "kids={i:shard(k,node.n,c) for i,k in node.kids.items() if k.size>1}"
new = """# Keep small children together at a checked split instead of making hundreds of tiny modules.
            # The budget bounds the sum of inlined subtree node counts.
            budget=limit
            inline=set()
            for i,k in sorted(node.kids.items(),key=lambda kv:(kv[1].size,kv[0])):
                if k.size<=budget:
                    inline.add(i);budget-=k.size
            kids={i:shard(k,node.n,c) for i,k in node.kids.items() if k.size>1 and i not in inline}"""
if old in s:
    assert s.count(old) == 1
    p.write_text(s.replace(old, new))
else:
    assert new in s, "unexpected packed emitter revision"

p = Path("run_packed.sh")
s = p.read_text()
s = s.replace("case \"$label\" in OneLC)", "case \"$label\" in ZeroLD) move=0LD;; OneLC)")
s = s.replace("python3 build_proof.py proof", 'python3 build_dag.py proof "${JOBS:-2}"')
assert "ZeroLD) move=0LD" in s and "build_dag.py proof" in s
p.write_text(s)
