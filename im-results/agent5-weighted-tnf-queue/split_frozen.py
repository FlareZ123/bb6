#!/usr/bin/env python3
"""Deterministically re-express frozen zero-residual terminal Cover proofs as
small Lean modules. Large ordinary trees split via splitFast; large two-sided
automata checks split by exact trie rows/prefixes, with kernel-checked joins.
This changes generated proof sources, not tables or the exported theorem.
"""
import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import re

HELPER = 'Agent5CoarseRowPartition'
NS = 'BB6.Agent5CoarseRowPartition'
TOK = re.compile(r'[A-Za-z_][A-Za-z0-9_]*')
DECL = re.compile(r'(?m)^(def|theorem) ([A-Za-z_][A-Za-z0-9_]*)\b')
BRANCH = re.compile(r'^\(split (\d+) (\(\d+,(?:true|false)\)) (\d+) #\[\s*')


def digest(s):
    return sha256(s.encode()).hexdigest()


def split_top(s):
    """Split a generated Lean literal on top-level commas, checking delimiters."""
    opens = {'(': ')', '[': ']', '⟨': '⟩', '{': '}'}
    closes = set(opens.values())
    stack, out, start = [], [], 0
    for i, ch in enumerate(s):
        if ch in opens:
            stack.append(opens[ch])
        elif ch in closes:
            if not stack or stack.pop() != ch:
                raise ValueError(f'unbalanced literal at {i}')
        elif ch == ',' and not stack:
            out.append(s[start:i].strip())
            start = i + 1
    if stack:
        raise ValueError('unclosed literal')
    out.append(s[start:].strip())
    if any(not x for x in out):
        raise ValueError('empty literal element')
    return out


def parse_branch(expr):
    m = BRANCH.match(expr)
    if not m:
        return None
    if not expr.endswith('])'):
        raise ValueError('split suffix')
    n, slot, cut = int(m[1]), m[2], int(m[3])
    kids = split_top(expr[m.end():-2])
    if len(kids) != 4*min(cut+1, 6):
        raise ValueError(f'wrong child count {len(kids)} for cut {cut}')
    return n, slot, cut, kids


@dataclass(frozen=True)
class Trie:
    tag: str
    left: object = None
    right: object = None
    leaves: int = 0
    nodes: int = 1

    def render(self):
        if self.tag == 'branch':
            return f'(.branch {self.left.render()} {self.right.render()})'
        return '.' + self.tag


def parse_trie(s):
    ts = re.findall(r'\(|\)|\.branch|\.empty|\.leaf', s)
    if ''.join(ts) != re.sub(r'\s+', '', s):
        raise ValueError('unexpected trie syntax')
    i = 0
    def go():
        nonlocal i
        t = ts[i]
        i += 1
        if t in ('.empty', '.leaf'):
            return Trie(t[1:], leaves=int(t == '.leaf'))
        if t != '(' or ts[i] != '.branch':
            raise ValueError('expected trie branch')
        i += 1
        l, r = go(), go()
        if ts[i] != ')':
            raise ValueError('expected trie closing paren')
        i += 1
        return Trie('branch', l, r, l.leaves+r.leaves, 1+l.nodes+r.nodes)
    t = go()
    if i != len(ts):
        raise ValueError('trailing trie tokens')
    return t


@dataclass
class Unit:
    code: str

    @property
    def defines(self):
        return {m[2] for m in DECL.finditer(self.code)}

    @property
    def references(self):
        return set(TOK.findall(self.code)) - self.defines


class Splitter:
    def __init__(self, path, output, tree_bytes, part_bytes, trie_leaves):
        self.path, self.output = path, output
        self.name = path.stem
        self.source = path.read_text()
        self.tree_bytes, self.part_bytes, self.trie_leaves = tree_bytes, part_bytes, trie_leaves
        self.base_defs, self.units = [], []
        self.stats = dict(tree_splits=0, automata_splits=0, trie_checks=0,
                          ordinary_checks=0, max_trie_leaves=0)
        self.serial = 0

    def add(self, code):
        self.units.append(Unit(code.strip() + '\n'))

    def unique(self, base):
        self.serial += 1
        return f'{base}_recover{self.serial}'

    def safe_type(self, p):
        return f'∀ m, compatible {p} m → WeightedBound {self.bound} m'

    def ordinary(self, p, safe, expr):
        cert, checked = 'cert_' + safe, 'checked_' + safe
        self.add(f'''def {cert} : Tree := {expr}
theorem {checked} : BB6.Agent5CachedPhaseTree.rootCheck {self.bound} {p} {cert} = true := by decide +kernel
theorem {safe} : {self.safe_type(p)} := BB6.Agent5CachedPhaseTree.sound {self.bound} _ {cert} (by decide) {checked}''')
        self.stats['ordinary_checks'] += 1

    def branch(self, p, safe, branch):
        n, slot, cut, kids = branch
        children = []
        for j, expr in enumerate(kids):
            pc, sc = self.unique('p'), self.unique('safe')
            w, r, q = str(bool(j & 2)).lower(), str(bool(j & 1)).lower(), j >> 2
            self.base_defs.append(f'def {pc} := refine {p} {slot} (some ⟨{w},{r},{q}⟩)\n')
            self.prove_tree(pc, sc, expr)
            children.append(sc)
        # Fin cases and Bool constructors are in the original enumerator order.
        cases = '\n'.join('  · exact ' + c for c in children)
        if len(children) < 24:
            cases += '\n  all_goals omega'
        self.add(f'''theorem {safe} : {self.safe_type(p)} := by
  apply BB6.Agent5FastPhaseTree.splitFast {self.bound} {p} {n} {slot} {cut} (by decide) (by decide +kernel) (by decide) (by decide)
  intro mv h
  rcases mv with ⟨w,r,q⟩
  have hcut : q.val ≤ {cut} := by simpa using h
  rcases statesCases q with hq|hq|hq|hq|hq|hq <;> subst q <;> cases w <;> cases r
{cases}''')
        self.stats['tree_splits'] += 1

    def automata(self, p, safe, expr):
        prefix = '(.automata '
        if not expr.startswith(prefix+'⟨') or not expr.endswith('⟩)'):
            raise ValueError('expected generated automata literal')
        left, right, rows = split_top(expr[len(prefix)+1:-2])
        if not rows.startswith('#[') or not rows.endswith(']'):
            raise ValueError('automata state array')
        row_exprs = split_top(rows[2:-1])
        if len(row_exprs) != 12:
            raise ValueError(f'expected 12 trie rows, got {len(row_exprs)}')
        ac = self.unique('auto')
        lname, rname = ac+'_left', ac+'_right'
        self.add(f'def {lname} : BB6.Agent4Automata.Stack := {left}')
        self.add(f'def {rname} : BB6.Agent4Automata.Stack := {right}')
        checks = []
        def emit(t, row, stride, offset):
            name = self.unique(ac+'_trie')
            thm = 'checked_'+name
            q, a = row//2, str(bool(row%2)).lower()
            ty = f'{NS}.trieCheck {p} {ac} {q} {a} {stride} {offset} {name} = true'
            if t.leaves <= self.trie_leaves and t.nodes <= 8*self.trie_leaves:
                self.add(f'def {name} : BB6.Agent1NGram.Trie := {t.render()}')
                checks.append(f'theorem {thm} : {ty} := by decide +kernel')
                self.stats['trie_checks'] += 1
                self.stats['max_trie_leaves'] = max(self.stats['max_trie_leaves'],t.leaves)
            else:
                if t.tag != 'branch':
                    raise ValueError('unsplittable trie')
                l, hl = emit(t.left, row, stride*2, offset)
                r, hr = emit(t.right, row, stride*2, offset+stride)
                self.add(f'def {name} : BB6.Agent1NGram.Trie := .branch {l} {r}')
                checks.append(f'theorem {thm} : {ty} := {NS}.trie_branch {hl} {hr}')
            return name, thm
        trs = [emit(parse_trie(x), i, 1, 0) for i,x in enumerate(row_exprs)]
        self.add(f'def {ac} : BB6.Agent4Automata.Cert := ⟨{lname},{rname},#[{",".join(x[0] for x in trs)}]⟩')
        head = 'checked_'+ac+'_head'
        self.add(f'theorem {head} : {NS}.headCheck {ac} = true := by decide +kernel')
        for x in checks:
            self.add(x)
        row_proofs = []
        for i,(t,h) in enumerate(trs):
            q,a=i//2,str(bool(i%2)).lower()
            rp='checked_'+ac+'_row'+str(i)
            self.add(f'''theorem {rp} : {NS}.rowCheck {p} {ac} {q} {a} = true :=
  {NS}.row_of_trie {h}''')
            row_proofs.append(rp)
        cases='\n'.join('  · exact '+x for x in row_proofs)
        check='checked_'+ac
        self.add(f'''theorem {check} : BB6.Agent4Automata.check {p} {ac} = true := by
  apply {NS}.check_of_rows {head}
  intro q a
  rcases statesCases q with hq|hq|hq|hq|hq|hq <;> subst q <;> cases a
{cases}
theorem {safe} : {self.safe_type(p)} := {NS}.weighted_of_check {self.bound} {p} {ac} {check}''')
        self.stats['automata_splits'] += 1

    def prove_tree(self, p, safe, expr):
        if len(expr.encode()) <= self.tree_bytes:
            self.ordinary(p,safe,expr)
        elif (br := parse_branch(expr)) is not None:
            self.branch(p,safe,br)
        elif expr.startswith('(.automata '):
            self.automata(p,safe,expr)
        else:
            raise ValueError('unsupported oversized generated leaf')

    def parse(self):
        src = self.source
        footer = f'#print axioms safe\nend BB6.{self.name}'
        if not src.rstrip().endswith(footer):
            raise ValueError('expected terminal zero-residual generated root footer')
        body = src[:src.rindex(footer)]
        ms = list(DECL.finditer(body))
        if not ms or ms[0][2] != 'parent' or ms[-1][2] != 'safe':
            raise ValueError('unexpected terminal module declaration sequence')
        header = body[:ms[0].start()]
        if f'namespace BB6.{self.name}\n' not in header:
            raise ValueError('namespace mismatch')
        if re.search(r'^import .*Sub_root',header,re.M):
            raise ValueError('not a terminal module')
        defs = [(m[1],m[2],body[m.start():ms[i+1].start() if i+1<len(ms) else len(body)].strip()+'\n') for i,m in enumerate(ms)]
        self.bound = int(re.search(r'WeightedBound (\d+) m',defs[-1][2])[1])
        self.original_names = {x[1] for x in defs}
        self.header = header
        self.final = defs[-1][2]
        i = 0
        while i<len(defs)-1:
            kind,name,code=defs[i]
            if kind=='def' and (name=='parent' or name.startswith('p_')):
                self.base_defs.append(code)
                i += 1
            elif kind=='def' and name.startswith('cert'):
                if i+2>=len(defs): raise ValueError('incomplete certificate triple')
                _, hname, hcode = defs[i+1]
                _, sname, scode = defs[i+2]
                if not hname.startswith('checked') or not sname.startswith('safe'):
                    raise ValueError('certificate triple mismatch')
                em = re.match(r'def \w+ : Tree := ([\s\S]+)', code.strip())
                pm = re.search(r'compatible (\w+) m → WeightedBound (\d+) m',scode)
                if not em or not pm or int(pm[2])!=self.bound:
                    raise ValueError('unsupported certificate proof')
                expr,p = em[1],pm[1]
                if len(expr.encode())>self.tree_bytes:
                    if any(re.search(r'\b'+re.escape(n)+r'\b',x[2]) for n in (name,hname) for x in defs[i+3:]):
                        raise ValueError('certificate internal definition escapes')
                    self.prove_tree(p,sname,expr)
                else:
                    self.add(code+hcode+scode)
                i+=3
            elif kind=='theorem' and name.startswith('safe'):
                self.add(code)
                i+=1
            else:
                raise ValueError(f'unknown top-level command {kind} {name}')
        if self.stats['tree_splits']+self.stats['automata_splits']==0:
            raise ValueError('no oversized tree found')

    def write(self):
        self.output.mkdir(parents=True,exist_ok=True)
        base=self.name+'RecoverBase'
        # Preserve exactly the original open commands and options in each part.
        local_header=re.sub(r'(?m)^import .*\n','',self.header)
        suffix='\nend BB6.'+self.name+'\n'
        files={}
        def write(name,text):
            file=self.output/(name+'.lean')
            file.write_text(text)
            files[name]=dict(sha256=digest(text),bytes=len(text.encode()))
        write(base,self.header.replace('set_option maxHeartbeats 0',f'import {HELPER}\nset_option maxHeartbeats 0')+'\n'.join(self.base_defs)+suffix)
        # Group small proof units, retaining topological order; each part imports
        # precisely the earlier parts referenced by its generated declarations.
        groups=[]; cur=[]; size=0
        for unit in self.units:
            n=len(unit.code.encode())
            if cur and size+n>self.part_bytes:
                groups.append(cur);cur=[];size=0
            cur.append(unit);size+=n
        if cur:groups.append(cur)
        owners={}
        base_names={m[2] for m in DECL.finditer('\n'.join(self.base_defs))}
        all_names=base_names|{n for u in self.units for n in u.defines}
        if len(all_names)!=len(base_names)+sum(len(u.defines) for u in self.units):
            raise ValueError('duplicate generated declaration name')
        for i,group in enumerate(groups):
            name=f'{self.name}RecoverPart{i:03d}'
            defs={n for u in group for n in u.defines}
            refs={n for u in group for n in u.references}&all_names
            missing=refs-defs-base_names-owners.keys()
            if missing:raise ValueError(f'forward references: {sorted(missing)}')
            imports=sorted({owners[n] for n in refs if n in owners})
            write(name,'import '+base+'\n'+''.join('import '+m+'\n' for m in imports)+local_header+'\n'.join(u.code for u in group)+suffix)
            owners.update({n:name for n in defs})
        # Import all parts: this retains every original surviving declaration.
        write(self.name,'import '+base+'\n'+''.join('import '+f'{self.name}RecoverPart{i:03d}'+'\n' for i in range(len(groups)))+local_header+self.final+'#print axioms safe'+suffix)
        return dict(root=self.name,original_sha256=digest(self.source),bound=self.bound,
                    stats=self.stats,modules=files)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('source',type=Path)
    ap.add_argument('output',type=Path)
    ap.add_argument('roots',nargs='+')
    ap.add_argument('--tree-bytes',type=int,default=48000)
    ap.add_argument('--part-bytes',type=int,default=64000)
    ap.add_argument('--trie-leaves',type=int,default=128)
    args=ap.parse_args()
    plans=[]
    for root in args.roots:
        sp=Splitter(args.source/(root+'.lean'),args.output,args.tree_bytes,args.part_bytes,args.trie_leaves)
        sp.parse();plan=sp.write();plans.append(plan)
        print(root,plan['stats'],len(plan['modules']),'modules',flush=True)
    (args.output/'split-plan.json').write_text(json.dumps(plans,indent=2)+'\n')

if __name__=='__main__':main()
