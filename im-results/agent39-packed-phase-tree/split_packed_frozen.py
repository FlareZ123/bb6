#!/usr/bin/env python3
"""Kernel-rechecked alternative to split_frozen.py for frozen phase-tree roots.

The emitted module retains the original namespace, parent definition and safe
statement. Packed automata and chunk joins use independent soundness theorems.
No converter output is trusted as a proof until Lean accepts the full closure.
"""
import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import re
from pack_frozen_automata import pack_cert, split_top, trie_indices, transform

TREE = 'BB6.Agent39PackedPhaseTree'
AUTO = 'BB6.Agent39PackedAutomata'
TOK = re.compile(r'[A-Za-z_][A-Za-z0-9_]*')
DECL = re.compile(r'(?m)^(def|theorem) ([A-Za-z_][A-Za-z0-9_]*)\b')
BRANCH = re.compile(r'^\(split (\d+) (\(\d+,(?:true|false)\)) (\d+) #\[\s*')


def digest(s):
    return sha256(s.encode()).hexdigest()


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


def packed_expr(expr):
    packed, _ = transform(expr)
    return packed.removeprefix('import PackedPhaseTree\n')


@dataclass
class Unit:
    code: str
    cost: int = 0

    @property
    def defines(self):
        return {m[2] for m in DECL.finditer(self.code)}

    @property
    def references(self):
        return set(TOK.findall(self.code)) - self.defines


class Splitter:
    def __init__(self, path, output, tree_bytes, part_bytes, chunk_size, part_cost):
        self.path, self.output = path, output
        self.name = path.stem
        self.source = path.read_text()
        self.tree_bytes, self.part_bytes = tree_bytes, part_bytes
        self.chunk_size, self.part_cost = chunk_size, part_cost
        self.base_defs, self.units = [], []
        self.stats = dict(tree_splits=0, chunked_automata=0, chunks=0, ordinary_checks=0)
        self.serial = 0

    def add(self, code, cost=0):
        self.units.append(Unit(code.strip() + '\n', cost))

    def unique(self, base):
        self.serial += 1
        return f'{base}_packed{self.serial}'

    def safe_type(self, p):
        return f'∀ m, compatible {p} m → WeightedBound {self.bound} m'

    def ordinary(self, p, safe, expr, cost):
        cert, checked = 'cert_' + safe, 'checked_' + safe
        self.add(f'''def {cert} : {TREE}.Tree := {expr}
theorem {checked} : {TREE}.rootCheck {self.bound} {p} {cert} = true := by decide +kernel
theorem {safe} : {self.safe_type(p)} := {TREE}.sound {self.bound} _ {cert} (by decide) {checked}''', cost)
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
        cases = '\n'.join('  · exact ' + c for c in children)
        if len(children) < 24:
            cases += '\n  all_goals omega'
        self.add(f'''theorem {safe} : {self.safe_type(p)} := by
  apply BB6.Agent5FastPhaseTree.splitFast {self.bound} {p} {n} {slot} {cut} (by decide) (by decide +kernel) (by decide) (by decide)
  intro mv h
  rcases mv with ⟨w,r,q⟩
  have hcut : q.val ≤ {cut} := by simpa using h
  rcases statesCases q with hq|hq|hq|hq|hq|hq <;> subst q <;> cases w <;> cases r
{cases}''', 1)
        self.stats['tree_splits'] += 1

    def automata(self, p, safe, expr):
        prefix = '(.automata ⟨'
        if not expr.startswith(prefix) or not expr.endswith('⟩)'):
            raise ValueError('expected automata literal')
        left, right, rows = split_top(expr[len(prefix):-2])
        if not rows.startswith('#[') or not rows.endswith(']'):
            raise ValueError('expected trie array')
        row_exprs = split_top(rows[2:-1])
        if len(row_exprs) != 12:
            raise ValueError('expected 12 trie rows')
        ac = self.unique('auto')
        lname, rname = ac+'_left', ac+'_right'
        self.add(f'def {lname} : BB6.Agent4Automata.Stack := {left}')
        self.add(f'def {rname} : BB6.Agent4Automata.Stack := {right}')
        rdata = []
        for i,r in enumerate(row_exprs):
            ids = trie_indices(r)
            mask = sum(1 << j for j in ids)
            chunks = []
            for j in range(0,len(ids),self.chunk_size):
                chunk = ids[j:j+self.chunk_size]
                name = f'{ac}_row{i}_chunk{j//self.chunk_size}'
                cm = sum(1 << k for k in chunk)
                self.add(f'def {name} : List Nat := [{",".join(map(str,chunk))}]')
                chunks.append((name, cm))
            index_expr = ' ++ '.join(x[0] for x in chunks) or '[]'
            self.add(f'def {ac}_row{i} : {AUTO}.Row := ⟨{index_expr},{mask}⟩')
            rdata.append((i,mask,chunks,index_expr))
        self.add(f'def {ac} : {AUTO}.PackedCert := ⟨{lname},{rname},#[{",".join(f"{ac}_row{i}" for i in range(12))}]⟩')
        head = f'{ac}_head'
        self.add(f'theorem {head} : {AUTO}.headCheck {ac} = true := by decide +kernel',1)
        row_proofs=[]
        for i,mask,chunks,index_expr in rdata:
            q,a=i//2,str(bool(i%2)).lower()
            pre=f'{ac}_row{i}'
            enc, steps = [], []
            for name,cm in chunks:
                en,ck=name+'_enc',name+'_step'
                self.add(f'theorem {en} : {AUTO}.maskOf {name} = {cm} := by decide +kernel',1)
                self.add(f'theorem {ck} : {AUTO}.checkIndices {p} {ac} {q} {a} {name} = true := by decide +kernel',2)
                enc.append(en);steps.append(ck)
                self.stats['chunks'] += 1
            rm, rs, rp=pre+'_mask',pre+'_steps',pre+'_checked'
            rmas = f'theorem {rm} : ({AUTO}.row {ac} {q} {a}).mask = {AUTO}.maskOf ({AUTO}.row {ac} {q} {a}).indices := by\n  change {mask} = {AUTO}.maskOf ({index_expr})\n'
            if enc:
                rmas+=f'  simp only [{AUTO}.maskOf_append, {", ".join(enc)}] <;> decide +kernel'
            else: rmas+='  rfl'
            rsteps=f'theorem {rs} : {AUTO}.checkIndices {p} {ac} {q} {a} ({AUTO}.row {ac} {q} {a}).indices = true := by\n  change {AUTO}.checkIndices {p} {ac} {q} {a} ({index_expr}) = true\n'
            if steps:
                rsteps+=f'  simp only [{AUTO}.checkIndices_append, {", ".join(steps)}, Bool.and_self]'
            else: rsteps+='  rfl'
            self.add(rmas,1); self.add(rsteps,1)
            self.add(f'theorem {rp} : {AUTO}.rowCheck {p} {ac} {q} {a} = true := {AUTO}.rowCheck_of_parts {rm} {rs}')
            row_proofs.append(rp)
        cases='\n'.join('  · exact '+x for x in row_proofs)
        check=f'{ac}_checked'
        self.add(f'''theorem {check} : {AUTO}.check {p} {ac} = true := by
  apply {AUTO}.check_of_rows {head}
  intro q a
  rcases statesCases q with hq|hq|hq|hq|hq|hq <;> subst q <;> cases a
{cases}
theorem {safe} : {self.safe_type(p)} := {AUTO}.weighted_of_check {self.bound} {p} {ac} {check}''',1)
        self.stats['chunked_automata']+=1

    def prove_tree(self,p,safe,expr):
        packed = packed_expr(expr)
        # The number of checks matters even in small sources dominated by
        # short side-cycle and last-hole nodes.
        cost = expr.count('(.side ')+expr.count('(.last ')+4*expr.count('(.automata ')+expr.count('(split ')
        if len(packed.encode()) <= self.tree_bytes and cost <= self.part_cost:
            self.ordinary(p,safe,packed,max(1,cost))
        elif (br:=parse_branch(expr)) is not None:
            self.branch(p,safe,br)
        elif expr.startswith('(.automata '):
            self.automata(p,safe,expr)
        else:
            raise ValueError('unsupported oversized generated leaf')

    def parse(self):
        src=self.source
        footer=f'#print axioms safe\nend BB6.{self.name}'
        if not src.rstrip().endswith(footer):
            raise ValueError('expected terminal zero-residual root')
        body=src[:src.rindex(footer)]
        ms=list(DECL.finditer(body))
        if not ms or ms[0][2]!='parent' or ms[-1][2]!='safe':
            raise ValueError('unexpected declaration sequence')
        header=body[:ms[0].start()]
        if f'namespace BB6.{self.name}\n' not in header or re.search(r'^import .*Sub_root',header,re.M):
            raise ValueError('not a terminal module')
        defs=[(m[1],m[2],body[m.start():ms[i+1].start() if i+1<len(ms) else len(body)].strip()+'\n') for i,m in enumerate(ms)]
        self.bound=int(re.search(r'WeightedBound (\d+) m',defs[-1][2])[1])
        self.header='import PackedPhaseTree\n'+header
        self.final=defs[-1][2]
        i=0
        while i<len(defs)-1:
            kind,name,code=defs[i]
            if kind=='def' and (name=='parent' or name.startswith('p_')):
                self.base_defs.append(code);i+=1
            elif kind=='def' and name.startswith('cert'):
                if i+2>=len(defs): raise ValueError('incomplete certificate triple')
                _,hname,hcode=defs[i+1]; _,sname,scode=defs[i+2]
                if not hname.startswith('checked') or not sname.startswith('safe'):
                    raise ValueError('certificate triple mismatch')
                em=re.match(r'def \w+ : Tree := ([\s\S]+)',code.strip())
                pm=re.search(r'compatible (\w+) m → WeightedBound (\d+) m',scode)
                if not em or not pm or int(pm[2])!=self.bound:
                    raise ValueError('unsupported certificate proof')
                if any(re.search(r'\b'+re.escape(n)+r'\b',x[2]) for n in (name,hname) for x in defs[i+3:]):
                    raise ValueError('certificate internal definition escapes')
                self.prove_tree(pm[1],sname,em[1]);i+=3
            elif kind=='theorem' and name.startswith('safe'):
                self.add(code,1);i+=1
            else: raise ValueError(f'unknown top-level command {kind} {name}')

    def write(self):
        self.output.mkdir(parents=True,exist_ok=True)
        base=self.name+'PackedBase'
        local_header=re.sub(r'(?m)^import .*\n','',self.header)
        suffix='\nend BB6.'+self.name+'\n'
        files={}
        def write(name,s):
            (self.output/(name+'.lean')).write_text(s)
            files[name]=dict(sha256=digest(s),bytes=len(s.encode()))
        write(base,self.header+'\n'.join(self.base_defs)+suffix)
        groups=[];cur=[];size=cost=0
        for unit in self.units:
            n=len(unit.code.encode())
            if cur and (size+n>self.part_bytes or cost+unit.cost>self.part_cost):
                groups.append(cur);cur=[];size=cost=0
            cur.append(unit);size+=n;cost+=unit.cost
        if cur:groups.append(cur)
        owners={}
        base_names={m[2] for m in DECL.finditer('\n'.join(self.base_defs))}
        all_names=base_names|{n for u in self.units for n in u.defines}
        if len(all_names)!=len(base_names)+sum(len(u.defines) for u in self.units):
            raise ValueError('duplicate generated declaration')
        for i,group in enumerate(groups):
            name=f'{self.name}PackedPart{i:03d}'
            defs={n for u in group for n in u.defines}
            refs={n for u in group for n in u.references}&all_names
            missing=refs-defs-base_names-owners.keys()
            if missing:raise ValueError(f'forward references: {sorted(missing)}')
            imports=sorted({owners[n] for n in refs if n in owners})
            write(name,'import '+base+'\n'+''.join('import '+m+'\n' for m in imports)+local_header+'\n'.join(u.code for u in group)+suffix)
            owners.update({n:name for n in defs})
        write(self.name,'import '+base+'\n'+''.join('import '+f'{self.name}PackedPart{i:03d}'+'\n' for i in range(len(groups)))+local_header+self.final+'#print axioms safe'+suffix)
        return dict(root=self.name,original_sha256=digest(self.source),bound=self.bound,stats=self.stats,modules=files)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('source',type=Path)
    ap.add_argument('output',type=Path)
    ap.add_argument('roots',nargs='+')
    ap.add_argument('--tree-bytes',type=int,default=20000)
    ap.add_argument('--part-bytes',type=int,default=30000)
    ap.add_argument('--chunk-size',type=int,default=32)
    ap.add_argument('--part-cost',type=int,default=160)
    args=ap.parse_args(); plans=[]
    for root in args.roots:
        sp=Splitter(args.source/(root+'.lean'),args.output,args.tree_bytes,args.part_bytes,args.chunk_size,args.part_cost)
        sp.parse();plan=sp.write();plans.append(plan)
        print(root,plan['stats'],len(plan['modules']),'modules',flush=True)
    (args.output/'packed-split-plan.json').write_text(json.dumps(plans,indent=2)+'\n')

if __name__=='__main__':main()
