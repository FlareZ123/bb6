"""Source gate for the final Raw49 parent: witnesses, independent child shards, join."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json,os,re,shutil,subprocess,sys
from prepare_transfer import D,OLD,ALL,prepare
from emit_recovered import main as sweep
from emit_transfer_rle import main as rle

def compile_one(src,work,paths):
    src=Path(src);target=work/src.name
    if src.resolve()!=target.resolve():shutil.copyfile(src,target)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work,*paths])))
    res=subprocess.run(["lean","-j1","-o",str(target.with_suffix(".olean")),target.name],cwd=work,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(f"=== {target.name} ===\n{res.stdout}",flush=True)
    res.check_returncode()
    for line in res.stdout.splitlines():
        if "depends on axioms:" in line:
            axs=line.split("depends on axioms:",1)[1].strip().strip("[]")
            assert set(a.strip() for a in axs.split(",") if a.strip())<={"propext","Classical.choice","Quot.sound"},line
    if "sorryAx" in res.stdout or "native_decide" in res.stdout:raise RuntimeError(target.name)
    return res.stdout

def witnesses(base,delta,work):
    work.mkdir(parents=True,exist_ok=True)
    paths=[delta,base]
    for p in [D.parent/'agent46-raw13-cut'/'Agent46AutoPump.lean',D.parent/'agent1-ngram'/'NGramCertificate.lean',D.parent/'agent4-two-sided-automata'/'TwoSidedAutomata.lean']:
        compile_one(p,work,paths)
    subprocess.run([sys.executable,str(OLD/'emit_sweep_recipes.py'),str(OLD/'rest_sweep_recipes.jsonl'),'BB6.Agent7Raw49RestSweeps',str(work/'Raw49RestSweeps.lean')],check=True)
    subprocess.run([sys.executable,str(OLD/'emit_rle.py'),str(OLD/'rle_recipes.jsonl'),'BB6.Agent7Raw49RLE',str(work/'Raw49RLE.lean')],check=True,env=dict(os.environ,PYTHONPATH=str(D.parent/'agent4-two-sided-automata')))
    sweep(work);rle(work)
    sources=[work/'Raw49RestSweeps.lean',work/'Raw49RLE.lean',D/'Raw49C80Counter.lean',*sorted(work.glob('Raw49RecoveredSweep*.lean')),*sorted(work.glob('Raw49TransferRLE*.lean'))]
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(lambda f:compile_one(f,work,paths),sources))

def children(base,delta,witness,generated,work,ids):
    prepare(generated,witness,ids)
    work.mkdir(parents=True,exist_ok=True)
    paths=[witness,delta,base]
    for i in ids:
        d=generated/f'child{i}';manifest=json.loads((d/'manifest.json').read_text())
        pending={name:set(deps) for name,deps in manifest};done=set()
        with ThreadPoolExecutor(max_workers=3) as pool:
            while pending:
                ready=sorted(n for n,deps in pending.items() if deps<=done)
                assert ready,pending
                logs=list(pool.map(lambda n:compile_one(d/(n+'.lean'),work,paths),ready))
                for n,log in zip(ready,logs):
                    if n==f'Raw49C{i}All':
                        assert f"'BB6.Agent7.Raw49C{i}.all_quotient' depends on axioms:" in log
                    done.add(n);del pending[n]
        print("COMPLETE CHILD",i,flush=True)

def aggregate(ids,source='Raw49Progress95',name='Raw49Complete'):
    assert ids and len(ids)==len(set(ids)) and set(ids)<=set(ALL)
    ns='BB6.Agent7Raw49Complete'
    lines=[f'import {source}']+[f'import Raw49C{i}All' for i in ids]
    lines+=['set_option maxRecDepth 100000','set_option maxHeartbeats 0',f'namespace {ns}',
            'open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47CanonicalFrontier','open BB6.Agent7Raw49Cut',
            'def closedTables : List PartialMachine := ['+','.join(f'BB6.Agent7.Raw49C{i}.p' for i in ids)+']',
            'def removeClosed (p : PartialMachine) : Bool := closedTables.any (equalTable p)',
            'def residuals := BB6.Agent7Raw49Progress95.residuals.filter (fun e => !removeClosed e.2)',
            f'theorem residual_count : residuals.length = {95-len(ids)} := by decide',
            'theorem closedSafe (p : PartialMachine) (h : p ∈ closedTables) (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 7014 m := by',
            '  simp only [closedTables,List.mem_cons,List.mem_nil_iff,or_false] at h',
            '  rcases h with '+' | '.join(['rfl']*len(ids))]
    if len(ids)==1:lines+=['  exact BB6.Agent7.Raw49C'+str(ids[0])+'.all_quotient m hm']
    else:lines += [f'  · exact BB6.Agent7.Raw49C{i}.all_quotient m hm' for i in ids]
    lines += ["""theorem refined (m : Machine) (hm : TNFQuotientCompatible parent m) : WeightedBound 7014 m ∨ ∃ e ∈ residuals, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent7Raw49Progress95.refined m hm with h | ⟨e,he,hq⟩
  · exact Or.inl h
  · cases hh : removeClosed e.2 with
    | false => exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hh]⟩,hq⟩
    | true =>
      obtain ⟨p,hp,hmatch⟩ := List.any_eq_true.mp hh
      have eq := equalTable_sound hmatch
      rw [eq] at hq
      exact Or.inl (closedSafe p hp m hq)"""]
    if len(ids)==95:lines += ["""theorem residual_empty : residuals = [] := by decide
theorem all_quotient (m : Machine) (hm : TNFQuotientCompatible parent m) : WeightedBound 7014 m := by
  rcases refined m hm with h | ⟨e,he,_⟩
  · exact h
  · rw [residual_empty] at he
    simp at he
theorem all (m : Machine) (hm : compatible parent m) : WeightedBound 7014 m :=
  all_quotient m (compatible_quotient hm)
theorem cover : Cover (WeightedBound 7014) parent := .leaf _ all
#print axioms cover"""]
    lines+=['#print axioms refined','#print axioms residual_count',f'end {ns}']
    return '\n'.join(lines)+'\n'

if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='witness':
        witnesses(*map(lambda x:Path(x).resolve(),sys.argv[2:]))
    elif mode=='children':
        children(*map(lambda x:Path(x).resolve(),sys.argv[2:7]),[int(x) for x in sys.argv[7:]])
    elif mode=='join':
        base,delta,witness,work=map(lambda x:Path(x).resolve(),sys.argv[2:6])
        paths=[Path(x).resolve() for x in sys.argv[6:]]
        ids=sorted(int(m.group(1)) for path in paths for f in path.glob('Raw49C*All.olean') if (m:=re.fullmatch(r'Raw49C(\d+)All\.olean',f.name)))
        assert len(ids)==len(set(ids))
        work.mkdir(parents=True,exist_ok=True)
        src=work/'Raw49Complete.lean';src.write_text(aggregate(ids))
        compile_one(src,work,[*paths,witness,delta,base])
        print('JOINED CHILDREN',ids)
    else:raise ValueError(mode)
