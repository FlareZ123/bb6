"""Batch discovery hints; the independent original Python/Lean checker remains authoritative."""
import argparse, json, subprocess
from pathlib import Path

HERE=Path(__file__).resolve().parent

def run(args,rows=None):
    p=subprocess.run([str(x) for x in args],input=rows,text=True,capture_output=True,check=True)
    return p.stdout,p.stderr

def main():
    p=argparse.ArgumentParser()
    p.add_argument("d",type=int)
    p.add_argument("s",type=int)
    p.add_argument("v",type=int)
    p.add_argument("out",type=Path)
    p.add_argument("--deep",action="store_true")
    args=p.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    for name in ("first_query_census","far_census","long_census"):
        subprocess.run(["g++","-O3","-std=c++17",str(HERE/(name+".cpp")),"-o",str(args.out/name)],check=True)
    rows,log=run([args.out/"first_query_census",args.d,args.s,args.v])
    print(log,flush=True)
    hints={}
    def stage(exe,par,kind):
        nonlocal rows
        out,err=run([args.out/exe,*par],rows)
        for line in out.splitlines():
            row,tag,details=line.split("\t")
            assert row not in hints
            if kind=="far": hints[row]=["far",tag]
            else: hints[row]=["sim",int(details.split(",")[1]),int(par[1])]
        lines=err.splitlines()
        assert lines[-1].startswith("# total ")
        print(exe,*par,lines[-1],flush=True)
        rows="".join(x+"\n" for x in lines[:-1])
    stage("far_census",["baseline","5000"],"far")
    stage("long_census",["2000","128"],"sim")
    stage("far_census",["extended","10000"],"far")
    if args.deep:
        stage("long_census",["20000","256"],"sim")
        stage("far_census",["deep","120000"],"far")
    (args.out/"fast-hints.json").write_text(json.dumps(hints,separators=(",",":"))+"\n")
    (args.out/"fast-residual.csv").write_text(rows)
    print("Candidate hints:",len(hints),"residual:",len(rows.splitlines()),flush=True)
if __name__=="__main__":main()
