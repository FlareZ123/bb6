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
    for name in ("first_query_census","far_census"):
        subprocess.run(["g++","-O3","-std=c++17",str(HERE/(name+".cpp")),"-o",str(args.out/name)],check=True)
    # Some hosted runners omit Boost headers. Fall back to the original
    # exact Python simulation, not a truncated machine representation.
    long_ok=subprocess.run(["g++","-O3","-std=c++17",str(HERE/"long_census.cpp"),"-o",str(args.out/"long_census")],capture_output=True).returncode==0
    rows,log=run([args.out/"first_query_census",args.d,args.s,args.v])
    print(log,flush=True)
    hints={}
    def stage(exe,par,kind):
        nonlocal rows
        if exe=="long_census" and not long_ok:
            from generate_orbit_child import simulate_long
            remain=[]
            for row in rows.splitlines():
                w=simulate_long(tuple(map(int,row.split(","))),int(par[0]),int(par[1]))
                if w[0]=="timeout":remain.append(row)
                else:hints[row]=["sim",int(par[0]),int(par[1])]
            print(exe,*par,"Python fallback; residual",len(remain),flush=True)
            rows="".join(x+"\n" for x in remain)
            return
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
