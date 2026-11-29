"""Untrusted packed/sharded generator for the source-checked high-word path.
Tokens are 16-bit little-endian (a,delta). Split before the 64-bit high
interval becomes insufficient; fall back to nextAt for individual seams.
Only Lean kernel equalities justify the path.
"""
import argparse, hashlib, json
from pathlib import Path
SCALE=1<<64
HEADER=["import PackedHighCertificate","set_option maxHeartbeats 0",
        "set_option maxRecDepth 100000","set_option exponentiation.threshold 10000000",
        "namespace CascadeHighGenerated","open CascadePeriodic CascadeResetShield"]
def fatal(n): return (4<<n)-n-4
def floorceil(n,d):
    q,r=divmod(n,d)
    return q,q+bool(r)
def correction(k,c):
    return (0,1) if k>=128 else floorceil((2*k+c)*SCALE,1<<k)
def safe(k,lo,hi):
    return 8*SCALE<lo+correction(k,3)[0] and hi+correction(k,5)[1]<16*SCALE
def interval_step(k,lo,hi,a,delta):
    cl,ch=correction(k,5)
    den,p=1<<(a+1+delta),3**a
    return ((lo+16*SCALE+cl)*p//den,((hi+16*SCALE+ch)*p+den-1)//den)
def step(x,k):
    if x==(8<<k)-2*k-3: raise ValueError(f"actual fatal coordinate at level {k}")
    assert (8<<k)<x+2*k+3 and x+2*k+5<(16<<k)
    z=x+(16<<k)+2*k+5
    v=(z&-z).bit_length()-1
    assert v>=1
    y=(z>>v)*3**(v-1)
    assert y>x and y%2==1
    j=k
    while y+2*j+5>=(16<<j): j+=1
    assert (8<<j)<=y+2*j+3 and y+2*j+5<(16<<j)
    return y,j,v-1,j-k
def tree_join(lines,paths,heights,prefix):
    def go(i,j):
        if j-i==1: return paths[i]
        m=(i+j)//2
        l,r=go(i,m),go(m,j)
        name=f"{prefix}_{i}_{j}"
        lines.append(f"private theorem {name} : Path Edge {heights[i]} {heights[j]} := path_trans {l} {r}")
        return name
    return go(0,len(paths))
def generate(bound,chunk,shard,out):
    assert bound>=1 and 1<=chunk<=65536 and shard>=1
    out.mkdir(parents=True,exist_ok=True)
    cap=2*fatal(bound)+5
    x,k,steps=9,0,0
    fallback=max_a=0
    boundaries=[2]
    modules=[]
    trace_hash=hashlib.sha256()
    while x<=cap:
        i=len(modules)
        module=f"High{bound}Shard{i:04d}"
        lines=HEADER.copy()
        heights,paths=[],[]
        for b in range(shard):
            if x>cap: break
            h0,k0=(x-5)//2,k
            heights.append(f"h{b}")
            lines.append(f"private def h{b} : Nat := {hex(h0)}")
            lo,hi=floorceil(x*SCALE,1<<k)
            tokens=bytearray()
            record=None
            while len(tokens)//2<chunk and x<=cap:
                y,j,a,delta=step(x,k)
                max_a=max(max_a,a)
                if not safe(k,lo,hi) or a>=256 or delta>=256:
                    if not tokens:
                        record=(k,max(a-1,0))
                        x,k=y,j
                        steps+=1
                        fallback+=1
                        trace_hash.update(f"{a},{delta};".encode())
                    break
                lo,hi=interval_step(k,lo,hi,a,delta)
                tokens.extend((a,delta))
                trace_hash.update(f"{a},{delta};".encode())
                x,k=y,j
                steps+=1
            h1=(x-5)//2
            if record is not None:
                q,t=record
                lines.append(f"private theorem c{b} : nextAt h{b} {q} {t} = some {hex(h1)} := by decide +kernel")
                lines.append(f"private theorem p{b} : Path Edge h{b} {hex(h1)} := exact_fallback_path _ _ _ _ c{b}")
            else:
                count=len(tokens)//2
                assert count>0
                fuel=(count-1).bit_length()
                code=int.from_bytes(tokens,"little")
                lines.append(f"private def ccode{b} : Nat := {hex(code)}")
                lines.append(f"private theorem c{b} : checkHighBlock h{b} {k0} (decodePacked {fuel} {count} ccode{b}) = some ({count},{hex(h1)}) := by decide +kernel")
                lines.append(f"private theorem p{b} : Path Edge h{b} {hex(h1)} := packed_path _ _ _ _ _ _ _ c{b}")
            paths.append(f"p{b}")
        h1=(x-5)//2
        heights.append(hex(h1))
        proof=tree_join(lines,paths,heights,"join")
        lines.extend([f"theorem high_{bound}_shard_{i} : Path Edge {hex(boundaries[-1])} {hex(h1)} := {proof}","end CascadeHighGenerated"])
        (out/f"{module}.lean").write_text("\n".join(lines)+"\n")
        boundaries.append(h1)
        modules.append(module)
    final=f"HighBound{bound}"
    lines=[f"import {m}" for m in modules]+["import OriginalRawGate"]+HEADER[1:]
    proof=tree_join(lines,[f"high_{bound}_shard_{i}" for i in range(len(modules))],
                    [hex(h) for h in boundaries],"joinAll")
    h=(x-5)//2
    lines.extend([
        f"theorem certified_high_prefix_{bound} : ∃ z, Path Edge 2 z ∧ fatal {bound} < z :=",
        f"  ⟨{hex(h)}, {proof}, by decide +kernel⟩",
        f"theorem source_no_fatal_through_high_{bound} (n : Nat) (hn : n≤{bound}) :",
        "    ¬ CascadeSweep.ReachC (2,0) (4*2^n-n-4,0) := by",
        f"  obtain ⟨z,hp,hz⟩ := certified_high_prefix_{bound}",
        "  exact source_fatal_exclusion_of_path _ _ hp hz n hn",
        f"#print axioms certified_high_prefix_{bound}",
        f"#print axioms source_no_fatal_through_high_{bound}",
        "end CascadeHighGenerated","namespace Agent10Raw746","open BusyBeaver",
        "open BusyBeaver.M_1RB0LF_1LC1RA_0RE0RD_HHH1LE_1LF1RC_1LC1LA","open CascadeSweep",
        f"theorem original_machine_halts_iff_surviving_high_{bound+1} :",
        f"    IsHalt target ↔ ∃ n, {bound+1}≤n ∧ (n%6=4 ∨ n%6=5) ∧",
        "      ReachC (2,0) (4*2^n-n-4,0) := by",
        "  rw [original_machine_halts_iff_surviving_257]","  constructor",
        "  · rintro ⟨n,_,hres,hr⟩",f"    by_cases hn : {bound+1}≤n",
        "    · exact ⟨n,hn,hres,hr⟩",
        f"    · exact False.elim (CascadeHighGenerated.source_no_fatal_through_high_{bound} n (by omega) hr)",
        "  · rintro ⟨n,hn,hres,hr⟩","    exact ⟨n,by omega,hres,hr⟩",
        f"#print axioms original_machine_halts_iff_surviving_high_{bound+1}","end Agent10Raw746"])
    (out/f"{final}.lean").write_text("\n".join(lines)+"\n")
    (out/"high-modules.txt").write_text("\n".join(modules+[final])+"\n")
    manifest={"bound":bound,"steps":steps,"shards":len(modules),"chunk":chunk,
              "blocks_per_shard":shard,"fallback":fallback,"max_a":max_a,
              "end_level":k,"endpoint_bits":x.bit_length(),"endpoint_mod_1000000007":x%1000000007,
              "token_sequence_sha256":trace_hash.hexdigest()}
    (out/"high-manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
    print(json.dumps(manifest),flush=True)
if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--bound",type=int,required=True)
    parser.add_argument("--chunk",type=int,default=4096)
    parser.add_argument("--shard",type=int,default=8)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    generate(args.bound,args.chunk,args.shard,args.output)
