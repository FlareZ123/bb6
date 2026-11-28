#!/usr/bin/env python3
"""Proof-gated receipts for untrusted FAR/SMT candidate searches."""
from __future__ import annotations
import argparse, json, re, sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
HEADER = re.compile(r"SMT target line=(\d+).*?code=([^\s]+)")
TRY = re.compile(r"trying (?:line=(\d+) )?dfa=(\d+) reflected=([01]) timeout_ms=(\d+)")
RESULT = re.compile(r"(UNSAT|UNKNOWN) (?:line=(\d+) )?dfa=(\d+) reflected=([01])(?: reason=(.*))?")
AXIOMS = re.compile(r"^'?(hard_[A-Za-z0-9_]+)'? depends on axioms: \[(.*?)\]\s*$")


def parse_hits(text):
    out = []
    for line_no, line in enumerate(text.splitlines(), 1):
        if not line.strip():
            continue
        w = line.split()
        if w[0] != "HIT" or len(w) < 9 or w[5] != "DFA":
            raise ValueError(f"malformed HIT record at line {line_no}")
        idx, code, d, rev = int(w[1]), w[2], int(w[3]), int(w[4])
        if idx < 1 or d < 1 or rev not in (0, 1) or len(code.replace("_", "")) != 36:
            raise ValueError(f"invalid HIT header at line {line_no}")
        n, mm = 6*d+1, 6+2*d
        zm = 7+2*d+2*n
        if w[mm] != "MASK" or zm+2 != len(w) or w[zm] != "Z":
            raise ValueError(f"invalid MASK/Z payload at line {line_no}")
        k = len(out)+1
        key = f"{idx}_d{d}_r{rev}_h{k}"
        out.append({"ordinal":k,"roster_index":idx,"table":code,"dfa_size":d,
                    "reflected":bool(rev),"theorem_name":f"hard_{key}",
                    "proof_checked":False,"axioms":None})
    return out


def generate_lean(text):
    hits = parse_hits(text)
    rows = [x.split() for x in text.splitlines() if x.strip()]
    arr = lambda xs: "["+",".join(map(str,xs))+"]"
    out = ["import FastFAR","open BB6Coverage BB6Coverage.FAR",
           "set_option maxRecDepth 100000","set_option maxHeartbeats 0"]
    for h,w in zip(hits,rows):
        d,n = h["dfa_size"],6*h["dfa_size"]+1
        key = f'{h["roster_index"]}_d{d}_r{int(h["reflected"])}_h{h["ordinal"]}'
        dfa = list(map(int,w[6:6+2*d]))
        ms = 7+2*d
        masks = list(map(int,w[ms:ms+2*n]))
        z = int(w[ms+2*n+1])
        raw = h["table"].replace("_","")
        ts = [raw[i:i+3] for i in range(0,36,3)]
        codes = [24 if t=="---" else 4*(ord(t[2])-65)+2*int(t[0])+int(t[1]=="R") for t in ts]
        p,c,thm = f"p_{key}",f"c_{key}",h["theorem_name"]
        out += [f"def {p} : PartialMachine := fromCodes {arr(codes)}",
                f"def {c} : Data {d} := ⟨0,{arr(dfa)},{arr(masks[:n])},{arr(masks[n:])},{z}⟩"]
        if h["reflected"]:
            out += [f"theorem {thm} (m : Machine) (hm : compatible {p} m) : NeverHalts m :=",
                    f"  reflectNever m ({c}.sound (reflectPartial {p}) ({c}.fastValid_sound _ (by decide)) (reflectTable m) (reflectCompatible {p} m hm))"]
        else:
            out += [f"theorem {thm} (m : Machine) (hm : compatible {p} m) : NeverHalts m :=",
                    f"  {c}.sound {p} ({c}.fastValid_sound _ (by decide)) m hm"]
        out.append(f"#print axioms {thm}")
    return "\n".join(out)+"\n"


def parse_log(text,hits,target):
    target = target or None
    current, encoding, complete, rows = None,None,False,{}
    for line in text.splitlines():
        m = HEADER.search(line)
        if m:
            current = int(m.group(1))
            if target is None: target = m.group(2)
            if "encoding=" in line: encoding = line.rsplit("encoding=",1)[1].strip()
            continue
        if "encoding=" in line and encoding is None:
            encoding = line.rsplit("encoding=",1)[1].strip()
        m = TRY.search(line)
        if m:
            row = int(m.group(1)) if m.group(1) else current
            d,rev,timeout = int(m.group(2)),int(m.group(3)),int(m.group(4))
            rows[(row,d,rev)] = {"line":row,"dfa_size":d,"reflected":bool(rev),
                                 "timeout_ms":timeout,"status":"running"}
            continue
        m = RESULT.search(line)
        if m:
            row = int(m.group(2)) if m.group(2) else current
            d,rev = int(m.group(3)),int(m.group(4))
            item = rows.setdefault((row,d,rev),{"line":row,"dfa_size":d,"reflected":bool(rev)})
            item["status"] = m.group(1).lower()
            if m.group(5): item["reason"] = m.group(5)
            continue
        if "NO_SMT_CERTIFICATE" in line or "ROSTER_SHARD_COMPLETE" in line or re.search(r"\bcompleted=\d+ hits=\d+",line):
            complete = True
    for h in hits:
        match = [v for (row,d,rev),v in rows.items()
                 if d==h["dfa_size"] and rev==int(h["reflected"]) and (row is None or row==h["roster_index"])]
        if match: match[-1]["status"] = "candidate_emitted"
    if hits:
        complete = True
        if target is None and len({h["table"] for h in hits})==1: target=hits[0]["table"]
    return target,list(rows.values()),complete,encoding


def build_receipt(target,search,hits_text,proof):
    hits = parse_hits(hits_text)
    target,orientations,complete,encoding = parse_log(search,hits,target)
    if not complete: raise ValueError("search log has no completion marker and no candidate hit")
    if not hits and any(x.get("status")=="running" for x in orientations):
        raise ValueError("search log ended with an unresolved orientation and no candidate")
    if hits:
        if proof is None: raise ValueError("HIT records exist but no Lean proof log was supplied")
        if re.search(r"sorryAx|native_decide|error:",proof,re.I):
            raise ValueError("Lean proof log contains a forbidden axiom/tactic or an error")
        profiles={}
        for line in proof.splitlines():
            m=AXIOMS.match(line.strip())
            if m: profiles[m.group(1)] = [x.strip() for x in m.group(2).split(",") if x.strip()]
        for h in hits:
            name=h["theorem_name"]
            if name not in profiles: raise ValueError(f"missing transitive axiom report for {name}")
            axioms=profiles[name]
            extra=sorted(set(axioms)-ALLOWED)
            if extra: raise ValueError(f"{name} uses unapproved axioms: {extra}")
            h["proof_checked"],h["axioms"]=True,axioms
    checked=sum(bool(h["proof_checked"]) for h in hits)
    if checked!=len(hits): raise ValueError("not every emitted candidate has an audited Lean theorem")
    return {"schema":"bb6-far-outcome-v1","target":target,"encoding":encoding,
            "search_completed":True,"orientation_results":orientations,
            "candidate_count":len(hits),"checked_hit_count":checked,
            "outcome":"checked_nonhalting_certificates" if hits else "no_candidate_emitted",
            "machine_verdict":("each listed partial table is certified NeverHalts for all compatible completions"
                               if hits else "undecided; a bounded search miss is not a machine verdict"),
            "candidates":hits,
            "interpretation":"UNSAT applies only to the encoded finite-automata certificate size/orientation; UNKNOWN is unresolved. No-candidate output does not prove nonhalting."}


def main():
    p=argparse.ArgumentParser()
    sub=p.add_subparsers(dest="cmd",required=True)
    g=sub.add_parser("generate-lean"); g.add_argument("hits",type=Path); g.add_argument("output",type=Path)
    r=sub.add_parser("receipt"); r.add_argument("--target",default=""); r.add_argument("--search-log",type=Path,required=True)
    r.add_argument("--hits",type=Path,required=True); r.add_argument("--proof-log",type=Path); r.add_argument("--receipt",type=Path,required=True)
    a=p.parse_args()
    if a.cmd=="generate-lean":
        text=a.hits.read_text(); a.output.parent.mkdir(parents=True,exist_ok=True); a.output.write_text(generate_lean(text))
        print(f"generated {sum(x.startswith('HIT ') for x in text.splitlines())} uniquely named FAR theorem(s)")
        return 0
    try:
        search=a.search_log.read_text() if a.search_log.exists() else ""
        hits=a.hits.read_text() if a.hits.exists() else ""
        proof=a.proof_log.read_text() if a.proof_log and a.proof_log.exists() else None
        receipt=build_receipt(a.target,search,hits,proof)
        a.receipt.parent.mkdir(parents=True,exist_ok=True); a.receipt.write_text(json.dumps(receipt,indent=2)+"\n")
        print(json.dumps({k:receipt[k] for k in ("target","candidate_count","checked_hit_count","outcome","machine_verdict")},sort_keys=True))
        return 0
    except Exception as e:
        print(f"FAR receipt error: {e}",file=sys.stderr); return 1


if __name__=="__main__":
    raise SystemExit(main())
