"""Replay compact Raw55 sibling candidate certificates; all checks use original Lean."""
from pathlib import Path
from collections import Counter
from itertools import product
import base64, gzip, hashlib, json, subprocess, sys, tempfile

ROOT = Path(__file__).resolve().parent
IM = ROOT.parent
TAG = sys.argv[1]
COMPACT = None
if TAG.startswith("LA1") and TAG not in ("LA10RD","LA10LD","LA11LC","LA11RA","LA11RF","LA11LF"):
    COMPACT = json.loads(gzip.decompress(base64.b64decode((ROOT/"la1_extra_compact.json.gz.b64").read_text())))
    c = COMPACT["branches"][TAG]
    c.update(move="1LA", b1=TAG[3:], parent=f"1RB---_1RC{TAG[3:]}_0RD---_1LD0RE_---1LA_------")
    c["seeds"] = [COMPACT["seeds"][i] for i in c["seeds"]]
SPEC = (json.loads(gzip.decompress((ROOT/(TAG.lower()+"_candidate.json.gz")).read_bytes())) if TAG in ("LA","RB1")
        else json.loads(gzip.decompress(base64.b64decode((ROOT/"la1_ra_rf.json.gz.b64").read_text())))[TAG] if TAG in ("LA11RA","LA11RF")
        else json.loads((ROOT/"la11lf_candidate.json").read_text()) if TAG == "LA11LF"
        else c if COMPACT is not None
        else json.loads((ROOT/"la1_subparents.json").read_text())[TAG] if TAG.startswith("LA1")
        else json.loads((ROOT/(TAG.lower()+"_complete.json")).read_text()) if TAG in ("Z0LF","Z1LF")
        else json.loads((ROOT/"zero_rc_subparents.json").read_text())[TAG] if TAG.startswith("Z")
        else json.loads((IM/"agent25-raw55/rb_candidate.json").read_text()) if TAG == "RB"
        else json.loads((IM/"agent25-raw55/ra_candidate.json").read_text()) if TAG == "RA"
        else json.loads((ROOT/"rc_candidate.json").read_text()) if TAG == "RC"
        else json.loads((ROOT/(TAG.lower()+"_complete.json")).read_text()) if TAG in ("LF0LE","LF0LA","LF0LB","LF1LA","LF1LB") or TAG.startswith(("LB1C","RD0E","RE1E","X")) or (TAG.startswith("OLF") and (ROOT/(TAG.lower()+"_complete.json")).exists())
        else json.loads((ROOT/"lf_more_subparents.json").read_text())[TAG] if TAG in ("LF0LC","LF1LC","LF0RF","LF1RD")
        else json.loads(gzip.decompress(base64.b64decode((ROOT/"lf_extra.json.gz.b64").read_text())))[TAG] if TAG in ("LF0LF","LF0RB","LF0RC","LF1LE","LF1LF","LF1RB","LF1RC","LF1RF")
        else json.loads(gzip.decompress(base64.b64decode((ROOT/"lf_remaining.json.gz.b64").read_text())))[TAG] if TAG in ("LF0RA","LF1RA","LF1RE")
        else json.loads((IM/"agent25-raw55/olf_subparents.json").read_text())[TAG] if TAG.startswith("OLF")
        else json.loads((ROOT/"siblings.json").read_text())[TAG])
OUT = ROOT / ("generated-"+TAG.lower())
OUT.mkdir(exist_ok=True)
sys.path[:0] = [str(IM/x) for x in (
    "agent31-three-hole-tnf", "agent10-tnf-multipump", "agent1-ngram",
    "agent32-raw59")]
from generate_four_hole import masks, move, slot
from emit_ngram import emit as emit_ngram
from emit_long_last import emit_long_last

B = SPEC["bound"]
# Five-hole subparents refine the E1 sibling at one additional slot.
C1 = SPEC.get("c1")
F0 = SPEC.get("f0")
B1 = SPEC.get("b1")
E0 = SPEC.get("e0")
EXTRA_SLOT = SPEC.get("extra_slot")
EXTRA_MOVE = SPEC.get("extra_move")
assert (EXTRA_SLOT is None) == (EXTRA_MOVE is None)
assert sum(x is not None for x in (C1, F0, B1, E0, EXTRA_SLOT)) <= 1
if EXTRA_SLOT is not None:
    assert TAG.startswith("X") and EXTRA_SLOT == {"0LE":8,"1LE":8,"1RA":1,"1RF":11}[SPEC["move"]]
    assert TAG == f"X{SPEC['move']}_{EXTRA_SLOT}_{EXTRA_MOVE}"
PARENT_TEXT = SPEC["parent"] if any(x is not None for x in (C1, F0, B1, E0, EXTRA_SLOT)) else f"1RB---_1RC---_0RD---_1LD0RE_---{SPEC['move']}_------"
MOVES = [w+d+q for w,d,q in product("01","LR","ABCDEF")]
PREFIX = "Raw55"+TAG
NS = "BB6.Agent9"+PREFIX+"Audit"
SWEEPS = "BB6.Agent9"+PREFIX+"Sweeps"
PARENT = TAG.lower()+"Parent"
CHUNK = 240
SHARD = 5000

def emit(name, imports, body, namespace=NS, opens=None):
    if opens is None:
        opens = ("BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath "
                 "BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit")
    (OUT/(name+".lean")).write_text(
        "".join("import "+x+"\n" for x in imports)
        + "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
        + f"namespace {namespace}\nopen {opens}\n"
        + body + f"\nend {namespace}\n")

def compile_cpp(src, out):
    subprocess.run(["g++","-std=c++20","-O3",str(src),"-o",str(out)],check=True)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def generate():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        sweep_modules = {}
        recipe_batches = ([SPEC["recipes"][i:i+12] for i in range(0, len(SPEC["recipes"]), 12)]
                          if TAG in ("LA","RB1","LF0LE","LF0LA","LF0LB","LF1LA","LF1LB") else [SPEC["recipes"]])
        for j, batch in enumerate(recipe_batches):
            mod = PREFIX+"Sweeps"+(f"Batch{j:02}" if TAG in ("LA","RB1","LF0LE","LF0LA","LF0LB","LF1LA","LF1LB") else "")
            ns = SWEEPS+(f"Batch{j:02}" if TAG in ("LA","RB1","LF0LE","LF0LA","LF0LB","LF1LA","LF1LB") else "")
            recipes = work/"recipes.jsonl"
            recipes.write_text("".join(json.dumps(rec)+"\n" for rec in batch))
            subprocess.run([sys.executable,str(IM/"agent7-raw49/emit_sweep_recipes.py"),
                            str(recipes),ns,str(OUT/(mod+".lean"))],check=True)
            sweep_modules.update({rec[0]:(mod,ns) for rec in batch})
        seeds = work/"seeds.txt"
        seeds.write_text("\n".join(SPEC["seeds"])+"\n")
        compile_cpp(IM/"agent2-tnf-raw124/fast_partition.cpp",work/"enumerate")
        prefix=work/"tree"
        subprocess.run([str(work/"enumerate"),PARENT_TEXT,"1000","32",str(prefix)],check=True)
        raw=prefix.with_suffix(".open").read_bytes()
        treebytes=prefix.with_suffix(".json").read_bytes()
        assert digest(raw)==SPEC["openSha"]
        assert digest(treebytes)==SPEC["treeSha"]
        rows=raw.decode().splitlines()
        assert len(rows)==len(set(rows))==SPEC["counts"]["open"]
        tree=json.loads(treebytes)
        if tree[0] == "split":
            assert tree[:3]==["split",*SPEC.get("root",[12 if TAG=="LC" else 8,8])]
        else:
            # An automaton can prove the parent itself before the first split.
            assert TAG.startswith(("LB1C","OLF","Z","RD0E","RE1E","X")) and tree == ["open",PARENT_TEXT] and SPEC["root"] == tree[1:3]
        if COMPACT is not None:
            for key in ("ngrams","late","lateCycles"):
                SPEC[key] = {i:[rows[int(i)].replace("_",""),*v] for i,v in SPEC[key].items()}
            SPEC["bidfa"] = {i:[rows[int(i)].replace("_",""),COMPACT["params"][v[0]],v[1:]] for i,v in SPEC["bidfa"].items()}
        index={row:i for i,row in enumerate(rows)}
        cert={}
        modules={}
        compile_cpp(IM/"agent19-raw40-cut/farbank.cpp",work/"farbank")
        bank_input="".join(f"{i} {row.replace('_','')}\n" for i,row in enumerate(rows))
        bank=subprocess.run([str(work/"farbank"),"0",str(seeds)],input=bank_input,
                            text=True,capture_output=True,check=True)
        print(bank.stderr,flush=True)
        witnesses=dict(line.split() for line in bank.stdout.splitlines())
        assert len(witnesses)==SPEC["far"]
        for key,code in witnesses.items():
            i=int(key)
            p=tuple(rows[i].replace("_","")[j:j+3] for j in range(0,36,3))
            d,D,L,R,z=masks(p,int(code[0]),[int(c,36) for c in code[1:]])
            cert[i]=f".far {str(code[0]=='1').lower()} {d} ⟨0,{D},{L},{R},{z}⟩"
        for rec in SPEC["recipes"]:
            i,table=rec[:2]
            assert rows[i].replace("_","")==table and i not in cert
            mod, ns = sweep_modules[i]
            cert[i]=f".proven {ns}.M{i}.table {ns}.M{i}.never"
            modules[i]=mod
        special_lasts = {}
        for key,(table,kind) in SPEC["counters"].items():
            i=int(key)
            assert rows[i].replace("_","")==table and i not in cert
            if TAG == "X0LE_8_1LF":
                assert (i,kind,table)==(331,"M331","1RB1LA1RC1RF0RD---1LD0RE1LF0LE0RA0LE")
                cert[i]=".proven BB6.Agent25Raw55X0LE331.table BB6.Agent25Raw55X0LE331.never"
                modules[i]="Raw55X0LE1LF331"
                continue
            if TAG == "X1LE_8_1LB":
                assert (i,kind,table)==(102,"M102","1RB1RF1RC0LB0RD1RA1LD0RE1LB1LE---0RC")
                cert[i]=".proven BB6.Agent9Raw55X1LE1LB102.table BB6.Agent9Raw55X1LE1LB102.never"
                modules[i]="Raw55X1LE1LB102"
                continue
            if TAG == "X0LE_8_0LA":
                expected={1316:"1RB1LE1RC0RE0RD0RF1LD0RE0LA0LE1RA---",1325:"1RB1LE1RC1RF0RD0RF1LD0RE0LA0LE1RA---",1333:"1RB1LE1RC---0RD0RF1LD0RE0LA0LE1RF0RB",1396:"1RB1LE1RC0RB0RD1RF1LD0RE0LA0LE0RA---"}
                assert i in expected and table==expected[i] and kind==f"M{i}"
                ns=f"BB6.Agent{'9' if i==1396 else '25'}Raw55X0LE0LA{i}"
                cert[i]=f".proven {ns}.table {ns}.never"
                modules[i]=f"Raw55X0LE0LA{i}"
                continue
            if TAG == "X0LE_8_0LF":
                expected={622:"1RB---1RC0RB0RD0RA1LD0RE0LF0LE1LA1LE",627:"1RB---1RC0LD0RD0RA1LD0RE0LF0LE1LB1LE",721:"1RB---1RC1RF0RD0RB1LD0RE0LF0LE1RA1LE",1114:"1RB1LF1RC0RB0RD---1LD0RE0LF0LE1LA1RD"}
                assert i in expected and table==expected[i] and kind==f"M{i}"
                ns=f"BB6.Agent25Raw55X0LE{i}"
                cert[i]=f".proven {ns}.table {ns}.never"
                modules[i]=f"Raw55X0LE0LF{i}"
                continue
            if TAG == "X1RA_1_1RF":
                assert (i,kind,table)==(300,"M300","1RB1RF1RC0LC0RD1LF1LD0RE---1RA1LC1RB")
                cert[i]=".proven BB6.Agent25Raw55X1RA300.table BB6.Agent25Raw55X1RA300.never"
                modules[i]="Raw55X1RA1RF300"
                continue
            if TAG == "X1RA_1_0LF":
                assert (i,kind,table)==(372,"M372","1RB0LF1RC0RE0RD---1LD0RE1RD1RA1LE1LF")
                cert[i]=".proven BB6.Agent25Raw55X1RA372.table BB6.Agent25Raw55X1RA372.never"
                modules[i]="Raw55X1RA0LF372"
                continue
            if TAG == "OLF0LA":
                expected={1660:"1RB1LB1RC1LD0RD1RE1LD0RE0RC0LF0LA---",2133:"1RB1LF1RC---0RD0RA1LD0RE1RD0LF0LA0LE",2135:"1RB1LF1RC---0RD0RA1LD0RE1RD0LF0LA0LF"}
                assert i in expected and table==expected[i] and kind==f"M{i}"
                if i==1660:
                    ns="BB6.Agent9Raw55OLF0LA1660"
                    cert[i]=f".proven {ns}.table {ns}.never"
                    modules[i]="Raw55OLF0LA1660Growth"
                else:
                    ns="BB6.Agent9Raw55OLF0LA213x"
                    variant=str(i==2135).lower()
                    cert[i]=f".proven ({ns}.parent {variant}) ({ns}.never {variant})"
                    modules[i]="Raw55OLF0LA213xCorrelated"
                continue
            if TAG == "OLF1LB":
                assert (i,kind,table)==(14,"Packet14","1RB1RE1RC0LA0RD0RA1LD0RE0LB0LF1LB---")
                cert[i] = ".proven BB6.Agent9Raw55OLF1LB14.table BB6.Agent9OLF14Bridge.never"
                modules[i] = "Raw55OLF14Bridge"
                continue
            if TAG == "OLF1LE":
                expected={434:"1RB---1RC0RE0RD1RA1LD0RE0LA0LF1LE1LB",847:"1RB1LA1RC1RE0RD---1LD0RE0RA0LF1LE0LF",990:"1RB---1RC1RB0RD1RA1LD0RE0RB0LF1LE0LF"}
                assert i in expected and table==expected[i] and kind==f"M{i}"
                if i==847:
                    cert[i]=".proven BB6.Agent9Raw55OLF1LE847.table BB6.Agent9Raw55OLF1LE847.never"
                    modules[i]="Raw55OLF1LE847Grammar"
                else:
                    n=84192029983184723 if i==434 else 136333196
                    cert[i]=f".last {n} (0,true)"
                    modules[i]="Raw55OLF1LELongChecks"
                    special_lasts[i]=f"BB6.Agent9OLF1LELongChecks.check{i}"
                continue
            if TAG == "OLF1RA":
                assert (i,kind,table)==(874,"Growth874","1RB0LE1RC1LF0RD---1LD0RE1RD0LF1RA0LB")
                cert[i] = ".proven BB6.Agent9Raw55OLF874Macro.table BB6.Agent9Raw55OLF874Cycle.never"
                modules[i] = "Raw55OLF874Never"
                continue
            if TAG == "OLF1RE":
                assert kind == f"M{i}" and i in (66,103,106,108,149,380,381,466,610,787)
                ns = "BB6.Agent9Raw55OLF1RE"
                cert[i] = f".proven {ns}.{kind}.table {ns}.{kind}.never"
                modules[i] = PREFIX+kind if i in (149,380,610) else PREFIX+"Counter"
                continue
            if TAG == "RE1E1LF":
                expected=dict([[1050,"1RB0LA1RC---0RD1LC1LD0RE1LF1RE1RA0LF"],[1051,"1RB0LF1RC---0RD1LC1LD0RE1LF1RE1RA0LF"],[1052,"1RB0RF1RC---0RD1LC1LD0RE1LF1RE1RA0LF"],[1054,"1RB1RA1RC---0RD1LC1LD0RE1LF1RE1RA0LF"],[1055,"1RB1RB1RC---0RD1LC1LD0RE1LF1RE1RA0LF"],[1057,"1RB1RF1RC---0RD1LC1LD0RE1LF1RE1RA0LF"]])
                assert i in expected and table==expected[i] and kind==f"M{i}"
                ns="BB6.Agent9Raw55RE1E1LF"
                cert[i]=f".proven ({ns}.table .m{i}) ({ns}.never .m{i})"
                modules[i]="Raw55RE1E1LFCounter"
                continue
            if TAG == "RE1E1LB":
                assert (i,kind,table)==(314,"Counter314","1RB---1RC0LF0RD0RA1LD0RE1LB1RE0LE0LF")
                ns = "BB6.Agent9Raw55RE1LB314"
                cert[i] = f".proven {ns}.table {ns}.never"
                modules[i] = "Raw55RE1LB314"
                continue
            if TAG == "Z1LF":
                assert (i,kind,table)==(168,"Counter168","1RB---1RC1LF0RD1LF1LD0RE0LF0RC1LA0LB")
                ns = "BB6.Agent9Raw55Z1LF168"
                cert[i] = f".proven {ns}.table {ns}.never"
                modules[i] = "Raw55Z1LF168Counter"
                continue
            if TAG == "LF1LB":
                assert (i,kind,table) in (
                    (156,"Epoch156","1RB0RF1RC0LB0RD1RA1LD0RE---1LF1LB1RA"),
                    (2266,"Counter2266","1RB0LA1RC1RA0RD0RB1LD0RE1RF1LF1LB---"),
                )
                if kind == "Epoch156":
                    ns, mod = "BB6.Agent9Raw55LF1LB156", "Raw55LF1LB156Epoch"
                else:
                    ns, mod = "BB6.Agent9Raw55LF1LB2266", "Raw55LF1LB2266Counter"
                cert[i] = f".proven {ns}.table {ns}.never"
                modules[i] = mod
                continue
            if TAG == "LF0LE":
                if kind in ("ldle", "ldre", "lfre"):
                    ns, mod, arg = "BB6.Agent9Raw55LF0LE", "Raw55LF0LEThreeSweeps", "."+kind
                elif kind in ("k261", "k266", "k2628"):
                    ns, mod, arg = "BB6.Agent9Raw55LF0LECarry", "Raw55LF0LECarry", "."+kind
                else:
                    assert kind in ("pairFalse", "pairTrue")
                    ns, mod, arg = "BB6.Agent9Raw55LF0LEPairCarry", "Raw55LF0LEPairCarry", str(kind=="pairTrue").lower()
                cert[i] = f".proven ({ns}.table {arg}) ({ns}.never {arg})"
                modules[i] = mod
                continue
            if TAG.startswith("Z") and kind.startswith("k"):
                ns = "BB6.Agent9Raw55ZeroRCRecursion"
                cert[i] = f".proven ({ns}.table .{kind}) ({ns}.never .{kind})"
                modules[i] = "Raw55ZeroRCRecursion"
                continue
            ns="BB6.Agent9"+PREFIX
            if TAG == "RB":
                ns = "BB6Coverage.Agent25Raw55RB"
                if kind.startswith("Triple"):
                    arg = str(kind == "TripleTrue").lower()
                    assert kind in ("TripleTrue", "TripleFalse")
                    name, mod = "Triple", "Raw55RBTriple"
                elif kind.startswith("PairCarry"):
                    assert kind in ("PairCarry175", "PairCarry176", "PairCarry752")
                    arg, name, mod = ".m"+kind[9:], "PairCarry", "Raw55RBPairCarry"
                elif kind.startswith("Carry"):
                    assert kind in ("Carry471", "Carry760", "Carry1292")
                    arg, name, mod = ".m"+kind[5:], "Carry", "Raw55RBCarry"
                else:
                    assert kind in ("M711", "M1021")
                    cert[i] = f".proven {ns}.{kind}.table {ns}.{kind}.never"
                    modules[i] = "Raw55RB"+kind[1:]
                    continue
                cert[i] = f".proven ({ns}.{name}.table {arg}) ({ns}.{name}.never {arg})"
                modules[i] = mod
                continue
            if TAG == "RA":
                ns = "BB6Coverage.Agent25Raw55RA"
                assert kind in ("M276", "M1563", "M1695", "M2331")
                cert[i] = f".proven {ns}.{kind}.table {ns}.{kind}.never"
                modules[i] = {"M276":"Raw55RACounters", "M1563":"Raw55RACounters",
                              "M1695":"Raw55RA1695", "M2331":"Raw55RA2331"}[kind]
                continue
            if kind.startswith("M"):
                cert[i]=f".proven {ns}.{kind}.table {ns}.{kind}.never"
            elif kind in ("Block3False","Block3True"):
                k=str(kind=="Block3True").lower()
                cert[i]=f".proven ({ns}.Block3.table {k}) ({ns}.Block3.never {k})"
            elif kind=="BlockCounter":
                cert[i]=f".proven {ns}.BlockCounter.table {ns}.BlockCounter.never"
            else:
                cert[i]=f".proven ({ns}.table .{kind}) ({ns}.never .{kind})"
            modules[i]=PREFIX+"Counter"
        for key,(table,steps,s) in SPEC["late"].items():
            i=int(key)
            assert rows[i].replace("_","")==table and i not in cert
            assert table.count("---")==1 and table[3*s:3*s+3]=="---"
            cert[i]=f".last {steps} {slot(s)}"
        ngrams = dict(SPEC.get("ngrams", {}))
        if "ngramIndexWidthCount" in SPEC:
            compact = SPEC["ngramIndexWidthCount"]
            assert len({i for i,w,c in compact}) == len(compact)
            keyed = [(i,rows[i].replace("_",""),w,c) for i,w,c in sorted(compact)]
            assert digest("".join(f"{i} {t} {w} {c}\n" for i,t,w,c in keyed).encode()) == SPEC["ngramRowsSha"]
            assert not ngrams
            ngrams = {str(i):(t,w,c) for i,t,w,c in keyed}
        if ngrams:
            compile_cpp(IM/"agent1-ngram/ngram.cpp",work/"ngram")
        for key,(table,width,count) in ngrams.items():
            i=int(key)
            assert rows[i].replace("_","")==table and i not in cert
            run=subprocess.run([str(work/"ngram"),str(width)],input=f"{i} {table}\n",
                               capture_output=True,text=True,check=True)
            line=run.stdout.strip()
            assert line, (i,run.stderr)
            found,proof=line.split(maxsplit=1)
            assert int(found)==i and list(map(int,proof.split()[:2]))==[width,count]
            mod=f"{PREFIX}NGram{i}"
            namespace=NS+f"NGram{i}"
            if (TAG in ("LA","RB1") or TAG.startswith(("LB1C","Z","RD0E","RE1E","X")) or F0 is not None or B1 is not None) and count >= 3000:
                # Large state sets are kernel-checked one state/symbol row at a time.
                data_mod, data_ns = mod+"Data", namespace+"Data"
                data = emit_ngram(str(i),rows[i],proof).split(f"\ntheorem ok{i} :",1)[0]
                opens = "BB6Coverage BB6.Agent1NGram BB6.Agent9Raw55NGramRows"
                emit(data_mod,["Raw55NGramRows"],data,data_ns,opens)
                row_mods = []
                for j in range(12):
                    row_mod = mod+f"Row{j}"
                    row_ns = namespace+f"Row{j}"
                    emit(row_mod,[data_mod],
                         f"theorem checked : rowCheck {data_ns}.p{i} {data_ns}.c{i} {j//2} {str(bool(j%2)).lower()} = true := by decide",
                         row_ns,opens)
                    row_mods.append(row_mod)
                row_proofs = "\n".join(f"    · exact {namespace}Row{j}.checked" for j in range(12))
                body = f"""abbrev p{i} : PartialMachine := {data_ns}.p{i}
abbrev c{i} : Cert := {data_ns}.c{i}
theorem ok{i} : check p{i} c{i} = true := by
  apply check_of_rows
  · decide
  · decide
  · decide
  · intro q a
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a
{row_proofs}
theorem never{i} (m : Machine) (hm : compatible p{i} m) : NeverHalts m := never p{i} c{i} ok{i} m hm
#print axioms never{i}
"""
                emit(mod,[data_mod,*row_mods],body,namespace,opens)
            else:
                emit(mod,["NGramCertificate"],emit_ngram(str(i),rows[i],proof),
                     namespace,"BB6Coverage BB6.Agent1NGram")
            cert[i]=f".proven {namespace}.p{i} {namespace}.never{i}"
            modules[i]=mod
        for key,(table,e,k,r,b) in SPEC.get("lateCycles",{}).items():
            i=int(key)
            assert rows[i].replace("_","")==table and i not in cert
            cert[i]=f".cycle {e} {k} {str(bool(r)).lower()} ({b})"
        if SPEC.get("bidfa"):
            from emit_rungram import emit as emit_bidfa, emit_sharded as emit_bidfa_sharded
            bidfa_spec = work/"bidfa_spec.json"
            bidfa_spec.write_text(json.dumps(SPEC))
            replay = subprocess.run(
                ["node",str(IM/"agent25-raw55/replay_bidfa.js"),str(bidfa_spec)],
                capture_output=True,text=True,check=True)
            seen_bidfa = set()
            for line in replay.stdout.splitlines():
                i,table,dl,dr,expected = json.loads(line)
                assert rows[i].replace("_","")==table and i not in cert
                assert SPEC["bidfa"][str(i)][0]==table and SPEC.get("bidfaQuotient",{}).get(str(i),SPEC["bidfa"][str(i)][2])==expected
                mod = f"{PREFIX}BiDFA{i}"
                ns = NS+f"BiDFA{i}"
                if TAG == "RB" and i in (158,160):
                    emit_bidfa_sharded(i,table,dl,dr,expected,PREFIX,NS,emit)
                elif (TAG in ("LA11LF","LA11RA","LA11RF","LF0RA","LF1RA","LF1RE","LF0LE","LF0LA","LF0LB","LF1LA","LF1LB") or TAG.startswith(("LB1C","OLF","RD0E","RE1E","X"))) and expected[0]>=1000:
                    emit_bidfa_sharded(i,table,dl,dr,expected,PREFIX,NS,emit,sparse=True)
                else:
                    emit(mod,["FastBiDFA"],emit_bidfa(i,table,dl,dr,expected),ns,
                         "BB6Coverage BB6Coverage.Agent31Pump BB6.Agent1NGram BB6.Agent32FastBiDFA")
                cert[i] = f".proven {ns}.M{i}.table {ns}.M{i}.never"
                modules[i] = mod
                seen_bidfa.add(str(i))
            assert seen_bidfa==set(SPEC["bidfa"])
        if TAG == "LA11LF":
            # Exact final open in the frozen B1=1LF partition. Bind the
            # standalone source theorem to the receiving audit literal.
            i = 11
            expected = "1RB0LE_1RC1LF_0RD0RC_1LD0RE_0LB1LA_---0LA"
            assert rows[i].replace("_","") == expected.replace("_","")
            assert i not in cert
            ns = "BB6.Agent9Raw55LA11LF"
            cert[i] = f".proven {ns}.table {ns}.never"
            modules[i] = "Raw55LA11LFSweep"
        assert set(cert)==set(range(len(rows)))
        stats=Counter()
        sizes={}
        # Exact long last-hole runs must not be reduced inside a monolithic
        # prefixCheck. Preserve the audit tree and split only their ancestors.
        long_lasts = {int(key): (steps, s) for key, (_, steps, s)
                      in SPEC["late"].items() if (TAG in ("LB","RB1") or TAG.startswith(("LB1C","RD0E","RE1E","X")) or F0 is not None or B1 is not None) and steps >= 10000}
        long_nodes = set()
        def inspect(t):
            tag=t[0];stats[tag]+=1
            n=1+sum(inspect(k) for k in t[3]) if tag=="split" else 1
            if ((tag == "open" and index[t[1]] in (set(long_lasts)|set(special_lasts))) or
                (tag == "split" and any(id(k) in long_nodes for k in t[3]))):
                long_nodes.add(id(t))
            sizes[id(t)]=n
            return n
        inspect(tree)
        assert stats==Counter(SPEC["counts"])
        used=set()
        def render(t):
            tag,*v=t
            if tag=="cycle":
                e,k,r,b=v;return f".cycle {e} {k} {str(bool(r)).lower()} ({b})"
            if tag=="last":
                n,s=v;return f".last {n} {slot(s)}"
            if tag=="open":
                i=index[v[0]];assert i not in used;used.add(i)
                return cert[i]
            assert tag=="split"
            n,s,kids=v;assert len(kids)==24
            return f".split {n} {slot(s)} (byMove [\n"+",\n".join(map(render,kids))+"])"
        def deps(t):
            if t[0]=="open":
                i = index[t[1]]
                if i in special_lasts:
                    return {modules[i]}
                if i in long_lasts:
                    return {"Raw55IndexedLongQuery"} if long_lasts[i][0] >= 30000 else {"Raw55LongQuery"}
                return {modules[i]} if i in modules else set()
            if t[0]=="split":
                return set().union(*(deps(k) for k in t[3]))
            return set()
        parent_expr = f"refine BB6.Agent25Raw55Cut.parent (4,true) (some {move(SPEC['move'])})"
        nohalt_expr = "weightedTNFNoAssignedHalt_refine _ _ _ BB6.Agent25Raw55Cut.parent_nohalt"
        if C1 is not None:
            parent_expr = f"refine ({parent_expr}) (2,true) (some {move(C1)})"
            nohalt_expr = f"weightedTNFNoAssignedHalt_refine _ _ _ ({nohalt_expr})"
        if F0 is not None:
            parent_expr = f"refine ({parent_expr}) (5,false) (some {move(F0)})"
            nohalt_expr = f"weightedTNFNoAssignedHalt_refine _ _ _ ({nohalt_expr})"
        if B1 is not None:
            parent_expr = f"refine ({parent_expr}) (1,true) (some {move(B1)})"
            nohalt_expr = f"weightedTNFNoAssignedHalt_refine _ _ _ ({nohalt_expr})"
        if E0 is not None:
            parent_expr = f"refine ({parent_expr}) (4,false) (some {move(E0)})"
            nohalt_expr = f"weightedTNFNoAssignedHalt_refine _ _ _ ({nohalt_expr})"
        if EXTRA_SLOT is not None:
            parent_expr = f"refine ({parent_expr}) {slot(EXTRA_SLOT)} (some {move(EXTRA_MOVE)})"
            nohalt_expr = f"weightedTNFNoAssignedHalt_refine _ _ _ ({nohalt_expr})"
        emit(PREFIX+"Base",["Raw55Progress"],f"""
abbrev {PARENT} : PartialMachine :=
  {parent_expr}
theorem {PARENT}_root : {PARENT} initialSlot = some (some ⟨true,true,1⟩) := by decide
theorem {PARENT}_nohalt : weightedTNFNoAssignedHalt {PARENT} :=
  {nohalt_expr}
theorem split_checked (p : PartialMachine) (n : Nat) (s : Slot) (kids : Move → Audit)
    (hq : zipQueryOK {B} p n s = true)
    (hk : ∀ mv, zipCheck {B} (refine p s (some mv)) (kids mv) = true) :
    zipCheck {B} p (.split n s kids) = true := by
  change (zipQueryOK {B} p n s && allMoves (fun mv => zipCheck {B} (refine p s (some mv)) (kids mv))) = true
  simp only [Bool.and_eq_true]
  exact ⟨hq, allMoves_of _ hk⟩
""")
        def combine(p,name,n,s,names):
            cases="\n".join(f"  · exact c_{names[12*w+6*r+q]}" for q,w,r in product(range(6),range(2),range(2)))
            return f"""
def k_{name} : Move → Audit := byMove [{','.join('t_'+x for x in names)}]
def t_{name} : Audit := .split {n} {slot(s)} k_{name}
theorem q_{name} : zipQueryOK {B} {p} {n} {slot(s)} = true := by decide
theorem kcheck_{name} (mv : Move) : zipCheck {B} (refine {p} {slot(s)} (some mv)) (k_{name} mv) = true := by
  rcases mv with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
{cases}
theorem c_{name} : zipCheck {B} {p} t_{name} = true :=
  split_checked {p} {n} {slot(s)} k_{name} q_{name} kcheck_{name}
"""
        def local(t,p,name):
            if t[0]=="open" and index[t[1]] in special_lasts:
                i=index[t[1]];assert i not in used;used.add(i)
                return f"def t_{name} : Audit := {cert[i]}\ntheorem c_{name} : zipCheck {B} {p} t_{name} = true := {special_lasts[i]} {p} (by decide)\n"
            if t[0] == "open" and index[t[1]] in long_lasts:
                i = index[t[1]]
                steps, s = long_lasts[i]
                assert i not in used
                used.add(i)
                return emit_long_last(p, name, rows[i], steps, s, B, slot(s), cert[i])
            if sizes[id(t)]<=CHUNK and id(t) not in long_nodes:
                return f"""def t_{name} : Audit := {render(t)}
theorem c_{name} : zipCheck {B} {p} t_{name} = true := by
  rw [← BB6.Agent48PrefixAudit.prefixCheck_eq]
  decide
"""
            assert t[0]=="split"
            _,n,s,kids=t;out=[];names=[]
            for i,k in enumerate(kids):
                a=f"{name}_{i:02}";names.append(a)
                out.append(f"abbrev p_{a} := refine {p} {slot(s)} (some {move(MOVES[i])})\n")
                out.append(local(k,f"p_{a}",a))
            out.append(combine(p,name,n,s,names))
            return "".join(out)
        def shard(t,p,name):
            mod=f"{PREFIX}Shard_{name}"
            if sizes[id(t)]<=SHARD:
                emit(mod,[PREFIX+"Base",*sorted(deps(t))],
                     f"abbrev p_{name} := {p}\n"+local(t,f"p_{name}",name))
                return mod
            assert t[0]=="split"
            _,n,s,kids=t;names=[];imports=[]
            for i,k in enumerate(kids):
                a=f"{name}_{i:02}";names.append(a)
                imports.append(shard(k,f"(refine {p} {slot(s)} (some {move(MOVES[i])}))",a))
            emit(mod,imports,f"abbrev p_{name} := {p}\n"+combine(f"p_{name}",name,n,s,names))
            return mod
        mod=shard(tree,PARENT,"root")
        assert used==set(range(len(rows)))
        emit(PREFIX+"Data",[mod],f"""
noncomputable def branchCertificate : WeightedTNFCertificate {B} {PARENT} 6 :=
  certifiedZip {B} {PARENT} t_root {PARENT}_root {PARENT}_nohalt c_root
theorem all_branch : ∀ m, compatible {PARENT} m → WeightedBound {B} m :=
  branchCertificate.sound
#print axioms all_branch
""")
        print(PREFIX,stats,"complete candidate audit; bound",B,flush=True)

if __name__=="__main__":
    generate()
