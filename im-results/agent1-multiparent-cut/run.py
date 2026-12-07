#!/usr/bin/env python3
"""Reproduce a parameterized first-hole cut for retained Raw15, Raw19, Raw21, Raw26, Raw134Rf, and Raw46 sibling parents."""
from __future__ import annotations
import importlib.util
import json
import os
import subprocess
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
CONFIG = json.loads((HERE / "parents.json").read_text())

def generate_certified_sources(cfg, out):
    if cfg.get("raw134_extended_blocks"):
        subprocess.run([sys.executable, str(HERE/"generate_raw134_extended_blocks.py"), str(out/"generated"), cfg["raw134_extended_blocks"]], check=True)
    if cfg.get("raw134_primitive_late"):
        subprocess.run([sys.executable, str(HERE/"generate_raw134_primitive_late.py"), str(out/"generated"), cfg["raw134_primitive_late"]], check=True)
    if cfg.get("raw134_ld_blocks"):
        subprocess.run([sys.executable, str(HERE/"generate_raw134_ld_blocks.py"), str(out/"generated")], check=True)
    for target in cfg.get("certified", []):
        if target.get("list_far"):
            subprocess.run([sys.executable, str(HERE/"emit_list_far.py"),
                str(out/"generated"), target["module"], target["table"],
                str(cfg.get("bound", 1000))], check=True)
    if cfg.get("raw133_one_rf_macro"):
        subprocess.run([sys.executable, str(HERE/"generate_raw133_one_rf_macro.py"), str(out/"generated")], check=True)
    if cfg.get("generate_e0re1rf_runblock"):
        subprocess.run([sys.executable, str(HERE.parent/"agent17-raw133-e0re"/"generate_1rf.py"), str(out/"generated")], check=True)
    if cfg.get("generate_runblock"):
        subprocess.run([sys.executable, str(HERE/"generate_runblock.py"), str(out/"generated")], check=True)
    for target in cfg.get("certified", []):
        if target.get("kind") == "drift":
            subprocess.run([sys.executable, str(HERE/"emit_raw17_drift.py"), str(out/"generated")],check=True)
    certified = [target for target in cfg.get("certified", []) if target.get("kind") not in ("static","drift")]
    if not certified:
        return
    generator = HERE.parent / "agent13-block-far" / "generate_multi.py"
    spec = importlib.util.spec_from_file_location("bb6_generate_multi", generator)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load BlockFAR generator: {generator}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    # Width four uses the generated independent primitive semantics and
    # the width-specific source bridge. Generate the specialization only
    # for parents which need it; do not alter existing width-two/three files.
    if any(target.get("width",3)==4 for target in certified):
        subprocess.run([sys.executable,str(generator.parent/"specialize.py"),"4"],check=True)
        if any(target.get("width",3)==4 and target["flip"] for target in certified):
            mirror = HERE.parent/"agent5-q0-held-blockfar"/"MirrorTransport.lean"
            generated = out/"generated"
            generated.mkdir(exist_ok=True)
            (generated/"MirrorTransport4.lean").write_text(
                mirror.read_text().replace("import BlockMacro\n","import BlockMacro4\n")
                                  .replace("BB6BlockFAR","BB6BlockFAR4"))
    for target in certified:
        target_out = out / ("q0-" + target["module"].lower())
        target_out.mkdir(parents=True, exist_ok=True)
        module.generate(
            target["table"], target_out, width=target.get("width",3),
            cap=target.get("cap",2), mod=target.get("mod",4),
            runs=target["runs"], flip=target["flip"], name=target["module"],
            minimize_left=False, sparse=False, left_mode=target.get("left_mode","runs")
        )
        if target.get("auto_bridge"):
            assert target.get("width",3) in (2,3,4)
            width = target.get("width",3)
            ns = "BB6BlockFAR" + ("" if width==3 else str(width))
            bridge = "BlockFARBridge4" if width==4 else "BlockFARBridge"
            bridge_ns = "BB6BlockFAR4" if width==4 else "BB6BlockFAR"
            mirror_module = "MirrorTransport4" if width==4 else "MirrorTransport"
            mod = target["module"]
            generated = out/"generated"
            generated.mkdir(exist_ok=True)
            imports = f"import {mirror_module}\n" if target["flip"] else ""
            machine = f"{ns}.{mod}.machine"
            never = f"{ns}.{mod}.never"
            transport = ""
            if target["flip"]:
                transport = (
                    f"def originalMachine : {bridge_ns}.Table := {bridge_ns}.mirrorTable {machine}\n"
                    f"theorem neverOriginal : ∀ n, ∃ c, {bridge_ns}.run originalMachine n {bridge_ns}.primBlank = some c := by\n"
                    f"  apply {bridge_ns}.never_of_mirror originalMachine\n"
                    f"  intro n\n  simpa [originalMachine, {bridge_ns}.mirrorTable_involutive] using {never} n\n")
                machine, never = "originalMachine", "neverOriginal"
            (generated/(target["import_module"]+".lean")).write_text(
                f"import {bridge}\nimport {mod}Proof\nimport WeightedTNF\n{imports}"
                f"namespace BB6Generated.{mod}\nopen BB6Coverage BB6.Agent13BlankDelay\n{transport}"
                f"def sourceTable : PartialMachine := {bridge_ns}.partialTable {machine}\n"
                f"theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=\n"
                f"  weighted_never 1000 m ({bridge_ns}.transfer_never _ m hm {never})\n"
                f"#print axioms safe\nend BB6Generated.{mod}\n")

def main():
    discovery_only = len(sys.argv) == 4 and sys.argv[3] == "--discovery-only"
    if (len(sys.argv) != 3 and not discovery_only) or sys.argv[1] not in CONFIG:
        raise SystemExit("usage: run.py raw15|raw17|raw17_0lc|raw17_0lc_0rd|raw17_0lc_0rd_0rd|raw17_0lc_0rd_0re|raw17_0lc_0rd_0rd_0re|raw17_0lc_0rd_0rd_0re_0rf|raw17_0lc_0rd_0rd_0re_0rf_1le|raw17_0lc_0rd_0rd_0le|raw17_0lc_0rd_0rd_0le_0rf|raw17_0lc_0rd_0rd_0le_0rf_1le|raw19|raw19_0la|raw19_0lb|raw46_0le|raw46_0re|raw46_1ra|raw21|raw26|raw133|raw134rf OUTPUT_DIR")
    name, out = sys.argv[1], Path(sys.argv[2]).resolve()
    cfg = CONFIG[name]
    out.mkdir(parents=True,exist_ok=True)
    targets_file = out / "targets.txt"
    cycles_file = out / "external-cycles.txt"
    compact = cfg["table"].replace("_", "")
    cycle_lines = []
    for cycle in cfg.get("external_cycles", []):
        slot = cfg["query_slot"]
        child = compact[:3*slot] + cycle["move"] + compact[3*slot+3:]
        cycle_lines.append(
            f"{child} {cycle['entry']} {cycle['period']} {int(cycle['right'])} {cycle['boundary']}\n"
        )
    cycles_file.write_text("".join(cycle_lines))
    binary = out / "discover"
    side = HERE.parent / "agent32-linear-side-cycle"
    subprocess.run(["g++","-std=c++17","-O3","-I",str(side),
        str(HERE/"discover.cpp"),"-o",str(binary)],check=True)
    prefix = out / "root"

    def run_discover():
        env = dict(os.environ)
        if cfg.get("native_late_state"):
            env["BB6_LATE_STATE"] = "1"
        if cfg.get("scan_depth_boundary"):
            env["BB6_SCAN_DEPTH_BOUNDARY"] = "1"
        subprocess.run([str(binary),cfg["table"],str(cfg["cut"]),str(cfg["limit"]),
            str(cfg["depth"]),str(targets_file),str(cycles_file),str(prefix)],check=True,env=env)

    auto = cfg.get("auto_certify_open")
    if auto:
        targets_file.write_text("")
        run_discover()
        subprocess.run([
            sys.executable, str(HERE/"generate_raw19_leaf_targets.py"),
            str(prefix)+".open", str(out), auto["branch"],
            str(auto["max_certified"]), str(auto["max_attempts"]),
            str(auto.get("node_budget", 10000))
        ],check=True)
        targets = json.loads((out/"targets.json").read_text())
        targets_file.write_text("".join(t["table"] + "\n" for t in targets))
        if targets:
            run_discover()
    else:
        if not discovery_only:
            generate_certified_sources(cfg, out)
        targets_file.write_text("".join(t["table"] + "\n" for t in cfg.get("certified", [])))
        run_discover()
        if cfg.get("auto_late_state_far"):
            subprocess.run([sys.executable, str(HERE/"generate_late_state_far.py"),
                str(prefix)+".open", str(out), name, str(cfg["limit"]), str(cfg.get("bound", 1000)),
                ",".join(mode for flag,mode in (("extra_far_block_rle","block-rle"),
                    ("extra_far_phase_rle","phase-rle"),
                    ("extra_far_context_quotient","context-quotient")) if cfg.get(flag) and not (discovery_only and flag == "extra_far_context_quotient"))], check=True)
            if discovery_only:
                return
            generated_targets = json.loads((out/"late_targets.json").read_text())
            targets = cfg.get("certified", []) + generated_targets
            (out/"targets.json").write_text(json.dumps(targets,indent=2)+"\n")
            targets_file.write_text("".join(t["table"] + "\n" for t in targets))
            if generated_targets:
                run_discover()

    subprocess.run([sys.executable,str(HERE/"emit.py"),name,str(prefix)+".tsv",
        str(out/"generated")],check=True)
    diagnostics_file = Path(str(prefix) + ".diagnostics.tsv")
    reason_counts = {}
    if diagnostics_file.exists():
        for line in diagnostics_file.read_text().splitlines()[1:]:
            if not line:
                continue
            reason = line.split("\t", 1)[0]
            reason_counts[reason] = reason_counts.get(reason, 0) + 1
    (out/"run.json").write_text(json.dumps({
        "parent":name,"configuration":cfg,"targets_file":str(targets_file),
        "cycles_file":str(cycles_file),"tsv":str(prefix)+".tsv","open":str(prefix)+".open",
        "diagnostics":str(diagnostics_file),"diagnostic_reason_counts":reason_counts,
        "leaf_generator_summary":json.loads((out/"leaf_generator_summary.json").read_text())
            if (out/"leaf_generator_summary.json").exists() else None
    },indent=2)+"\n")
if __name__ == "__main__":
    main()
