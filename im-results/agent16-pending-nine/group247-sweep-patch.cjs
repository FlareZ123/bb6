// Append clock-state proofs derived from the pinned original source.
// Usage: node group247-sweep-patch.cjs /path/to/original.lean
// The original source is never rewritten except for adding proof declarations
// inside its namespace. Copyright (c) 2026 Google LLC; Apache 2.0 upstream.
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const assert = require("node:assert/strict");
const original = process.argv[2];
const data = fs.readFileSync(original);
assert.equal(crypto.createHash("sha1").update("blob " + data.length + "\0").update(data).digest("hex"), "dceccfcc00bf039d5c4f21750b71a0748e8de721");
const source = data.toString("utf8");
function extract(name) {
  const start = source.indexOf("private theorem " + name + " ");
  assert(start >= 0, name);
  const end = source.indexOf("\nprivate ", start+1);
  assert(end >= 0, "end " + name);
  return source.slice(start, end).trimEnd();
}
function replaceOne(s, a, b) {
  const i = s.indexOf(a);
  assert(i >= 0 && s.indexOf(a, i+1) < 0, "nonunique: " + a);
  return s.slice(0,i) + b + s.slice(i+a.length);
}
const helper = fs.readFileSync(path.join(__dirname,"Group247SweepCore.lean"),"utf8");
let t = extract("tower_step");
t = replaceOne(t,"private theorem tower_step (spec","private theorem clockTowerStep {h : Nat} (spec");
t = replaceOne(t,"(hreach : ReachState spec.w0 e cq cvars lbs) :\n    ReachState w0Next (e - 1) cqNext cvarsNext lbsNext :=",
  "(hreach : ClockState h spec.w0 e cq cvars lbs)\n    (hweight : clockWeights spec.expectedJ ≤ 16262)\n    (hshift : shifts.all (fun p => decide (p.1 ≤ 3)) = true) (hh : 3 ≤ h) :\n    ClockState (h+2) w0Next (e - 1) cqNext cvarsNext lbsNext :=");
t = replaceOne(t,"rcases hreach with ⟨q, vars, hre, hq1000, hqcq, hlen_vc, hlen_lc, hvars_ok⟩","rcases hreach with ⟨q, vars, n, hre, hq1000, hqcq, hlen_vc, hlen_lc, hvars_ok, hqcap, hvcap, hncap⟩");
t = replaceOne(t,"have hreach_K : ReachesStar tm (init [])\n              (recCfg (UU 0 (List.replicate K .b ++ .a :: (R11_Img q ++ den vars spec.im) ++\n                  [.a]))) :=\n            run_reach _ (K + 1) _ hre hend",
  "have hreach_K : runSim (n+(K+1)) U0 =\n              .next (UU 0 (List.replicate K .b ++ .a :: (R11_Img q ++ den vars spec.im) ++ [.a])) :=\n            (runSim_add n (K+1) U0 _ hre).trans hend\n          have hJcap : J ≤ 16262*(tower h+1) := by\n            apply clockJ_bound vars ts hvcap\n            rw [hts_eq]\n            exact hweight\n          have hnextCap := tower_transition hh hJcap hqcap hncap hKform");
t = replaceOne(t,"change ReachesStar tm (init [])\n              (recCfg (UU 0 (R11_C0 q' ++ L2.b :: den (q :: vars) lhs))) at hreach_K",
  "change runSim (n+(K+1)) U0 =\n              .next (UU 0 (R11_C0 q' ++ L2.b :: den (q :: vars) lhs)) at hreach_K");
t = replaceOne(t,"refine ⟨q', varsNext, hreach_K, hq'_ge, hq'_mod, ?_, ?_, ?_⟩","refine ⟨q', varsNext, n+(K+1), hreach_K, hq'_ge, hq'_mod, ?_, ?_, ?_, ?_, ?_, hnextCap⟩");
t += "\n          · have hKcap : K ≤ tower (h+2) := by omega\n            exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.div_le_self _ _) hKcap)\n          · intro i\n            cases i with\n            | zero =>\n              simp only [varsNext, getAt]\n              exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hqcap (tower_mono (by omega)))\n            | succ i =>\n              simp only [varsNext, getAt]\n              exact clockZip hh vars shifts hvcap hshift i\n";
let halt = extract("tower_halt");
halt = replaceOne(halt,"private theorem tower_halt (spec","private theorem clockTowerHalt {h : Nat} (spec");
halt = replaceOne(halt,"(hreach : ReachState spec.w0 e cq cvars lbs) :\n    IsHalt tm :=",
  "(hreach : ClockState h spec.w0 e cq cvars lbs)\n    (hweight : clockWeights spec.expectedJ ≤ 16262) (hh : 3 ≤ h) :\n    ∃ n : Nat, n ≤ tower (h+2) ∧ runSim n U0 = .halt :=");
halt = replaceOne(halt,"rcases hreach with ⟨q, vars, hre, _⟩","rcases hreach with ⟨q, vars, n, hre, hq1000, _, _, _, _, hqcap, hvcap, hncap⟩");
halt = replaceOne(halt,"exact run_halts _ (K + 1) hre\n                (level_halt q J (den vars spec.w0) (den vars w3) (den vars w1) (den vars w') h3 hj\n                hz)",
  "have hts_eq := termsBeq_eq hts\n            have hJcap : J ≤ 16262*(tower h+1) := by\n              apply clockJ_bound vars ts hvcap\n              rw [hts_eq]\n              exact hweight\n            obtain ⟨q0,hq0⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ q)\n            have hKform : 3*K+2 = (3*J+11)*4^(q+1) := by\n              have heq := kform q0 J\n              rw [show q0+2=(q0+1)+1 by omega,← hq0] at heq\n              exact heq\n            refine ⟨n+(K+1), tower_transition hh hJcap hqcap hncap hKform, ?_⟩\n            exact (runSim_add n (K+1) U0 _ hre).trans\n              (level_halt q J (den vars spec.w0) (den vars w3) (den vars w1) (den vars w') h3 hj hz)");
let init = extract("reach2_init");
init = replaceOne(init,"private theorem reach2_init : ReachState","private theorem clockReach2_init : ClockState 4");
init = replaceOne(init,"have hre2 :\n      ReachesStar tm (init [])\n      (recCfg (UU 0 (List.replicate K2 .b ++ .a :: (R11_Img 42 ++ I_1) ++ [.a]))) :=\n    run_reach U_B518 (K2 + 1) _ reach_B518 hend",
  "have hpref : runSim 555 U0 = .next U_B518 :=\n    (runSim_add 36 519 U0 U_A6 run_A6).trans run_B518\n  have hre2 : runSim (555+(K2+1)) U0 =\n      .next (UU 0 (List.replicate K2 .b ++ .a :: (R11_Img 42 ++ I_1) ++ [.a])) :=\n    (runSim_add 555 (K2+1) U0 U_B518 hpref).trans hend");
init = replaceOne(init,"exact ⟨K2 / 12 - 1, [], hre2, hq2ge, hq2mod, rfl, rfl, fun i hi => by simp at hi⟩",
  "have hsmall : 14*4^43+556 ≤ 2^128 := by decide +kernel\n  have hcap4 : 2^128 ≤ tower 4 := by\n    change 2^128 ≤ 2^tower 3\n    exact Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide : 128 ≤ 65536) (tower_ge_65536 (by decide : 3 ≤ 3)))\n  have hncap : 555+(K2+1) ≤ tower 4 :=\n    Nat.le_trans (by omega : 555+(K2+1) ≤ 2^128) hcap4\n  have hqcap : K2/12-1 ≤ tower 4 :=\n    Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.div_le_self _ _) (by omega))\n  exact ⟨K2/12-1, [], 555+(K2+1), hre2, hq2ge, hq2mod, rfl, rfl,\n    fun i hi => by simp at hi, hqcap, fun i => by simp [getAt], hncap⟩");
let reach = extract("reach2");
reach = replaceOne(reach,"private theorem reach2 : ReachState","private theorem clockReach2 : ClockState 4").replace("exact reach2_init","exact clockReach2_init");
const all = [helper,t,halt,init,reach];
for (let i=3; i<=25; i++) {
  let p=extract("reach"+i);
  p=replaceOne(p,"private theorem reach"+i+" : ReachState","private theorem clockReach"+i+" : ClockState "+(2*i));
  p=replaceOne(p,"  tower_step ","  clockTowerStep ");
  p=replaceOne(p," reach"+(i-1)," clockReach"+(i-1)+" (by decide +kernel) (by decide +kernel) (by decide)");
  all.push(p);
}
all.push("private theorem clockHaltSweeps : ∃ n : Nat, n ≤ tower 52 ∧ runSim n U0 = .halt :=\n  clockTowerHalt lev25Spec 1 2 cvars25 lbs25 lev25_ok rfl clockReach25 (by decide +kernel) (by decide)\n\n#print axioms clockHaltSweeps\n");
const marker = "\nend BusyBeaver.M_1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_HHH0LA";
const arith=fs.readFileSync(path.join(__dirname,"Group247Envelope.lean"),"utf8").replace(/^import Lean\n/,"");
const patched = replaceOne(source,"\nnamespace BusyBeaver.M_1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_HHH0LA","\n@[expose] public section\n"+arith+"\nend\n\nnamespace BusyBeaver.M_1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_HHH0LA");
fs.writeFileSync(original,replaceOne(patched,marker,"\n\n"+all.join("\n\n")+marker));
console.log("Appended exact-source sweep clock strengthening.");
