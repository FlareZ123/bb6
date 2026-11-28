import json
from pathlib import Path
from emit_bank import zlit,phase,codes
rows=Path('remaining187.txt').read_text().splitlines()
out=Path('macro');out.mkdir(exist_ok=True)
common='''import Raw54SymbolicBank
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false
namespace BB6.Agent8Raw54.Returns
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6Coverage.SymbolicSweep BB6.Agent13BlankDelay

theorem never_of_return (p : PartialMachine) (I : Z0 → Prop) (entry : Nat) (z : Z0)
    (first : run0 p entry ⟨0,[],[]⟩ = some z) (hz : I z)
    (loop : ∀ x, I x → ∃ n y, 0 < n ∧ run0 p n x = some y ∧ I y)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ k : Nat, ∃ t x, k ≤ t ∧ run0 p t ⟨0,[],[]⟩ = some x ∧ I x := by
    intro k
    induction k with
    | zero => exact ⟨entry,z,by omega,first,hz⟩
    | succ k ih =>
      obtain ⟨t,x,ht,hr,hI⟩ := ih
      obtain ⟨n,y,hn,hy,hIy⟩ := loop x hI
      exact ⟨t+n,y,by omega,join0 hr hy,hIy⟩
  intro n
  obtain ⟨t,x,ht,hr,_⟩ := arbitrary n
  have hz : (zrun p t start).map project = some x := (run_project p t start).trans hr
  cases h : zrun p t start with
  | none => simp [h] at hz
  | some y =>
    have H := zrun_sound p m hm t start y h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

theorem rep_add (P : List Bool) (n m : Nat) : rep P (n+m) = rep P n ++ rep P m := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [show n+1+m=n+m+1 by omega,rep,ih]; simp [rep,List.append_assoc]

theorem rep_single (b : Bool) (n : Nat) : rep [b] n = List.replicate n b := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rep,ih,List.replicate_succ]

theorem rep_replicate (b : Bool) (d k : Nat) : rep (List.replicate d b) k = List.replicate (d*k) b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep,ih,List.replicate_append_replicate]; congr 1; rw [Nat.mul_succ]; omega

theorem rep_mul (P : List Bool) (d k : Nat) : rep (rep P d) k = rep P (d*k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep,ih,← rep_add,Nat.mul_succ,Nat.add_comm (d*k) d]

#print axioms never_of_return
end BB6.Agent8Raw54.Returns
'''
(out/'Raw54Returns.lean').write_text(common)

def macro_code(id,recs):
    ns=f'BB6.Agent8Raw54.Returns.Case{id}'
    s='import Raw54Returns\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option autoImplicit false\nnamespace '+ns+'\nopen BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.SymbolicSweep BB6.Agent13BlankDelay BB6.Agent8Raw54.Returns\n'
    s+=f'def codes : List Nat := {codes(rows[id])}\nabbrev p := BB6Coverage.SymbolicSweep.Bank.decode codes\n'
    for r in recs:
        n=r.get('name','m'+str(r.get('c')))
        s+=f'def {n}Src : SCfg := {zlit(r["initial"])}\ndef {n}Dst : SCfg := {zlit(r["goal"])}\ndef {n}Phases : List Phase := [\n  '+',\n  '.join(phase(f) for f in r['phases'])+'\n]\n'
        s+=f'theorem {n}Checked : phasesRun p {n}Src {n}Phases = some {n}Dst := by decide +kernel\n'
        s+=f'theorem {n}Run (k : Nat) (L R : List Bool) : run0 p ({r["base"]}+{r["slope"]}*k) (eval k L R {n}Src) = some (eval k L R {n}Dst) := by\n  have h := phasesSound p k L R {n}Phases {n}Src {n}Dst {n}Checked\n  have hc : phasesCost k {n}Phases = {r["base"]}+{r["slope"]}*k := by simp only [{n}Phases,phasesCost,Phase.cost]; omega\n  rw [hc] at h\n  exact h\n'
    return s
quad=list(map(json.loads,Path('quad.jsonl').read_text().splitlines()))
nested=list(map(json.loads,Path('nested.jsonl').read_text().splitlines()))
for id in [56,126,177,178,180,181]:
    source=macro_code(id,[r for r in quad+nested if r['id']==({178:177,181:180}.get(id,id))])
    (out/f'Raw54Return{id}Macros.lean').write_text(source+f'end BB6.Agent8Raw54.Returns.Case{id}\n')
