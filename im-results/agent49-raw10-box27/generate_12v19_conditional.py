"""Conditional 12/19 certificate. The final two cylinders are explicit hypotheses."""
from pathlib import Path
import re,sys
import generate_orbit_child as orbit
import dynamic_sweep_bank as dynamic
import generate_12v19_counters as counters
from lengthmod_far import search as modular_far
from compact_join import compact
OPEN=[
(8,20,11,22,13,13,12,19,4,17,6,-1),
(8,24,11,4,13,13,12,19,6,9,14,-1)]
PREFIX='Box27Orbit12V19'
MODULE=PREFIX+'Bank'
NS='BB6.Agent49.'+MODULE

def rowdef(name,row):
    return counters.pdef(row).replace('def p :',f'def {name} :',1)

def conditional_bank(prefix,proofs,out):
    out=Path(out)
    counters.generate(out/'Box27D12V19Counters.lean')
    dynamic_write(prefix,proofs,out)
    p=out/(MODULE+'.lean')
    s='import Box27D12V19Counters\n'+p.read_text()
    i=s.index('def bank (B : Nat)')
    j=s.index('def known (B : Nat)')
    header=s[:i]
    synth=s[i:j].replace('def bank (B : Nat) : Array (Certified B) := BB6.Agent49.Box27ReturnBank.bank B ++ #[','def synthBank (B : Nat) : Array (Certified B) := #[')
    entries=[]
    for name,n in [('R',5),('Q',4)]:
        for k in range(n):
            ns=f'BB6.Agent49.Box27D12V19Counters.{name}{k}'
            entries.append(f'fromNever B {ns}.p {ns}.never')
    fixed='def fixedBank (B : Nat) : Array (Certified B) := BB6.Agent49.Box27ReturnBank.bank B ++ #[\n  '+',\n  '.join(entries)+'\n]\n'
    rest='''
def H0 (B : Nat) : Prop := BB6.Agent49.Box27Slice.Good B p0
def H1 (B : Nat) : Prop := BB6.Agent49.Box27Slice.Good B p1
def bank (B : Nat) (h0 : H0 B) (h1 : H1 B) : Array (Certified B) :=
  fixedBank B ++ #[⟨p0,h0⟩,⟨p1,h1⟩] ++ synthBank B
def known (B : Nat) : Array PartialMachine :=
  tables B (fixedBank B) ++ #[p0,p1] ++ tables B (synthBank B)
theorem knownGood (B : Nat) (h0 : H0 B) (h1 : H1 B) (i : Nat) (q : PartialMachine)
    (h : (known B)[i]? = some q) : BB6.Agent49.Box27Slice.Good B q := by
  have he : known B = tables B (bank B h0 h1) := by
    simp only [known,bank,tables,Array.map_append]
    have hmap : (#[⟨p0,h0⟩,⟨p1,h1⟩] : Array (Certified B)).map (·.p) = #[p0,p1] := by simp [Array.map]
    rw [hmap]
  rw [he] at h
  exact tables_good B (bank B h0 h1) i q h
#print axioms knownGood
end BB6.Agent49.Box27Orbit12V19Bank
'''
    p.write_text(header+rowdef('p0',OPEN[0])+rowdef('p1',OPEN[1])+fixed+synth+rest)

def rescue(row):
    w,c=old_rescue(row)
    if w[0]!='timeout':return w,c
    name,c=modular_far(row,orbit.learn)
    return (('far',name),c) if c is not None else (w,None)

def conditionalize(out,B):
    p=out/(PREFIX+'Core.lean')
    s=p.read_text()
    s=s.replace('theorem knownGood (i : Nat)',f'def H0 : Prop := {NS}.H0 {B}\ndef H1 : Prop := {NS}.H1 {B}\ntheorem knownGood (h0 : H0) (h1 : H1) (i : Nat)')
    s=s.replace(f'{NS}.knownGood {B} i q h',f'{NS}.knownGood {B} h0 h1 i q h')
    p.write_text(s)
    for p in sorted(out.glob(PREFIX+'Part*.lean')):
        s=p.read_text()
        s=re.sub(r'theorem (g\d+) :',r'theorem \1 (h0 : H0) (h1 : H1) :',s)
        s=s.replace(f'audit_sound {B} known knownGood',f'audit_sound {B} known (knownGood h0 h1)')
        p.write_text(s)
    p=out/(PREFIX+'Source.lean')
    compact(p)
    s=p.read_text()
    s=re.sub(r'theorem (g\d+) :',r'theorem \1 (h0 : H0) (h1 : H1) :',s)
    lines=[]
    for line in s.splitlines():
        if line.startswith('  BB6.Agent49.Box27Join.split'):
            line=re.sub(r'\bg\d+\b',lambda m:'('+m[0]+' h0 h1)',line)
        if line.startswith('theorem bound :'):
            line=line.replace('theorem bound :','theorem bound (h0 : H0) (h1 : H1) :')+' h0 h1'
        if line.startswith('theorem source_bound (m'):
            line=line.replace('theorem source_bound (m','theorem source_bound (h0 : H0) (h1 : H1) (m')
        if line.strip()=='apply bound m':line='  apply bound h0 h1 m'
        lines.append(line)
    p.write_text('\n'.join(lines)+'\n')

dynamic_write=dynamic.write_bank
old_rescue=orbit.rescue
def main(out):
    out=Path(out);out.mkdir(parents=True,exist_ok=True)
    orbit.KNOWN_ROWS=(*orbit.KNOWN_ROWS,*counters.ROWS,*counters.RADIX4_ROWS,*OPEN)
    orbit.rescue=rescue
    dynamic.write_bank=conditional_bank
    t,B=orbit.discover(12,7,19,out)
    orbit.emit(12,7,19,t,B,out,dynamic=True)
    conditionalize(out,B)
    print('conditional child bound',B,'remaining exact rows',OPEN,flush=True)
if __name__=='__main__':main(sys.argv[1])
