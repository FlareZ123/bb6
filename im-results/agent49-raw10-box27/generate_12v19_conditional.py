"""Complete 12/19 certificate using two all-time row proofs."""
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
    s='import Box27D12V19FirstFAR\nimport Box27NestedCounter\nimport Box27D12V19Counters\n'+p.read_text()
    i=s.index('def bank (B : Nat)')
    j=s.index('def known (B : Nat)')
    header=s[:i]
    synth=s[i:j].replace('def bank (B : Nat) : Array (Certified B) := BB6.Agent49.Box27ReturnBank.bank B ++ #[','def synthBank (B : Nat) : Array (Certified B) := #[')
    entries=[]
    for name,n in [('R',5),('Q',4)]:
        for k in range(n):
            ns=f'BB6.Agent49.Box27D12V19Counters.{name}{k}'
            entries.append(f'fromNever B {ns}.p {ns}.never')
    entries.append('''fromNever B p0 (by
    intro m hm
    exact BB6.Agent49.Box27D12V19FirstFAR.never m (by
      simpa [p0, BB6.Agent49.Box27D12V19FirstFAR.table] using hm))''')
    entries.append('''fromNever B p1 (by
    intro m hm
    exact BB6.Agent48Box27Nested.never m (by
      simpa [p1, BB6.Agent48Box27Nested.p] using hm))''')
    # The final p0/p1 cylinders are discharged by source-checked all-time proofs.
    fixed='def fixedBank (B : Nat) : Array (Certified B) := BB6.Agent49.Box27ReturnBank.bank B ++ #[\n  '+',\n  '.join(entries)+'\n]\n'
    rest='''

def bank (B : Nat) : Array (Certified B) := fixedBank B ++ synthBank B

def known (B : Nat) : Array PartialMachine := tables B (bank B)

theorem knownGood (B : Nat) :
    ∀ (i : Nat) (q : PartialMachine), (known B)[i]? = some q →
      BB6.Agent49.Box27Slice.Good B q := by
  intro i q h
  exact tables_good B (bank B) i q h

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
    compact(Path(out)/(PREFIX+'Source.lean'))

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
    print('complete child bound',B,'all final 12/19 rows certified',OPEN,flush=True)
if __name__=='__main__':main(sys.argv[1])
