import base64, hashlib, json, sys, zlib
from pathlib import Path
raw=zlib.decompress(base64.b64decode(Path(sys.argv[1]).read_text()))
assert hashlib.sha256(raw).hexdigest()=="47a8425b8148adb8525c8e7035652e205e8c131376b5dca61abf24122ef75909"
rows=json.loads(raw)
header='''import BankCore
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent48Bank
open BB6Coverage
open BB6.Agent49Box6 (fromCodes)
'''
for i in range(0,len(rows),24):
    lines=[header]
    for j,(t,(b,cost)) in enumerate(rows[i:i+24],i):
        lines.append(f'def row{j} : Σ p : PartialMachine, Cert p := ⟨fromCodes #[{",".join(map(str,t))}], ⟨{str(bool(b)).lower()},{",".join(map(str,cost))},rfl,(fun _ => rfl),(fun _ _ => rfl),(fun _ => rfl),(fun _ => rfl),(fun _ _ => rfl),(fun _ => rfl),by decide⟩⟩')
    lines.append(f'def chunk{i//24} : List (Σ p : PartialMachine, Cert p) := ['+','.join(f'row{j}' for j in range(i,min(i+24,len(rows))))+']')
    lines.append('end BB6.Agent48Bank')
    Path(f'BankChunk{i//24}.lean').write_text('\n'.join(lines)+'\n')
num=(len(rows)+23)//24
Path('BankRows.lean').write_text('\n'.join(f'import BankChunk{i}' for i in range(num))+'\nnamespace BB6.Agent48Bank\nopen BB6Coverage\ndef rows : List (Σ p : PartialMachine, Cert p) := List.flatten ['+','.join(f'chunk{i}' for i in range(num))+']\n#print axioms rows\nend BB6.Agent48Bank\n')
