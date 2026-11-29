"""Regenerate the 80 transfer automata using the established emitter and exact keys."""
import json,sys
from pathlib import Path
from decode import load
here=Path(__file__).resolve().parent
sys.path[:0]=[str(here.parent/'agent7-raw49'),str(here.parent/'agent4-two-sided-automata')]
import emit_rle
from rlelearn import check as rle_check
from blocklearn import check as block_check
def main(dest):
    dest.mkdir(parents=True,exist_ok=True)
    rows=load('rle')+load('blocks')
    assert len(rows)==80
    keys={}
    for j in range(0,len(rows),8):
        name=f'Raw49TransferRLE{j//8:02d}';ns='BB6.'+name
        parts=[]
        for row in rows[j:j+8]:
            i,t,L,R,_=row
            emit_rle.check=block_check if len(L)==4 else rle_check
            parts.append(emit_rle.emit(*row))
            keys['_'.join(t[k:k+6] for k in range(0,36,6))]=f'{ns}.M{i}'
        (dest/(name+'.lean')).write_text('import TwoSidedAutomata\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace '+ns+'\nopen BB6Coverage\n'+'\n'.join(parts)+'\nend '+ns+'\n')
    assert len(keys)==80
    (dest/'rle_proven.json').write_text(json.dumps(keys,sort_keys=True))
if __name__=='__main__':main(Path(sys.argv[1]))
