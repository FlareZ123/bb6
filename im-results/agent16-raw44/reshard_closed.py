#!/usr/bin/env python3
"""Split oversized generated Lean cut parts at complete declaration-group boundaries."""
import argparse,re
from pathlib import Path

def reshard(path:Path,max_bytes:int=180000):
 s=path.read_text();m=re.search(r'^def cut',s,re.M)
 if not m or len(s.encode())<=max_bytes:return []
 header=s[:m.start()];end=s.rfind('\nend ');body=s[m.start():end];footer=s[end:]
 blocks=re.split(r'(?<=\n\n)(?=def cut)',body);parts=[];chunk=''
 for b in blocks:
  if chunk and len((chunk+b).encode())>max_bytes:parts.append(chunk);chunk=''
  chunk+=b
 if chunk:parts.append(chunk)
 if len(parts)<2:return []
 deps=[]
 for j,part in enumerate(parts):
  name=path.stem+f'Shard{j:02}' if j<len(parts)-1 else path.stem
  output=path.with_name(name+'.lean');output.write_text(''.join(f'import {d}\n' for d in deps)+header+part+footer);deps.append(name)
 return deps

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('files',type=Path,nargs='+');p.add_argument('--max-bytes',type=int,default=180000);a=p.parse_args()
 for f in a.files:
  print(f.name,reshard(f,a.max_bytes))
