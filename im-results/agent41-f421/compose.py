from pathlib import Path
import sys
out=Path(sys.argv[1]); h=int(sys.argv[2]); chunk=int(sys.argv[3]); n=(h+chunk-1)//chunk
lines=[*(f'import F421PendingPart{i:03}' for i in range(n)),'open F421PendingCore F421PendingReplay F421IntervalCertificate F421IntervalFast F421PhysicalLedger','set_option maxRecDepth 1000000','set_option maxHeartbeats 0','namespace F421PendingData']
for j in reversed(range(n)):
    t=j*chunk; size=min(chunk,h-t)
    lines += [f'def suffixStops{j} : List Nat := xs{j}'+(f' ++ suffixStops{j+1}' if j+1<n else ''),f'def suffixEvents{j} : List Event := ev{j}'+(f' ++ suffixEvents{j+1}' if j+1<n else '')]
    if j==n-1:
        lines += [f'theorem suffixLen{j} : suffixStops{j}.length={size} := len{j}',f'theorem suffixRun{j} : run {h} 4 {t} st{j} suffixStops{j} = some (finish,suffixEvents{j}) := part{j}']
    else:
        lines += [f'theorem suffixLen{j} : suffixStops{j}.length={h-t} := by',f'  rw [suffixStops{j},List.length_append,len{j},suffixLen{j+1}]',f'theorem suffixRun{j} : run {h} 4 {t} st{j} suffixStops{j} = some (finish,suffixEvents{j}) := by',f'  unfold suffixStops{j} suffixEvents{j}',f'  apply run_append {h} 4 {t} st{j} en{j} finish xs{j} suffixStops{j+1} ev{j} suffixEvents{j+1} part{j}',f'  rw [len{j}]',f'  exact suffixRun{j+1}']
lines += [f'theorem entire_run : run {h} 4 0 (initCore {h} modelEmpty initial) suffixStops0=some (finish,suffixEvents0) := by rw [start_eq]; exact suffixRun0',f'def endpoint : List Tag := snapshot 4 {h} initial ++ output 4 (recordLast 0 initial) suffixEvents0',f'theorem exact_endpoint : physicalIterate 4 {h} (initial.map (fun r=>(r.initial,r.credit))) = endpoint :=',f'  replay {h} 4 initial suffixStops0 finish suffixEvents0 (by decide) initial_born initial_valid suffixLen0 entire_run','#print axioms exact_endpoint','end F421PendingData']
(out/'F421PendingComplete.lean').write_text('\n'.join(lines)+'\n')
