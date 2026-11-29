# C1=0LE continuation data

Parent: [21,0,22,0,11,6,16,23,0,0,0,0]. Cap300 census: 18,389 rows, FAR4 solved 16,989, FAR5 solved 502 of the remaining 1,400. The 898 rows below are the FAR5 misses, encoded as increasing zero-based row IDs in the census. This avoids repeating the FAR search. These are candidate search results, not source-accepted coverage.

Rebuild the census using the same build routine and first E0 split, in ascending numeric E0 order, retaining only capped leaves in DFS order (choices 1, then 2+q+12*w+6*d, q=0..5,w=0..1,d=0..1). Verify SHA256 of the compact JSON census (no whitespace): e92b1507701ce9e9f60ab3f0f9a416fae4bad9cce30db26c8d45cf25d958ae14. To decode: base64 decode, zlib decompress, read unsigned LEB128 deltas, cumulatively sum starting at 0. Verify SHA256 of 898 little-endian uint16 IDs: 2e8bfc54ce127c19ef039f4d401e23894a2de65bf459f24325de1793255329b4.

```
eNo1UstqFFEQ5VTdV9/pmX5Nd0/GGRMnxtGYtxp1CFHiIzGiKIgL40LQlRgNCEo2CgYRVyLZmU10o2tB8BP8BMEvcWd1Yqq7q29VV9fj1DF3/eQmFSEMMI5tgshz7MsPnP6I4hcpIvFTzBhvZt/o0DMgeQSVA95VcSEwQYGuZzRdmZIpr94EruNA5vvDqKPDDrmdvBcFaIEorHl8kjgKvYIhaDBxwPKr+JIaJyhKlSJQFmxhEe8i26H52x4XnTdgqYQU7T66zKhNNCwMO9JQHppVdguSiqU9Y7Rv19gDj1kc/AVTw9RlXIjdokwnWeysCnsIr8ClA6Cfv/7OW3iw8oF0qhfl+7rBbzj6jHuxWJddr+T3clBnj+CBWoVnPZeEjH5LjTWRN2uRMjZBJJBp0AEGbagk2Lcq3HoaNkAPI7i+XfkiWi6a53BYjqdEjUGOU9MIGwJ/VFeqYRgly3Taa2bSJtTGBJ2sTPZWAAwqdfJ/sf06vCDqVWmV2NpSGAiyGSLN2nZJh27AcQk+U6aL0CPJ6BB13HlBP9bcSNEyx6SF2MVzfknSeKwlkcWhCi6a7Nw4nkljLoByOvMUdSh11eLQyocQx5eSCSFANk3M7DllHZXGZHZM7/Xlnwh4aJbV/ohV4X1+/eHasnkju9pBd4FhGywoJSmWYMbBNbwj8mU1Vz0dUMURuZS/qo45o/xeW9SGgF755Y57LxRQ7IMRNlFRy5h27WAZA7VBoUT+JIv7N7sySiuheUdkCatijJIgz2iEkRDaeSj+ivzp2h4O/SrBGXOiVwiLxyblwR0iLcuml1NDREzrSWH132q6WaFUxRTg2oqU60sXHE/bPNsgo+vqnKajM1v0B1PYXH5Lh9EFLRSgXcws/ANSSUJx
```

Subtract the 48 rows in the frozen pump bank and the additional witness below. Two manual unary rows are handled by Agent23C1ZeroLEUnary.lean. Four candidate child Covers E0=8,9,11,12 are submitted in run 46289483817. E0=13 is now candidate-complete with this additional 49th pump witness (entry220, duration86+14n):

```json
[[21,0,22,24,11,6,16,23,13,20,5,9],[220,5,["101001001001001",{"g":"001"},"111111",{"g":"1"}],[],[6,["L","0101001001001001001","","001","101",["111111",{"g":"1"}],[],11],63,["R","01101101101101101","1","101","001",[],["1111111",{"g":"1"}],3],17],86,14]]
```

Six still-unsolved examined rows: 16808,16937 (E0=24; FAR6 failed), 11096,11099,3075,3078 (E0=16/5). The first two exhibit respectively polynomial and exponential inter-return times: 16808 D with L=1^(2n+6)01 R=[] at steps 69,138,247,408; 16937 F with L=1^(2n+8)0 R=1 at 91,201,423,869,1763. These are trace observations only. Most FAR5 misses have not been tested for pumps. Next priority is batched pump search by E0 groups, then proof of nested recurrences and actual source joins.