"""Recover the expanded 482-pattern bank from the 19 zeroLA accepted artifacts."""
from pathlib import Path
import string, sys, zipfile
bank=set(Path(sys.argv[1]).read_text().splitlines())
digits=string.digits+string.ascii_lowercase
for filename in sys.argv[2:]:
    with zipfile.ZipFile(filename) as z:
        for entry in z.namelist():
            if not entry.endswith('.far'):
                continue
            with z.open(entry) as f:
                for row in f:
                    a=row.split()
                    n=int(a[2])
                    bank.add(a[1].decode()+''.join(digits[int(k)] for k in a[3:3+2*n]))
assert len(bank)==482, len(bank)
Path('bank.txt').write_text('\n'.join(sorted(bank))+'\n')
