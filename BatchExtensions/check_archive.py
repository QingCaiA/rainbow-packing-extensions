"""Check an extracted R73 package and, when present, the corresponding zip."""
from pathlib import Path,PurePosixPath
import hashlib, zipfile, sys
if not __debug__: raise SystemExit('Please run without -O')
root=Path(__file__).resolve().parent
z=root/'R73-CN-20261227-01.zip'
m=root/'SHA256SUMS.txt'
def digest(data):
    return hashlib.sha256(data).hexdigest()
def safe(n):
    return n and not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts and '\\' not in n and ':' not in n
items={}
for row in m.read_text('utf8').splitlines():
    h,n=row.split('  ',1)
    assert safe(n) and n not in items and digest((root/n).read_bytes())==h,n
    items[n]=h
print('PASS listed files',len(items))
assert 'Lean/Pack.lean' in items and 'Lean/verification/Details.jsonl' in items
if z.exists():
    items[m.name]=digest(m.read_bytes())
    with zipfile.ZipFile(z) as a:
        assert a.testzip() is None
        assert set(a.namelist())==set(items) and len(a.infolist())==len(items)
        for n,h in items.items():
            assert digest(a.read(n))==h,n
    h=digest(z.read_bytes())
    assert z.with_suffix('.zip.sha256').read_text('utf8').strip()==h+'  '+z.name
    print('PASS unique paths, member set, CRC, exact bytes and SHA-256',len(items))
    print(h,z.name)
