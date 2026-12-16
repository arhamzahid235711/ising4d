from pathlib import Path
from hashlib import sha256
from shutil import copy2
import re
d=Path('ising4d-checkpoint')
s=Path('scratch')
tree=[Path('Ising4D'),s/'reconstruction',s/'oldmix',s/'textarchive',s/'firstproof',s/'testpdf',*sorted(s.glob('rev*'))]
f=[p for t in tree for p in t.rglob('*') if p.is_file() and p.suffix not in {'.aux','.fls','.toc','.out','.fdb_latexmk','.log','.pyc'}]
f+=[p for p in s.iterdir() if p.suffix in {'.lean','.tex','.cpp','.py','.log'} and p.name!='build.log']
f+=[s/'tools'/n for n in ('env.sh','leandeps.py','pinned.json','lean-toolchain')]
f+=[s/'search'/n for n in ('get.py','results.py','search.log')]
for p in sorted(f):
 assert not p.is_symlink()
 (d/p).parent.mkdir(parents=True,exist_ok=True)
 copy2(p,d/p)
 assert p.read_bytes()==(d/p).read_bytes()
 print(sha256(p.read_bytes()).hexdigest(), ' '+str(p))
