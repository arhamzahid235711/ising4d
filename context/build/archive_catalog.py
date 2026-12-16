"""Make the archive and external-reading catalogues using the original working tree.
Run in the checkpoint root with the original workspace path as the first argument.
"""
from pathlib import Path
from collections import defaultdict
from hashlib import sha256
from datetime import datetime,timezone
import re,sys
original=Path(sys.argv[1]).resolve()
out=['# Historical research inventory','','These are the project files as captured. Contents of older versions are provisional. The appearance of an assertion in several revisions is not independent evidence. The dates are observed file modification times (UTC), which may predate copying to an archive. Numbered variants and partial trees can be incomplete. The links to the snapshot in this file are relative to the original checkpoint.','','| Original file | Modified UTC | Size in bytes |','|---|---|---|']
historical=['# Earlier analytical statements','','All entries here are historical and unverified. The inverse-covariance proposition is explicitly conditional. For the current list see [statement index](STATEMENT_INDEX.md). Labels are local to each manuscript. Repeated labels across revisions can have different hypotheses. Partial edits and drafts have been included.','','| Earlier source | Environment | Local label or title |','|---|---|---|']
for line in Path('context/SNAPSHOT.sha256').read_text().splitlines():
    h,file=line.split('  ',1)
    p=Path(file)
    src=original/p
    assert sha256(src.read_bytes()).hexdigest()==h==sha256(p.read_bytes()).hexdigest()
    out.append(f'| [{file}](../{file}) | '+datetime.fromtimestamp(src.stat().st_mtime,timezone.utc).strftime('%Y-%m-%d %H:%M:%S')+f' | {p.stat().st_size} |')
    if p.parts[0]=='scratch' and '.tex' in p.name:
        s=p.read_text()
        for m in re.finditer(r'\\begin\{(lemma|proposition|theorem|corollary|definition|conjecture|remark)\}(\[[^]]+\])?(.*?)\\end\{\1\}',s,re.S):
            n=1+s[:m.start()].count('\n')
            label=re.search(r'\\label\{([^{}]+)\}',m[3])
            title=(m[2] or '')+(' '+label[1] if label else ' (see source)')
            historical.append(f'| [{file} L{n}](../{file}#L{n}) | {m[1]} | `{title.strip()}` |')
Path('context/INVENTORY.md').write_text('\n'.join(out)+'\n')
Path('context/ARCHIVED_STATEMENTS.md').write_text('\n'.join(historical)+'\n')
urls=defaultdict(list)
for entry in Path('scratch/search/search.log').read_text().splitlines():
    if ' ' in entry:
        p,url=entry.split(' ',1)
        urls[Path(p).name].append(url)
catalog=['# External paper retrieval catalogue','','These are metadata only. The original [query log](../scratch/search/search.log) includes attempted URLs, including unsuccessful fetches. The file extension alone is not proof of a valid PDF. Matching is by local filename. A listed URL does not guarantee which attempt supplied the file. Consult [literature.md](../Ising4D/literature.md) for versions actually used and source status. Raw reading copies, web responses, scans, OCR and full extracted texts are excluded.','','| Filename | PDF header | SHA-256 of cached response | Recorded locations |','|---|---|---|---|']
for p in sorted((original/'scratch/sources').rglob('*.pdf')):
    b=p.read_bytes()
    link=' · '.join(f'[attempt {i+1}](<{url}>)' for i,url in enumerate(dict.fromkeys(urls[p.name]))) or 'See register or query log'
    catalog.append(f'| {p.name} | {"yes" if b.startswith(b"%PDF") else "no"} | `{sha256(b).hexdigest()}` | {link} |')
Path('context/EXTERNAL_SOURCES.md').write_text('\n'.join(catalog)+'\n')
print('historical entries',len(historical)-6,'external files',len(catalog)-6)

