"""Index the current candidate against a matching LaTeX aux file. Run from root."""
import re,sys
from pathlib import Path
aux=Path(sys.argv[1]).read_text()
nums={key:(num,page) for key,num,page in re.findall(r'\\newlabel\{([^{}@]+)\}\{\{([^{}]+)\}\{(\d+)\}',aux)}
inputs=[]
def visit(path):
    file=Path("Ising4D")/(path+".tex")
    raw=re.sub(r'(?<!\\)%.*', '', file.read_text())
    pos=0
    for m in re.finditer(r'\\input\{([^}]+)\}',raw):
        inputs.append((file,raw[pos:m.start()],raw[:pos].count('\n')+1))
        visit(m[1])
        pos=m.end()
    inputs.append((file,raw[pos:],raw[:pos].count('\n')+1))
visit("manuscript")
lab=re.compile(r'\\label\{([^}]+)\}')
st=re.compile(r'\\begin\{(theorem|lemma|corollary|proposition|definition|remark)\}.*?\\end\{\1\}',re.S)
rows=[]
blocks=[]
labels={}
uses={}
for p,s,offset in inputs:
    def url(mt):
        line=offset+s[:mt.start()].count('\n')
        return f'[{p.name} L{line}](../{p}#L{line})'
    for m in lab.finditer(s):
        key=m[1]
        assert key not in labels, key
        labels[key]=(url(m),p)
    for m in re.finditer(r'\\(?:[cC]ref|[eE]qref|ref|pageref)\{([^}]+)\}',s):
        for x in m[1].split(','):
            uses.setdefault(x.strip(),[]).append(url(m))
    for m in st.finditer(s):
        key=lab.search(m[0])[1]
        num,page=nums[key]
        tier='H' if 'higher' in p.parts else 'S' if 'supplements' in p.parts or p.stem in ('energy','mass') else 'Z'
        typ=m[1].title()
        rows.append(f'| {tier} | {typ} {num} | {page} | [`{key}`](#{key.replace(":","")}) | {url(m)} |')
        blocks+=['## '+key,'',f'{typ} {num} · p. {page} · {url(m)} · Track {tier}','','```tex',m[0],'```','']
head="""# Analytical statements in manuscript order

This index lists candidate statements and individually audited results. See the status register for distinctions. Z is the zero-field argument through the susceptibility, S the separate developments and H the latest higher-order work. The source context supplies standing hypotheses, local notation and conventions. This extract is a locator for the complete statements and proofs. Numbering uses a fresh build of the current source. For proof obligations see [the register](THEOREM_STATUS.md). [All labels and call sites](LABELS.md) include estimates outside named theorem environments.

| Track | Environment | Page | Statement | Source |
|---|---|---|---|---|"""
Path('context/STATEMENT_INDEX.md').write_text('\n'.join([head,*rows,'',*blocks]))
li=['# Manuscript labels and cross-references','','Every label in input order with explicit TeX references. Numbers can coincide between equations and theorems. Absence of a reference does not imply independence. Nearby prose, unlabelled arguments and repeated proof methods must also be checked.','','| Label | Number | Page | Definition | Explicit uses |','|---|---|---|---|---|']
for key,(link,p) in labels.items():
    num,page=nums.get(key,('—','—'))
    li.append(f'| `{key}` | {num} | {page} | {link} | '+', '.join(uses.get(key,[]))+' |')
Path('context/LABELS.md').write_text('\n'.join(li)+'\n')
print(len(rows),'named results,',len(labels),'labels,',sum(map(len,uses.values())),'refs')
print('labels without a number',set(labels)-set(nums),'unresolved',set(uses)-set(labels))

