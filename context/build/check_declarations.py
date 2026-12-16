"""Print elaborated signatures and axiom dependencies in scratch copies.
Run with Lean 4.19 and matching mathlib on LEAN_PATH, in the repository root.
"""
from pathlib import Path
import re, subprocess, tempfile
from collections import Counter
out = ['# Formal theorem inventory', '', 'Lean prints the types with all leading arguments, including section variables, via `#check @name`. The corresponding definitions and structure fields in each linked source are part of the hypotheses. The axiom list gives the transitive dependencies of that declaration. Files are checked separately. This inventory supplies no bridge from the Ising model to an abstract hypothesis.','']
counts=Counter()
with tempfile.TemporaryDirectory() as tmp:
    for p in sorted(Path('Ising4D/formal').glob('*.lean')):
        raw=p.read_text()
        commands=['set_option pp.fullNames true','#eval IO.println "BEGIN-THEOREMS"']
        scope=[]
        thms=[]
        code=re.sub(r"/-.*?-/", lambda m: "\n"*m[0].count("\n"),raw,flags=re.S)
        for i,s in enumerate(code.splitlines(),1):
            if s.startswith('namespace '): scope.append(s.split()[1])
            if s.startswith('end ') and scope and s.split()[1]==scope[-1]: scope.pop()
            m=re.match(r'^(?:theorem|lemma) (\S+)',s)
            if m:
                name='.'.join(scope+[m[1]])
                thms.append((name,i))
                commands+=['#check @'+name,'#print axioms '+name]
        assert len(thms)==len(re.findall(r'^(?:theorem|lemma) ',code,re.M))
        q=Path(tmp)/p.name
        q.write_text(raw+'\n'+'\n'.join(commands)+'\n')
        result=subprocess.run(['lean',str(q)],capture_output=True,text=True)
        if result.returncode:
            print([x for x in result.stdout.splitlines() if 'error:' in x][:12],result.stderr[-600:])
            raise SystemExit(1)
        s=result.stdout.split("BEGIN-THEOREMS\n")[-1]
        out+=['## '+p.name,'',f'[{len(thms)} theorems](../{p})','']
        for name,i in thms:
            end=re.search("'"+re.escape(name)+r"' (?:depends on axioms: \[.*?\]|does not depend on any axioms)",s,re.S)
            assert end, name
            block=s[:end.end()].strip()
            assert name in block.splitlines()[0], (name,block[:80])
            s=s[end.end():]
            counts[end[0].split("' ")[-1]]+=1
            out += [f'### [`{name}`](../{p}#L{i})','','```lean',block,'```','']
        print(p,len(thms),flush=True)
print(counts)
Path('context/LEAN_DECLARATIONS.md').write_text('\n'.join(out))

