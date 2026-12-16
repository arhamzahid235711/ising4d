import pathlib,json,subprocess
from concurrent.futures import ThreadPoolExecutor
P=pathlib.Path('.lake/packages');P.mkdir(parents=True,exist_ok=True)
def dep(pkg):
 url=pkg['url'].replace('https://github.com/','https://codeload.github.com/') + '/tar.gz/'+pkg['rev']
 dst=P/pkg['name']; dst.mkdir(exist_ok=True)
 if (dst/pkg['configFile']).exists(): return
 r=subprocess.run(['curl','-fsSL','--max-time','90',url],capture_output=True)
 if r.returncode!=0:
  print(pkg['name'],url,r.stderr.decode(),flush=True); return
 subprocess.run(['tar','-xzf','-','-C',str(dst),'--strip-components=1'],input=r.stdout,check=True); print(pkg['name'],len(r.stdout),flush=True)
with ThreadPoolExecutor(4) as p:list(p.map(dep,json.load(open("lake-manifest.json"))['packages']))
