from concurrent.futures import ThreadPoolExecutor
import subprocess,pathlib,sys
def get(link):
 k,url=link.strip().split(' ',1)
 r=subprocess.run(['curl','-sSL','--max-time','45','-o',k,'-w','%{http_code} %{size_download} %{url_effective}',url],capture_output=True)
 print(k,r.stdout.decode(),r.stderr.decode()[:160],flush=True)
 if pathlib.Path(k).exists() and not ('pdf' in k) and pathlib.Path(k).stat().st_size>100:
  try:
   from lxml import html
   root=html.parse(k)
   open(k+'.txt','w').write('\n'.join(' '.join(t.split()) for t in root.xpath('//body//text()[not(ancestor::script or ancestor::style)]') if t.strip()))
  except Exception:pass
if __name__=='__main__':
 l=[s.strip() for s in sys.stdin.readlines() if s.strip()]
 with open('search.log','a') as f:print('\n'.join(l),file=f)
 with ThreadPoolExecutor(4) as pool:list(pool.map(get,l))
