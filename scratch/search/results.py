from lxml import html
import sys,glob,re,os
def results(paths):
 rows={}
 for p in paths:
  if os.stat(p).st_size<100:continue
  doc=html.parse(p)
  for k in doc.xpath('//li[contains(@class,"arxiv-result")]'):
   def t(el):return " ".join(el.text_content().split())
   sid=k.xpath('.//a/text()')[0][6:]
   title=t(k.xpath('.//p[starts-with(@class,"title")]')[0]); authors=t(k.xpath('.//p[contains(@class,"authors")]')[0])[9:]; ab=k.xpath('.//span[contains(@class,"abstract-full")]')
   rows[sid]=(title,authors,t(ab[0]) if ab else '')
 return rows
if __name__=='__main__':
 rows=results(sys.argv[1:] or [p for p in glob.glob('arx*') if '.' not in p])
 for sid in sorted(rows,reverse=True):
  title,a,ab=rows[sid]
  print(sid,title,'|',a[:80])
