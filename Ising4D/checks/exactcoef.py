from coeffcheck import *
def shift(n,A,B,inv=False):
  co=cauchy(n,A,B,inv)
  a=np.asarray(list(co),dtype=int); c=np.asarray(list(co.values()),dtype=np.int64)
  c=c//np.gcd.reduce(np.abs(c))
  base=a.min(axis=0)
  b=a-base
  dim=b.max(axis=0)+1
  print('base',base,'dims',dim, 'sum_abs',np.abs(c).sum())
  t=np.zeros(dim,dtype=np.int64)
  t[tuple(b.T)]=c
  for i,x in enumerate(dim):
    v=np.moveaxis(t,i,0)
    for k in range(x):
       for j in range(x-1,k,-1): v[j-1]+=v[j]
  print('stats', t.min(),t.max(),'negative',np.sum(t<0),'positive', np.sum(t>0))
  if t.min()<0:print(np.unravel_index(t.argmin(),dim))
if __name__=='__main__':
 shift(5,[0,1,2],[1,2,3]); shift(5,[0,1,2],[2,3,4]); shift(5,0,1,True)
