import math, itertools
def parts(n):
    if n==0:
        yield [];return
    for p in parts(n-1):
        for i in range(len(p)):
            yield [x+[n-1] if j==i else x for j,x in enumerate(p)]
        yield p+[[n-1]]
def test(n,edges,rep=None):
    if rep is None:rep=list(range(n))
    res=0
    for p in parts(max(rep)+1):
        if 1 in p[0]: continue
        lab={a:j for j,l in enumerate(p) for a in l}
        q=list(range(n))
        for x,y in edges:
            if lab[rep[x]]==lab[rep[y]]:
                u,v=q[x],q[y]
                q=[u if z==v else z for z in q]
        if not any(sum(int(q[x]==a)+int(q[y]==a) for x,y in edges)%2 for a in set(q)):
             k=len(p)-2
             # Möbius coefficient for s,t separate in connected partition cumulants
             res+=(-1)**k*math.factorial(k)
    return res
if __name__=='__main__':
  import random
  for n in range(2,8):
    for cnt in range(10000):
       Q=[(i,random.randrange(i)) for i in range(1,n)]+[tuple(random.sample(range(n),2)) for i in range(random.randrange(n+1))]
       v=test(n,Q)
       if v>1:
           print(n,Q,v);break
