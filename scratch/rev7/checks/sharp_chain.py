"""Exploratory checks of constant-one several-visit inequalities.
Finite spin sums with rational tanh, including the six bonds of the tree
on which direct floating-point subtraction first gave an apparent violation.
This constant is not used in the proofs.
"""
from fractions import Fraction as F
from functools import cache
import sys
from exact_clocks import Graph, subsets, vertices


def sharp(n, bonds, x, y, A):
    d = Graph(n,bonds)
    D=d.whole
    @cache
    def chain(i,j,Q):
        if not Q: return d.G(D,i,j)
        return sum(d.G(D,i,z)*chain(z,j,Q^(1<<z)) for z in vertices(Q))
    @cache
    def test(i,j,Q):
        return sum(p for K,p in d.W(D,i,j) if (K&Q)==Q)
    t=test(x,y,A)
    bound=chain(x,y,A)
    assert t<=bound
    split=[]
    for v in vertices(A):
        B=A^(1<<v)
        rhs=sum(test(x,v,C)*test(v,y,C^B) for C in subsets(B))
        assert t<=rhs<=bound
        split.append(rhs)
    return t,bound,min(split)

def readlog(lines):
    r=None
    for row in lines:
        if 'chain fails' in row:
            if r: yield r
            a=row.split()
            k,x,y=[int(w.split('=')[1].strip(':')) for w in a[3:6]]
            r=(int(a[0]),x,y,(4<<k)-4,[])
        elif len(row.split())==3:
            i,j,h=row.split()
            r[-1].append((int(i),int(j),F(h)))
    if r: yield r

if __name__=='__main__':
    if len(sys.argv)>1:
        for trial,x,y,A,b in readlog(open(sys.argv[1])):
            p,s,r=sharp(7,b,x,y,A)
            print(trial,'actual, chain, ratio, split',*[float(x) for x in (p,s,p/s,r)])
    else:
        sample=[(1,0,F('0.00991120006534')),(2,0,F('0.0654792964677')),
            (3,2,F('0.0160313920668')),(4,1,F('0.0208464003527')),
            (5,1,F('0.0357554939822')),(6,5,F('0.00979172881952'))]
        for b in (sample, sample+[(3,4,F(1,5)),(3,5,F(1,6)),(5,2,F(2,7))]):
            p,s,r=sharp(7,b,0,0,124)
            print('actual, chain, ratio, split',*[float(x) for x in (p,s,p/s,r)])

