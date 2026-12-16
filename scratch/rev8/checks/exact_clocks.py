"""Exact checks of the current identities by finite spin sums and component recursion.

Run with Python 3.10 or newer. Only standard library modules are required.
tanh J_e is rational. The squares of current partition sums are rational too.
The checks are independent of truncations of edge multiplicities.
"""
from fractions import Fraction as F
from functools import cache
from itertools import product, combinations
from time import perf_counter


@cache
def vertices(mask):
    return tuple(i for i in range(mask.bit_length()) if (mask >> i) & 1)


def subsets(mask):
    yield mask
    whole = mask
    while mask:
        mask = (mask - 1) & whole
        yield mask


def mul(xs):
    res=F(1)
    for x in xs: res*=x
    return res


class Graph:
    def __init__(self, nv, bonds):
        self.n = nv
        self.whole = (1 << nv) - 1
        self.bonds = { (1<<i)|(1<<j):F(t) for i,j,t in bonds }
        assert all(0<=u<1 for u in self.bonds.values())
        self.active = {}
        self.sums = {}
        self.zsq = {}
        for D in range(1 << nv):
            self.active[D] = {e:t for e,t in self.bonds.items() if e & D == e}
            # Direct Walsh expansion of the product 1 + t_e sigma_i sigma_j.
            masses={0:F(1)}
            for e,t in self.active[D].items():
                extra={A^e:t*v for A,v in masses.items()}
                for S,s in extra.items(): masses[S]=masses.get(S,0)+s
            self.sums[D] = masses
            self.zsq[D] = masses[0]**2 / mul(1-t*t for t in self.active[D].values())

    def mean(self,D,*labels):
        A=0
        for i in labels:
            if not (1<<i)&D: return F(0)
            A^=1<<i
        return self.sums[D].get(A,F(0))/self.sums[D][0]

    @cache
    def G(self,D,x,y):
        return self.mean(D,x,y)

    @cache
    def G2(self,D,x,y):
        return sum((self.G(D,x,p)*self.G(D,p,y) for p in vertices(D)),F(0))

    @cache
    def connected(self,K,x,y):
        # Component mass, not divided by Z^2. Proper subsets come from the
        # disjoint alternatives for the component of x and y.
        if not(K&1<<x and K&1<<y): return F(0)
        total = self.zsq[K]*self.G(K,x,y)
        for S in subsets(K):
            if S!=K and S&1<<x and S&1<<y:
                total-=self.connected(S,x,y)*self.zsq[K^S]
        assert total>=0
        return total

    @cache
    def W(self,D,x,y):
        return tuple((K,self.connected(K,x,y)*self.zsq[D^K]/self.zsq[D])
                     for K in subsets(D) if self.connected(K,x,y))

    @cache
    def jumps(self,D):
        return tuple((K,K.bit_count()*p)
                  for K in subsets(D) if K
                  for i in [vertices(K)[0]]
                  for p in [self.connected(K,i,i)*self.zsq[D^K]/self.zsq[D]]
                  if p)

    @cache
    def I(self,D,x,y,z,w):
        G=self.G
        return (G(D,x,y)*G(D,z,w)+G(D,x,z)*G(D,y,w)+
                G(D,x,w)*G(D,y,z)-self.mean(D,x,y,z,w))/2

    def J(self,D,x,y,z,w):
        return self.G(D,x,y)*self.G(D,z,w)-self.I(D,x,y,z,w)

    @cache
    def lost(self,D,K,x,y):
        return self.G(D,x,y)-self.G(D^K,x,y)

    @cache
    def lost2(self,D,K,x,y):
        return sum(self.lost(D,K,x,p)*self.lost(D,K,p,y) for p in vertices(D))

    @cache
    def killed_weight(self,D,a):
        if not D: return F(1)
        x=vertices(D)[0]
        return sum(self.connected(K,x,x)*(1-a**K.bit_count())*self.killed_weight(D^K,a)
                   for K in subsets(D) if K&1<<x)

    def clocks(self,D,a):
        return {A:self.killed_weight(D^A,a)*a**A.bit_count()*self.zsq[A]/self.zsq[D]
                for A in subsets(D)}

    def verify_pair(self,D,x,y):
        W=self.W(D,x,y)
        G=self.G
        assert sum(p for K,p in W)==G(D,x,y)
        for u in vertices(D):
            assert sum(p for K,p in W if K&1<<u) == G(D,x,u)*G(D,u,y)
            for v in vertices(D):
                assert sum(p for K,p in W if K&1<<u and K&1<<v) <= (
                     G(D,x,u)*G(D,u,v)*G(D,v,y)+G(D,x,v)*G(D,v,u)*G(D,u,y))
        assert sum(r*self.lost(D,K,x,y) for K,r in self.jumps(D))==self.G2(D,x,y)
        for K in subsets(D):
            assert 0<=self.lost(D,K,x,y)<=sum(G(D,x,u)*G(D,u,y) for u in vertices(K))

    def verify_flow(self,D,x,y,z,w):
        W=self.W
        G=self.G
        I=self.I
        assert sum(p*G(D^K,z,w) for K,p in W(D,x,y))==self.J(D,x,y,z,w)
        lhs = sum(r*(I(D^K,x,y,z,w)-I(D,x,y,z,w)) for K,r in self.jumps(D))
        lhs += sum(G(D,x,p)*I(D,p,y,z,w)+G(D,y,p)*I(D,x,p,z,w)
                 +G(D,z,p)*I(D,x,y,p,w)+G(D,w,p)*I(D,x,y,z,p) for p in vertices(D))
        rhs = sum(r*self.lost(D,K,x,y)*self.lost(D,K,z,w) for K,r in self.jumps(D))
        rhs += sum(v*self.lost2(D,K,x,y) for K,v in W(D,z,w))
        rhs += sum(v*self.lost2(D,K,z,w) for K,v in W(D,x,y))
        assert lhs==rhs

    def verify_response(self,D,u,v):
        h=[F(i+2,i+4) for i in range(self.n)]
        vs=vertices(D)
        m=[sum(self.G(D,p,x)*h[x] for x in vs) for p in range(self.n)]
        def Q(A):
            return sum(h[x]*h[y]*self.J(A,u,x,v,y) for x,y in product(vs,repeat=2))
        q=Q(D)
        lhs=sum(r*(Q(D^K)-q) for K,r in self.jumps(D))
        lhs+=sum((m[x]*h[y]+h[x]*m[y])*self.J(D,u,x,v,y) for x,y in product(vs,repeat=2))
        def rhs(a,b):
            return sum(h[y]*r*sum(self.G(D^K,a,p)*
                       sum(self.lost(D,K,p,x)*h[x] for x in vs) for p in vs)
                       for y in vs for K,r in self.W(D,b,y))
        assert lhs==rhs(u,v)+rhs(v,u) and lhs>=0

    def verify_terminal(self,D):
        a=F(2,5)
        cl=self.clocks(D,a)
        assert sum(cl.values())==1 and min(cl.values())>=0
        for x,y in product(vertices(D),repeat=2):
            for k in [0,1]:
                rhs=sum(p*K.bit_count()**k*a**K.bit_count() for K,p in self.W(D,x,y))
                lhs=sum(p*(self.G2(A,x,y) if k else self.G(A,x,y)) for A,p in cl.items())
                assert rhs==lhs


def verify(g):
    count=0
    for D in subsets(g.whole):
        vs=vertices(D)
        for x,y in product(vs,repeat=2):
            g.verify_pair(D,x,y)
        for x,y,z,w in product(vs,repeat=4):
            count+=1
            g.verify_flow(D,x,y,z,w)
        g.verify_terminal(D)
    for u,v in product(range(g.n),repeat=2):
        g.verify_response(g.whole,u,v)
    print(f"{g.n} spins, {len(g.bonds)} edges. All checks passed including {count} indexed four-point identities.",flush=True)


def cases():
    return [
        Graph(1,[]),
        Graph(3,[(0,1,F(1,2)),(1,2,F(2,5))]),
        Graph(4,[(0,1,F(1,7)),(1,2,F(2,7)),(2,3,F(1,10)),(0,3,F(1,2))]),
        Graph(4,[(x,y,F(2*x+y+1,14)) for x,y in combinations(range(4),2)]),
        Graph(5,[(x,y,F(3*x+2*y+1,23)) for x,y in combinations(range(5),2) if (2*x+y)%4]),
    ]


if __name__=="__main__":
    assert __debug__, "Run with assertions enabled"
    for g in cases():verify(g)

