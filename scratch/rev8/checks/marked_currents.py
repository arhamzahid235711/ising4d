"""Finite stress tests for the marked-current argument.

Use python3 marked_currents.py. Only the Python standard library is needed.
These are exact integer sums over *all* multiplicities, via three classes on
each edge. The exp(J_e) in the tests are m_e/n_e, with m_e > n_e > 0.
On multiplying by 2 m_e n_e the weights of zero, positive even and odd
are respectively 2 m_e n_e, (m_e-n_e)^2 and m_e^2-n_e^2.

This code does not import the spin-sum/recursion check in exact_clocks.py.
Checks on small graphs do not verify asymptotic estimates.
"""
from collections import defaultdict, Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import prod


def bits(U):
    while U:
        z = U & -U
        yield z.bit_length() - 1
        U ^= z


def subsets(U):
    V = U
    while V:
        yield V
        V = (V - 1) & U
    yield 0


class Experiment:
    def __init__(self, n, edges):
        self.n = n
        self.V = (1 << n) - 1
        self.ed = list(edges)
        self.nb = len(edges)
        self.E = (1 << self.nb) - 1
        self.ends = [(1 << i) | (1 << j) for i, j, _, _ in edges]
        self.w = [(2*m*k, (m-k)**2, m*m-k*k) for _, _, m, k in edges]
        self.nr = Counter()
        self.pairs = list(combinations(range(n), 2)) + [(i, i) for i in range(n)]
        self.laws = defaultdict(Counter)
        for word in product((0, 1, 2), repeat=self.nb):
            A = support = 0
            wt = 1
            for e, v in enumerate(word):
                wt *= self.w[e][v]
                if v:
                    support |= 1 << e
                if v == 2:
                    A ^= self.ends[e]
            self.laws[A][support] += wt
        self.z = sum(self.laws[0].values())
        self.spins = {}
        # Separate spin calculation. Couplings with either end absent are zero.
        for U in subsets(self.V):
            self.spins[U] = self.spin_weights(U)
        assert self.spins[self.V][0] == self.z
        for A in self.laws:
            assert self.spins[self.V][A] == sum(self.laws[A].values())
        # Clear graph-specific caches after a case by using local tables.
        self.inside = {H: sum(1 << i for i, e in enumerate(self.ends) if H & e == e)
                       for H in subsets(self.V)}
        self.comp = {}
        for U in subsets(self.V):
            for S in subsets(self.inside[U]):
                roots = {}
                for i in bits(U):
                    A = 1 << i
                    while True:
                        old = A
                        for k in bits(S):
                            if self.ends[k] & A:
                                A |= self.ends[k]
                        if old == A:
                            break
                    roots[i] = A
                self.comp[U, S] = roots
        self.components = {S: self.comp[self.V, S] for S in subsets(self.E)}
        self.W = {p: self.cluster_mass(p) for p in self.pairs}

    def spin_weights(self, U):
        # Z and all spin numerators are multiplied by product_e 2*m_e*n_e.
        total = [0] * (1 << self.n)
        for minus in subsets(U):
            wt = 1 << (self.nb + self.n - U.bit_count())
            for (i, j, m, k), e in zip(self.ed, self.ends):
                if e & U != e:
                    wt *= m * k
                elif (minus & e).bit_count() == 1:
                    wt *= k*k
                else:
                    wt *= m*m
            for A in subsets(U):
                total[A] += wt if not (A & minus).bit_count() % 2 else -wt
        assert all(num % (1 << self.n) == 0 for num in total)
        return [num >> self.n for num in total]

    @staticmethod
    def boundary(p):
        return (1 << p[0]) ^ (1 << p[1])

    def g(self, U, a, b):
        if not U & (1 << a) or not U & (1 << b):
            return F(0)
        return F(self.spins[U][self.boundary((a, b))], self.spins[U][0])

    def jnum(self, a, b, c, d):
        # Exact unnormalised disconnection by the spin formula.
        T = self.spins[self.V]
        h = lambda u, v: T[(1 << u) ^ (1 << v)]
        num = h(a,b)*h(c,d) - h(a,c)*h(b,d) - h(a,d)*h(b,c)
        num += self.z * T[self.boundary((a,b)) ^ self.boundary((c,d))]
        assert num % 2 == 0 and num >= 0
        return num // 2

    def cluster_mass(self, p):
        a, _ = p
        out = Counter()
        for S, u in self.laws[self.boundary(p)].items():
            for T, v in self.laws[0].items():
                out[self.components[S | T][a]] += u * v
        return out

    def bridges(self):
        # A separating edge has odd multiplicity in the first current and
        # even multiplicity in its supplement. Test both versions, marking
        # one unit only or using the entire support without a count cutoff.
        # Among odd counts weight{one}/J = 1/sinh J.
        for a, b in self.pairs:
            pivot = Counter()
            support_bridge = Counter()
            for S, u in self.laws[self.boundary((a,b))].items():
                for T, v in self.laws[0].items():
                    for k in bits(S | T):
                        left = self.components[(S | T) ^ (1 << k)][a]
                        if left & (1 << b):
                            continue
                        x, y, _, _ = self.ed[k]
                        if not left & (1 << x):
                            x, y = y, x
                        assert left & (1 << x) and not left & (1 << y)
                        assert S & (1 << k)
                        support_bridge[x, y] += u*v
                        if not T & (1 << k):
                            pivot[x, y] += u*v*F(self.w[k][0], self.w[k][2])
            for x, y, m, k in self.ed:
                sc = F(m**4 - k**4, 4*m*m*k*k)
                for i, j in ((x,y), (y,x)):
                    rhs = self.jnum(a,i,j,b)
                    assert pivot[i,j] == rhs
                    assert support_bridge[i,j] == sc*rhs
                    self.nr["unit pivotal"] += 1
                    self.nr["support pivotal"] += 1

    def clock(self):
        vprob = [F(i+1, 2*i+3) for i in range(self.n)]
        survive = {K: prod(vprob[i] for i in bits(K)) for K in subsets(self.V)}
        state = Counter()
        # Run all subsets of independent Bernoulli clocks on a joint support.
        joint = Counter()
        for S, u in self.laws[0].items():
            for T, v in self.laws[0].items():
                joint[S | T] += u * v
        for U, mass in joint.items():
            components = sorted(set(self.components[U].values()))
            P = {0: mass}
            for K in components:
                P = {B | (K if keep else 0): w * (survive[K] if keep else 1-survive[K])
                     for B, w in P.items() for keep in (False, True)}
            state.update(P)
        assert sum(state.values()) == self.z**2
        for i in range(self.n):
            for a,b in self.pairs:
                lhs = sum(w * self.g(D,a,i) * self.g(D,i,b) for D,w in state.items())
                rhs = sum(w * survive[K] for K,w in self.W[a,b].items() if K & (1 << i))
                assert lhs == rhs
                self.nr["Palm transform"] += 1

    def local_exposure(self):
        # For S the component of a inside B, U is the union of all single
        # components of the second colour touching S. Check the exact change
        # on the event that the second source component misses S.
        Blist = [B for B in subsets(self.V) if 2 <= B.bit_count() <= self.n - 1]
        for a,b in self.pairs:
            used = [B for B in Blist if B & (1 << a)]
            # Under the supplemented law, retaining S and U as joint data.
            counts = Counter()
            first = self.laws[self.boundary((a,b))]
            for S, u in first.items():
                for T, v in self.laws[0].items():
                    for B in used:
                        H = self.comp[B, (S | T) & self.inside[B]][a]
                        U = self.expand(H, T)
                        counts[B,H,U] += u*v
            for c,d in self.pairs:
                seen = Counter()
                for S, u in first.items():
                    for T, v in self.laws[self.boundary((c,d))].items():
                        C = self.components[T][c]
                        for B in used:
                            H = self.comp[B,(S | T) & self.inside[B]][a]
                            if not C & H:
                                seen[B,H,self.expand(H,T)] += u*v
                for key in set(counts) | set(seen):
                    _,_,U = key
                    assert seen[key] == counts[key]*self.g(self.V ^ U,c,d)
                    self.nr["local peeling"] += 1

    def expand(self,H,T):
        U = 0
        for i in bits(H):
            U |= self.components[T][i]
        return U

    def double(self):
        # The complementary event underlying the remote-test identity.
        # Check it for indicators specifying the complete coloured support
        # on the component of v in the sum, and every pair of source pairs.
        no = [Counter() for _ in range(self.n)]
        for S,u in self.laws[0].items():
            for T,v in self.laws[0].items():
                for i,C in self.components[S | T].items():
                    E = self.inside[C]
                    no[i][C,S&E,T&E] += u*v
        for a,b in self.pairs:
            for c,d in self.pairs:
                srcs = (1<<a) | (1<<b) | (1<<c) | (1<<d)
                first = self.laws[self.boundary((a,b))]
                second = self.laws[self.boundary((c,d))]
                seen = [Counter() for _ in range(self.n)]
                dis = 0
                joint = Counter()
                for S,u in first.items():
                    for T,v in second.items():
                        C = self.components[S | T]
                        if not C[a] & (1 << c):
                            dis += u*v
                        for i,H in C.items():
                            if not H & srcs:
                                E = self.inside[H]
                                seen[i][H,S&E,T&E] += u*v
                            if H == C[a] and H != C[c]:
                                joint[i] += u*v
                assert dis == self.jnum(a,b,c,d)
                self.nr["spin derivative"] += 1
                for i in range(self.n):
                    assert joint[i] == sum(
                        w*self.g(self.V^K,a,i)*self.g(self.V^K,i,b)
                        for K,w in self.W[c,d].items()
                    )
                    # Reverse the exposure order.
                    assert joint[i] == sum(
                        w*self.g(self.V^K,c,d) for K,w in self.W[a,b].items()
                        if K & (1<<i)
                    )
                    self.nr["two exposures"] += 1
                    assert not (set(seen[i]) - set(no[i]))
                    for key,n in no[i].items():
                        K = key[0]
                        if K & srcs:
                            assert not seen[i][key]
                            continue
                        rhs = n*self.g(self.V^K,a,b)*self.g(self.V^K,c,d)
                        assert seen[i][key] == rhs
                        self.nr["remote test"] += 1

    def ordered(self):
        # Directly sum over two currents starting at each mark, then
        # telescope the response of deleting a whole component. Every
        # end can coincide. Use a general vector of endpoint weights.
        h = [F(3*i+4, i+6) for i in range(self.n)]
        V = self.V
        P = [Counter() for _ in range(self.n)]
        for p in range(self.n):
            for x,y in product(range(self.n), repeat=2):
                mass = Counter()
                for S,u in self.laws[self.boundary((p,x))].items():
                    for T,v in self.laws[self.boundary((p,y))].items():
                        mass[self.components[S|T][p]] += u*v
                base = self.W[min(x,y),max(x,y)]
                assert mass == {K:w for K,w in base.items() if K & (1<<p)}
                for K,w in mass.items():
                    P[p][K] += h[x]*h[y]*w
                self.nr["marked cluster"] += 1
        for c,d in self.pairs:
            expected = sum(
                h[x]*h[y]*(self.z**2*self.g(V,x,y)*self.g(V,c,d)-self.jnum(x,y,c,d))
                for x,y in product(range(self.n), repeat=2)
            )
            for order in (list(range(self.n)), list(reversed(range(self.n))),
                          list(range(0,self.n,2))+list(range(1,self.n,2))):
                earlier, total = 0, F()
                for p in order:
                    for K,w in P[p].items():
                        D = V ^ (K & earlier)
                        term = self.g(D,c,d) - self.g(D ^ (1<<p),c,d)
                        assert 0 <= term <= self.g(V,c,p)*self.g(V,p,d)
                        total += w*term
                    earlier |= 1 << p
                assert total == expected
                self.nr["ordered sum"] += 1

    def run(self):
        self.bridges()
        self.clock()
        self.local_exposure()
        self.double()
        self.ordered()
        print(self.n, "vertices,", self.nb, "bonds.", dict(self.nr), flush=True)
        return self.nr


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    tests = [
        (1, []),
        (3, [(0,1,7,5), (1,2,5,2)]),
        (4, [(0,1,2,1), (2,3,13,6)]),
        (4, [(0,1,7,4), (1,2,11,9), (2,3,3,2), (0,3,4,3)]),
        (4, [(i,j,10+i+3*j,9+j) for i,j in combinations(range(4),2)]),
        (5, [(0,1,7,6), (0,2,4,3), (0,3,3,2), (1,3,8,3), (1,4,20,19), (2,4,5,4)]),
    ]
    total = Counter()
    for n, edges in tests:
        total.update(Experiment(n,edges).run())
    print("All checks passed.", dict(total))


if __name__ == "__main__":
    main()
