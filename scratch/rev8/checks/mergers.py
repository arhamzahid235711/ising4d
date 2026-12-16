"""Exact checks of the annular moment and index factors. Standard library only."""
from math import factorial, comb, prod
from fractions import Fraction


def count(k, m):
    """First k-m merges keep the original root a singleton."""
    return prod(comb(l, 2) for l in range(k, m, -1))*prod(comb(l, 2) for l in range(m+1, 1, -1))


def check(k):
    # Variable y = 1 - B_r/B_R. Expand as polynomials before evaluating.
    pol = [Fraction(0)]*(k+1)
    for m in range(1, k+1):
        c = Fraction((2**k)*count(k,m), factorial(k-m)*factorial(m))
        for h in range(k-m+1):
            pol[m+h] += c*comb(k-m,h)*(-1)**h
    want = [0, 2*factorial(k)] + ([(k-1)*factorial(k)] + [0]*(k-2) if k >= 2 else [])
    assert pol == want


def small(k):
    # Keep each group as a bitset. Count by the first merger of group zero.
    counts = [0]*(k+1)
    def walk(groups, root_stage):
        if len(groups) == 1:
            counts[root_stage] += 1
            return
        for i,A in enumerate(groups):
            for j,B in enumerate(groups[:i]):
                t = root_stage
                if t == 0 and (A|B) & 1:
                    t = len(groups)-1
                walk([C for C in groups if C not in (A,B)] + [A|B], t)
    walk([1<<i for i in range(k+1)], 0)
    for m in range(1, k+1):
        assert sum(counts[:m+1]) == count(k,m)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    for k in range(1, 65):
        check(k)
        if k <= 6:
            small(k)
    print("Annular moment polynomial matches through k=64. Explicit histories agree through k=6.")
