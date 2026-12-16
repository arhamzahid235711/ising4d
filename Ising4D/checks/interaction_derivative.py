"""Check the six-label bond derivative of the encounter mass.

Run python3 -B Ising4D/checks/interaction_derivative.py.
All spin products use exact rational Boltzmann factors exp(J_e). The left
side differentiates spin products directly by insertion of sigma_u sigma_v.
The right side obtains component masses by subtraction on induced subsets,
then uses the proposed two-current derivative formula. No cutoff in current
multiplicities is involved.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, product


def submasks(mask):
    part = mask
    while part:
        yield part
        part = (part - 1) & mask
    yield 0


def labels(*sites):
    parity = 0
    for x in sites:
        parity ^= 1 << x
    return parity


def check(n, edges):
    full = (1 << n) - 1

    @cache
    def weights(domain):
        factors = [(labels(i, j), Q(p, q))
                   for i, j, p, q in edges if labels(i, j) & ~domain == 0]
        rows = {}
        for spin in submasks(domain):
            w = Q(1, 1 << domain.bit_count())
            for mask, f in factors:
                w *= f if (mask & spin).bit_count() % 2 == 0 else 1 / f
            rows[spin] = w
        return rows

    @cache
    def z(domain, source=0):
        return sum((-w if (source & spin).bit_count() % 2 else w)
                   for spin, w in weights(domain).items())

    @cache
    def g(domain, *sites):
        # Test deleted labels before taking the parity of the list.
        if any((1 << i) & domain == 0 for i in sites):
            return Q(0)
        return z(domain, labels(*sites)) / z(domain)

    @cache
    def encounter(domain, a, x, b, y):
        return (g(domain, a, x) * g(domain, b, y)
                + g(domain, a, b) * g(domain, y, x)
                + g(domain, a, y) * g(domain, x, b)
                - g(domain, a, x, b, y)) / 2

    @cache
    def component(domain, a, x):
        if (1 << a) & domain == 0 or (1 << x) & domain == 0:
            return Q(0)
        # Remove every proper internal component at a. Its complement
        # supports two independent currents with no sources.
        w = z(domain, labels(a, x)) * z(domain)
        for part in submasks(domain):
            if part != domain:
                w -= component(part, a, x) * z(domain ^ part)**2
        assert w >= 0
        return w

    @cache
    def law(a, x):
        table = {}
        for k in submasks(full):
            w = component(k, a, x) * z(full ^ k)**2 / z(full)**2
            if w:
                table[k] = w
        assert sum(table.values()) == g(full, a, x)
        return table

    cases = nonzero = 0
    tests = permutations(range(n), 6) if n == 6 else product(range(n), repeat=6)
    for p, x, b, y, u, v in tests:
        def derivative(*sites):
            return g(full, *sites, u, v) - g(full, *sites) * g(full, u, v)

        triples = ((x, b, y), (b, y, x), (y, x, b))
        lhs = (-derivative(p, x, b, y)
               + sum(derivative(p, j) * g(full, k, l)
                     + g(full, p, j) * derivative(k, l)
                     for j, k, l in triples)) / 2
        rhs = Q(0)
        for s, t in ((u, v), (v, u)):
            for K, mass in law(p, s).items():
                D = full ^ K
                term = encounter(D, t, x, b, y)
                assert term >= 0
                for j, k, l in triples:
                    charge = g(D, t, j) * (g(full, k, l) - g(D, k, l))
                    assert charge >= 0
                    term += charge
                rhs += mass * term
        assert lhs == rhs >= 0, (p, x, b, y, u, v, lhs, rhs)
        cases += 1
        nonzero += int(rhs > 0)
    assert nonzero
    print(f"{n} sites, {len(edges)} bonds, {cases} labels, {nonzero} positive derivatives")


if __name__ == "__main__":
    check(4, [(0, 1, 3, 2), (1, 2, 4, 3), (2, 3, 5, 4), (3, 0, 7, 6)])
    check(4, [(0, 1, 3, 2), (1, 2, 1, 1), (2, 3, 6, 5)])
    check(6, [(i, (i + 1) % 6, i + 3, i + 2) for i in range(6)]
          + [(0, 3, 4, 3), (1, 4, 6, 5)])
