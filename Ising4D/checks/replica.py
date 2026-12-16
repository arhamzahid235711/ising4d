"""Four-colour count, allocation by reciprocal visit and torus normalization.

Run with python3 -B Ising4D/checks/replica.py.  First enumerate labelled
multigraphs with up to six units on four vertices, at most two per bond,
including isolated vertices and repeated marks.  Then independently sum
the spin and rooted current laws on a 4-cycle, with ALL multiplicities.
No temperature or volume limit is tested.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import factorial, isqrt, prod

V = range(4)
EDGES = tuple(combinations(V, 2))
PI = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))
stats = Counter()


def boundary(marks):
    a = 0
    for x in marks:
        a ^= 1 << x
    return a


END = tuple(map(boundary, EDGES))


@cache
def comp(s, a):
    result = 1 << a
    while True:
        old = result
        for i, e in enumerate(END):
            if (s >> i) & 1 and result & e:
                result |= e
        if result == old:
            return result


def meets(s, root):
    return tuple((comp(s[i] | s[j], root) & comp(s[k] | s[l], root)).bit_count()
                 for i, j, k, l in PI)


def allocations(m):
    """Directly colour each labelled unit and check factorial weights."""
    units = [i for i, k in enumerate(m) for _ in range(k)]
    f = prod(map(factorial, m))
    counted = defaultdict(Counter)
    splits = Counter()
    for colours in product(V, repeat=len(units)):
        src = [0] * 4
        supp = [0] * 4
        for i, c in zip(units, colours):
            src[c] ^= END[i]
            supp[c] |= 1 << i
        counted[tuple(src)][tuple(supp)] += 1
        # Within each edge, put its colours in increasing order.
        ordered = tuple(sorted(zip(units, colours)))
        splits[ordered] += 1
    for split, count in splits.items():
        assert count * prod(map(factorial, Counter(split).values())) == f
    stats['factorial identities'] += len(splits)
    stats['labelled colourings'] += 4 ** len(units)
    return counted, boundary(v for i in units for v in EDGES[i])


def dominates_f(n, r):
    return max(sum(r) - 2*n, 0) ** 2 <= sum(x*x for x in r)


def fixed_total(m):
    law, total = allocations(m)
    l = sum(law[total, 0, 0, 0].values())
    stats['labelled totals'] += 1
    for a in combinations_with_replacement(V, 4):
        if boundary(a) != total:
            continue
        stats['quadruples at fixed total'] += 1
        stats['with repeated marks'] += int(len(set(a)) < 4)
        occ = sum(1 << x for x in set(a))
        star = Counter()
        for z in V:
            for s, w in law[tuple(boundary((v, z)) for v in a)].items():
                star[z, meets(s, z)] += w
        stats['with rooted allocations'] += bool(star)
        stats['with unequal intersection sizes'] += any(len(set(x)) > 1 for z, x in star)
        r, h, n = [], [], []
        for idx, (i, j, k, t) in enumerate(PI):
            src = [0] * 4
            src[i] = boundary((a[i], a[j]))
            src[k] = boundary((a[k], a[t]))
            r.append(sum(law[tuple(src)].values()))
            touched = connected = 0
            hist = Counter()
            for s, w in law[tuple(src)].items():
                if comp(s[i] | s[k], a[i]) & occ == occ:
                    connected += w
                both = comp(s[i] | s[j], a[i]) & comp(s[k] | s[t], a[k])
                if both:
                    touched += w
                for z in V:
                    if both & (1 << z):
                        hist[z, both.bit_count()] += w
            compare = Counter()
            for (z, x), w in star.items():
                compare[z, x[idx]] += w
            assert hist == compare
            assert touched == sum(F(w, x[idx]) for (z, x), w in star.items())
            assert connected <= touched
            n.append(connected)
            h.append(touched)
        assert len(set(n)) == 1
        assert l == sum(r) - 2*n[0]
        assert l*l <= sum(x*x for x in r)
        assert dominates_f(n[0], h)
        stats['strict squared inequalities'] += l*l < sum(x*x for x in r)


def six_site_injection():
    """A meeting of the source colours need not be a supplemented meeting.

    Check the fixed-total injection using explicit labelled units.  This
    check retains the colours, not only their support statistics.
    """
    units = (0, 1, 1, 2, 2, 3, 3, 4)
    ends = [boundary((v, v+1)) for v in units]
    goal = boundary((4, 5))
    src = [0]
    for pair in ends:
        src += [x ^ pair for x in src]

    @cache
    def cluster(mask, root):
        c = 1 << root
        while True:
            old = c
            for i, bond in enumerate(ends):
                if (mask >> i) & 1 and c & bond:
                    c |= bond
            if old == c:
                return c

    @cache
    def toggle(mask, occupied):
        allowed = sum(1 << i for i, e in enumerate(ends)
                      if mask & (1 << i) and not (occupied & e))
        # A subset with the right boundary suffices.
        return next(t for t, b in enumerate(src) if b == goal and not (t & ~allowed))

    image = set()
    disconnected = set()
    counterexample = False
    for colours in product(V, repeat=len(units)):
        masks = [0]*4
        for j, colour in enumerate(colours):
            masks[colour] |= 1 << j
        if [src[m] for m in masks] != [boundary((0, 1)), 0, goal, 0]:
            continue
        red, green, blue, yellow = masks
        k = cluster(red | green, 0)
        if cluster(red | blue, 0) & (1 << 4):
            if not k & cluster(blue | yellow, 4):
                counterexample = True
                stats['path meetings without supplemented meeting'] += 1
        else:
            disconnected.add(tuple(masks))
        if k & cluster(blue, 4):
            continue
        t = toggle(green | blue, k)
        out = red, blue ^ t, green ^ t, yellow
        k2 = cluster(out[0] | out[2], 0)
        assert k == k2 and not (k2 & (1 << 4))
        t2 = toggle(out[1] | out[2], k2)
        assert [out[0], out[2] ^ t2, out[1] ^ t2, out[3]] == masks
        assert out not in image
        image.add(out)
    assert counterexample and image and image <= disconnected
    stats['path injection image'] = len(image)
    stats['path disconnected allocations'] = len(disconnected)


def positive_surd(a, b):
    """Exact test for a + b sqrt(3) >= 0, for rational a,b."""
    if b >= 0:
        return a >= 0 or a*a <= 3*b*b
    return a >= 0 and a*a >= 3*b*b


def cycle(m, k):
    # Common denominator (2mk)^4 for both fair spin and current sums.
    edges = tuple(i for i, (a, b) in enumerate(EDGES) if b-a in (1, 3))
    spin = Counter()
    for s in product((-1, 1), repeat=4):
        w = prod(2 * (m*m if s[EDGES[e][0]] == s[EDGES[e][1]] else k*k) for e in edges)
        for src in range(16):
            spin[src] += w * prod(s[x] for x in V if src >> x & 1)
    mass = Counter()
    arm = Counter()
    # Zero, positive even and odd counts have the following exact weights.
    weights = (2*m*k, (m-k)**2, m*m-k*k)
    sources = {boundary((0, x)) for x in V}
    for word in product(range(3), repeat=4):
        src = supp = 0
        for e, c in zip(edges, word):
            if c:
                supp |= 1 << e
            if c == 2:
                src ^= END[e]
        w = prod(weights[c] for c in word)
        if w:
            mass[src] += w
            if src in sources:
                arm[supp] += w
    for src in range(16):
        assert spin[src] == 16 * mass[src]
    G = lambda a: F(spin[boundary(a)], spin[0])
    chi = sum(G((0, x)) for x in V)
    assert sum(arm.values()) == chi * mass[0]
    g = F(0)
    for other in product(V, repeat=3):
        a = (0,) + other
        g += (sum(G((a[i], a[j])) * G((a[l], a[t])) for i, j, l, t in PI) - G(a)) / 2
    g /= chi**4
    mu = Counter()
    for s, t in product(arm, repeat=2):
        mu[comp(s | t, 0)] += arm[s] * arm[t]
    row = [F(sum(w for c, w in mu.items() if c >> v & 1), sum(mu.values())) for v in V]
    b = sum(x*x for x in row)/4
    joint = Counter()
    for s in product(arm, repeat=4):
        joint[meets(s, 0)] += prod(arm[v] for v in s)
    z = sum(joint.values())
    assert z == sum(arm.values())**4
    mean = sum(F(w, z) * x[0] for x, w in joint.items())
    assert mean == 4*b
    assert g <= sum(F(w, z*x[0]) for x, w in joint.items())
    # Rational UPPER bound on the expected f using lower square-root bounds.
    upper = correction = F(0)
    for x, w in joint.items():
        rec = [F(1, t) for t in x]
        v = sum(t*t for t in rec)
        scale = 10**10
        root = F(isqrt(scale**2 * v.numerator // v.denominator), scale)
        assert root**2 <= v < (root + F(1, scale))**2
        upper += F(w, 2*z)*(sum(rec) - root)
        u = x[0] / (12*b)
        correction += F(3*w, z)*max(u - 1, 0)**2/u
    assert upper <= g
    assert positive_surd(8*g*b-3*(1+correction), 1+correction)
    stats['cycle temperatures (all multiplicities)'] += 1
    stats['cycle arm support tuples'] += len(arm)**4
    stats['cycles with strictly positive correction'] += correction > 0


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    for total in product(range(3), repeat=len(EDGES)):
        if sum(total) <= 6:
            fixed_total(total)
    six_site_injection()
    for ratio in ((1, 1), (11, 10), (5, 4), (3, 2), (3, 1)):
        cycle(*ratio)
    assert stats['with unequal intersection sizes'] > 0
    assert stats['cycles with strictly positive correction'] > 0
    for label, total in stats.items():
        print(total, label)
