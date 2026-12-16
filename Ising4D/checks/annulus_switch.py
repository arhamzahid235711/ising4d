"""Exact finite checks for crossings.tex, mixing.tex and audit-geometry.md.

Run python3 annulus_switch.py with assertions enabled.  The seven edges form
a ladder, with inner rung 01, middle rung 23 and outer rung 45.  A zero
coupling deletes a bond.  First test labelled totals, then sum all
multiplicities using rational exp(J).  No spatial decay estimate is tested.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import factorial, prod

EDGES = ((0, 1), (0, 2), (1, 3), (2, 4), (3, 5), (4, 5), (2, 3))
I, O = 1, 1 << 5
FREE = ((1 << len(EDGES)) - 1) ^ I ^ O
stats = Counter()


def pair(i, j):
    return (1 << i) ^ (1 << j)


ENDS = tuple(pair(*edge) for edge in EDGES)


@cache
def components(support):
    labels = [1 << i for i in range(6)]
    for e, (i, j) in enumerate(EDGES):
        if (support >> e) & 1:
            joined = labels[i] | labels[j]
            labels = [joined if x & joined else x for x in labels]
    return tuple(labels)


def admissible(support, residual, free=FREE):
    return all((component & residual).bit_count() % 2 == 0
               for component in set(components(support & free)))


def labelled(n):
    """Each red subset has fixed-total weight prod J_e^n_e/n_e!."""
    blocks, boundaries = [], [0]
    for m, ends in zip(n, ENDS):
        blocks.append(((1 << m) - 1) * len(boundaries))
        for _ in range(m):
            boundaries += [b ^ ends for b in boundaries]
    red = defaultdict(list)
    split = Counter()
    for c, b in enumerate(boundaries):
        red[b].append(c)
        split[tuple((c & u).bit_count() for u in blocks)] += 1
    assert len(split) == prod(m + 1 for m in n)
    f = prod(map(factorial, n))
    for k, count in split.items():
        assert count * prod(factorial(r) * factorial(m - r) for m, r in zip(n, k)) == f
    stats['factorial splits'] += len(split)

    support = sum(1 << e for e, m in enumerate(n) if m)
    total = boundaries[-1]
    inner, outer = blocks[0], blocks[5]
    for p, z, y in product(range(6), repeat=3):
        if pair(p, y) != total or components(support)[p] != components(support)[z]:
            continue
        source, change = pair(p, z), pair(z, y)
        assert red[change] and len(red[total]) == len(red[source])
        t = next((a for a in red[change] if a & (inner | outer) == outer), None)
        assert (t is not None) == admissible(support, change ^ boundaries[outer])
        before = Counter(((c & inner).bit_count(), (c & outer).bit_count()) for c in red[total])
        after = Counter(((d & inner).bit_count(), (~d & outer).bit_count()) for d in red[source])
        if t is None:
            stats['exceptional triples at fixed total'] += 1
            assert before.keys().isdisjoint(after.keys())
            stats['disjoint joint supports'] += 1
        else:
            assert {c ^ t for c in red[total]} == set(red[source])
            assert before == after
            stats['admissible triples at fixed total'] += 1
        if n == (1, 2, 1, 2, 1, 1, 0) and (p, z, y) == (0, 2, 4):
            assert t is None
            assert before == {(0, 0): 4, (1, 1): 4}
            assert after == {(1, 0): 4, (0, 1): 4}
            stats['equal marginals with disjoint joint laws (selected example)'] += 1


def laws(numerators, deleted=0, exterior=None):
    """The current mass is the integer sum divided by scale. exp(J)=a/20.

    Classes 0, 1, 2 represent zero, positive even and odd counts.  The
    sums 1, cosh(J)-1, sinh(J) have common denominator 40a on each bond.
    """
    weights = []
    for e, a in enumerate(numerators):
        if deleted & (1 << e):
            a = 20
        weights.append((40 * a, (a - 20)**2, a*a - 400))
    out = defaultdict(Counter)
    for word in product(range(3), repeat=len(EDGES)):
        weight = prod(w[x] for w, x in zip(weights, word))
        if not weight:
            continue
        boundary = support = outer_boundary = 0
        for e, x in enumerate(word):
            if x:
                support |= 1 << e
            if x == 2:
                boundary ^= ENDS[e]
                if exterior is not None and exterior & (1 << e):
                    outer_boundary ^= ENDS[e]
        tag = word[5] if exterior is None else outer_boundary
        out[boundary][support, word[0], tag] += weight
    return out, prod(w[0] for w in weights)


def tested(law):
    for p, z, y in product((0, 1), (0, 2, 3), (0, 2, 4, 5)):
        def joint(switched):
            hist = Counter()
            a, b = (pair(p, z), pair(z, y)) if switched else (pair(p, y), 0)
            for (r, i, o), u in law[a].items():
                for (s, _, v), w in law[b].items():
                    if components(r | s)[p] != components(r | s)[z]:
                        assert not switched
                        continue
                    residual = pair(z, y) ^ (ENDS[5] if (o == 2) != (v == 2) else 0)
                    hist[admissible(r | s, residual), i, v if switched else o] += u*w
            return hist
        left, right = joint(False), joint(True)
        assert sum(left.values()) == sum(right.values())
        assert all(left[True, i, o] == right[True, i, o] for i, o in product(range(3), repeat=2))
        bad = sum(w for (ok, _, _), w in right.items() if not ok)
        assert sum(abs(left[key] - right[key]) for key in left.keys() | right.keys()) <= 2*bad
        stats['all-count source triples'] += 1
        stats['with positive visit mass'] += int(bool(left))
        stats['with repeated labels'] += int(len({p, z, y}) < 3)


def unequal(red, blue):
    for z, w in product((0, 1), (4, 5)):
        def local(b):
            counts = Counter()
            for (r, i, o), u in red[b].items():
                for (s, j, k), v in blue[b].items():
                    total = (r | s) & FREE
                    if components(total)[z] == components(total)[w]:
                        counts[total, i, o, j, k] += u*v
            return counts
        assert local(0) == local(pair(z, w))
        stats['unequal-domain switches with off-annulus classes fixed'] += 1

    def neutral(a, b):
        count = 0
        for (r, _, _), u in red[a].items():
            for (s, _, _), v in blue[b].items():
                avoid = components(r)[a.bit_length()-1] if a else 0
                if b:
                    avoid |= components(s)[b.bit_length()-1]
                for c in set(components((r | s) & FREE)):
                    if c & ENDS[0] and c & ENDS[5] and not c & avoid:
                        count += u*v
        return count

    base = neutral(0, 0)
    sources = [0] + [pair(i, j) for i, j in combinations(range(6), 2)]
    for a, b in product(sources, repeat=2):
        assert neutral(a, b)*sum(red[0].values())*sum(blue[0].values()) <= (
            base*sum(red[a].values())*sum(blue[b].values()))
        stats['neutral crossing comparisons'] += 1


def partition(numerators, inner, outer):
    def sourceless(cut, graph=numerators):
        law, scale = laws(graph, cut)
        return law[0], scale

    def endpoints(edges):
        mask = 0
        for e, ends in enumerate(ENDS):
            if edges & (1 << e):
                mask |= ends
        return mask

    e, f = endpoints(inner), endpoints(outer)

    def good(left, right):
        mass = sum(u*v for (r, _, _), u in left[0].items() for (s, _, _), v in right[0].items()
                   if not any(c & e and c & f for c in components(r | s)))
        return Fraction(mass, left[1]*right[1])

    def Z(law):
        return Fraction(sum(law[0].values()), law[1])

    full, both = sourceless(0), sourceless(inner | outer)
    one, other = sourceless(inner), sourceless(outer)
    assert good(full, both) == good(other, one)
    # On the doubly deleted copy there are no units on the outer bonds,
    # so the full copy determines the total outer boundary for eq:partdefect.
    tagged, scale = laws(numerators, exterior=outer)
    movable = sum(u*v for (r, _, residual), u in tagged[0].items()
                  for (s, _, _), v in both[0].items()
                  if admissible(r | s, residual, ~(inner | outer)))
    feasible_mass = Fraction(movable, scale * both[1])
    assert good(full, both) <= feasible_mass == Z(one)*Z(other) <= Z(full)*Z(both)
    stats['exact partition defects'] += 1
    stats['with strict crossing bound'] += int(good(full, both) < feasible_mass)
    # Keep the change outside the test, lowering positive couplings by
    # reducing exp(J) only part way when the integer grid permits.
    partial = tuple(max(20, a-1) if outer & (1 << i) else a for i, a in enumerate(numerators))
    prefactor = Z(full)*Z(sourceless(inner, partial))/(Z(one)*Z(sourceless(0, partial)))
    assert 1 <= prefactor <= Z(full)*Z(both)/(Z(one)*Z(other))
    stats['partition exchanges and partial reductions'] += 1
    if (inner, outer) == (I, O):
        joint, first, second = Counter(), Counter(), Counter()
        for (_, i, o), u in full[0].items():
            joint[i, o] += u
            first[i] += u
            second[o] += u
        z = sum(first.values())
        tv = sum(abs(z*joint[i, o] - first[i]*second[o]) for i, o in product(range(3), repeat=2))
        assert Fraction(tv, z*z) <= 2*(1 - good(full, full)/Z(full)**2)
        stats['sourceless joint variation bounds'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Re-run without -O so assertions are enabled.")
    for total in product(range(3), repeat=len(EDGES)):
        labelled(total)
    assert stats['equal marginals with disjoint joint laws (selected example)'] == 1
    for graph in ((21, 22, 21, 22, 21, 22, 21), (22, 21, 20, 21, 20, 21, 20),
                  (20, 21, 20, 21, 20, 20, 20), (20, 20, 20, 20, 20, 20, 20)):
        tested(laws(graph)[0])
        unequal(laws(graph, I)[0], laws(graph, O)[0])
        partition(graph, I, O)
        partition(graph, I | (1 << 1), O | (1 << 4))
    for kind, n in stats.items():
        print(f"{n} {kind}")
