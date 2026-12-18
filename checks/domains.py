"""Constructive alternative for matching domains in a family of four-sets.

All points are integers. A domain is (core, choices). Each choice is an
iterable of edges. solve returns ("cover", triples) or ("packing", four_sets).
A failed sufficient-condition test raises OutsideScope, never a counterexample.
"""
from collections import defaultdict
from itertools import combinations, product


class OutsideScope(ValueError):
    """The supplied structure does not pass a condition of the algorithm."""


def need(test, message):
    if not test:
        raise OutsideScope(message)


def key(a):
    return tuple(sorted(a))


def touching(a, b):
    return len(a & b) >= 3


def free(a, family):
    return all(not touching(a, b) for b in family)


def packing(family):
    return all(not touching(x, y) for x, y in combinations(family, 2))


def any_face(a):
    return frozenset(sorted(a)[:3])


def vertex_set(edges):
    return frozenset().union(*edges)


def components(n, adjacency):
    """Integer vertices 0 through n-1, with isolates."""
    rest = set(range(n))
    result = []
    while rest:
        q = [min(rest)]
        group = set()
        while q:
            i = q.pop()
            if i in rest:
                rest.remove(i)
                group.add(i)
                q.extend(adjacency[i])
        result.append(frozenset(group))
    return result


def normalized(raw):
    core, choices = raw
    core = frozenset(core)
    opts = [tuple(map(frozenset, edges)) for edges in choices]
    need(len(core) == 2 and opts and opts[0], "invalid core or empty option")
    k = len(opts[0])
    for edges in opts:
        need(len(edges) == k and all(len(e) == 2 for e in edges),
             "inconsistent edge sizes or option sizes")
        need(len(vertex_set(edges)) == 2*k and not (core & vertex_set(edges)),
             "not a matching outside its core")
    need(not set(opts[0]).intersection(*opts[1:]), "compulsory edge")
    return core, opts


def solve(family, domains, trace=None):
    """Implement the proof. The first matching of each list is distinguished."""
    def record(event):
        if trace is not None:
            trace.append(event)

    F = frozenset(map(frozenset, family))
    need(all(len(a) == 4 and all(isinstance(v, int) for v in a) for a in F),
         "expected four distinct integer points per member")
    dom = [normalized(d) for d in domains]
    opts = [[tuple(core | e for e in choice) for choice in choices]
            for core, choices in dom]
    all_rows = [set().union(*options) for options in opts]
    I = range(len(dom))
    for i in I:
        need(all_rows[i] <= F, "row missing from family")
        for j in range(i):
            need(all(free(row, all_rows[j]) for row in all_rows[i]),
                 "domains in contact")
    M = [row for options in opts for row in options[0]]
    m = len(M)
    row_id = {row: h for h, row in enumerate(M)}
    assert len(row_id) == m and packing(M)
    cover = {core | {x} for core, choices in dom for x in vertex_set(choices[0])}
    assert len(cover) == 2*m

    def larger(L):
        assert len(L) == m+1 and set(L) <= F and packing(L)
        return "packing", frozenset(L)

    def cheaper():
        assert len(cover) <= 3*m and all(len(a) == 3 for a in cover)
        assert all(any(a <= t for a in cover) for t in F)
        return "cover", frozenset(cover)

    def avoiding(i, X):
        return next((op for op in opts[i] if all(free(x, op) for x in X)), None)

    # Sites are keyed by domain and forcing triple. rows[t] gives
    # the one or two distinguished rows hosting this member.
    adj = defaultdict(set)
    row_adj = defaultdict(set)
    rows, owners = {}, {}
    sites = defaultdict(set)
    site_row = {}
    R = sorted((t for t in F if not any(a <= t for a in cover)), key=key)
    for t in R:
        omits = [avoiding(i, [t]) for i in I]
        B = [i for i in I if omits[i] is None]
        if not B:
            record("unblocked")
            return larger([t] + [e for op in omits for e in op])
        assert len(B) <= 2
        owners[t], rows[t] = B, []
        for i in B:
            Y = t - dom[i][0]
            assert len(Y) == 3
            hits = [row_id[e] for e in opts[i][0] if touching(e, t)]
            assert len(hits) == 1
            r = hits[0]
            sites[i, Y].add(t)
            site_row[i, Y] = r
            rows[t].append(r)
        if len(B) == 2:
            i, j = B
            adj[i].add(j)
            adj[j].add(i)
            a, b = rows[t]
            row_adj[a].add(b)
            row_adj[b].add(a)

    region = {i: C for C in components(len(dom), adj) for i in C}
    singles = defaultdict(list)
    for t in R:
        if len(owners[t]) == 1:
            i = owners[t][0]
            C = region[i]
            need(all(free(t, all_rows[j]) for j in C - {i}),
                 "internal partial contact")
            singles[C].append(t)
    for C, terms in singles.items():
        for a, b in combinations(terms, 2):
            if touching(a, b):
                continue
            for j in set(I) - C:
                need(avoiding(j, [a, b]) is not None, "outside obstruction")

    for r in range(m):
        assert sum(x == r for x in site_row.values()) <= 2
    for A in sites.values():
        assert len(A) <= 2 and (len(A) == 1 or all(len(rows[t]) == 1 for t in A))

    for path in components(m, row_adj):
        D = [t for t in R if len(rows[t]) == 2 and rows[t][0] in path]
        L = [(Y, sorted(sites[i, Y], key=key))
             for (i, Y), r in site_row.items()
             if r in path and len(rows[next(iter(sites[i, Y]))]) == 1]
        assert len(D) + len(L) <= len(path) + 1
        if len(D) + len(L) <= len(path):
            record("direct")
            cover.update(Y for Y, _ in L)
            cover.update(any_face(t) for t in D)
            continue

        assert len(L) == 2 and len(D) == len(path)-1
        (Y, A), (Z, B) = L
        assert region[owners[A[0]][0]] == region[owners[B[0]][0]]
        C = region[owners[A[0]][0]]
        joint = next(((a, b) for a, b in combinations(D, 2) if touching(a, b)), None)
        if joint or Y == Z:
            record("joint")
            cover.update([Y, Z])
            if joint:
                cover.add(joint[0] & joint[1])
            cover.update(any_face(t) for t in D if not joint or t not in joint)
            continue

        A0 = [a for a in A if free(a, D)]
        B0 = [b for b in B if free(b, D)]
        pair = next(((a, b) for a, b in product(A0, B0) if not touching(a, b)), None)
        if pair:
            record("exchange")
            out = list(pair) + D
            for i in I:
                if i in C:
                    out.extend(row for row in opts[i][0] if row_id[row] not in path)
                else:
                    out.extend(avoiding(i, pair))
            return larger(out)

        if not A0 or not B0:
            record("absorbed")
            absorb = A if not A0 else B
            cover.add(Z if not A0 else Y)
        else:
            record("crossed")
            face = frozenset.intersection(*(A0 + B0))
            assert len(face) == 3
            cover.add(face)
            absorb = [x for x in A+B if x not in A0+B0]

        # At most two prescriptions. The last collision is ruled
        # out geometrically, not by an extra matching assumption.
        assert len(absorb) <= 2
        options = [[t for t in D if touching(x, t)] for x in absorb]
        chosen = next((p for p in product(*options) if len(set(p)) == len(p)), None)
        assert chosen is not None
        cover.update(t & x for x, t in zip(absorb, chosen))
        cover.update(any_face(t) for t in D if t not in chosen)
    return cheaper()
