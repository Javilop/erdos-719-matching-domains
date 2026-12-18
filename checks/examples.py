"""Examples, negative controls and independent certificate checks."""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from domains import solve, OutsideScope


def ring(core, points):
    assert len(set(points)) == len(points) and len(points) % 2 == 0
    return (core, [[(points[i], points[(i+1) % len(points)])
                    for i in range(u, len(points), 2)] for u in (1, 0)])


def rows(dom):
    return {frozenset(core) | frozenset(e)
            for core, matchings in dom for op in matchings for e in op}


def shadow(F):
    return {x - {v} for x in F for v in x}


def closed(F):
    G = shadow(F)
    # Any member of the closure contains two intersecting faces.
    return {s | t for s, t in combinations(G, 2)
            if len(s | t) == 4 and shadow({s | t}) <= G}


def audit(F, dom, **kwargs):
    kind, answer = solve(F, dom, **kwargs)
    m = sum(len(A[0]) for _, A in dom)
    if kind == "cover":
        assert len(answer) <= 3*m and answer <= shadow(F)
        assert all(shadow({u}) & answer for u in F)
    else:
        assert kind == "packing" and answer <= F and len(answer) == m+1
        assert len(shadow(answer)) == 4*len(answer)
    return kind


def fails(F, dom, reason):
    try:
        solve(F, dom)
    except OutsideScope as exc:
        assert reason in str(exc), exc
        return
    raise AssertionError("alteration accepted")


def chain(n):
    assert n >= 2
    # a_i, b_i, the two middle rim points 0 and 1, two fresh points.
    A = [2+4*i for i in range(n+1)]
    B = [3+4*i for i in range(n)] + [-1]
    d = [ring((A[i], B[i]), [B[i-1], 0, 1, A[i+1], 4+4*i, 5+4*i])
         for i in range(n)]
    f = rows(d) | {frozenset((B[i], 0, 1, A[i+1])) for i in range(n-1)}
    left = [frozenset((z, B[-1], 0, 1)) for z in (B[0], A[0])]
    right = [frozenset((z, 0, 1, A[n])) for z in (A[n-1], B[n-1])]
    return d, f, left, right


def packing_number(F):
    # Exhaustive deletion recursion for small examples only.
    if not F:
        return 0
    x = next(iter(F))
    rest = {y for y in F if not shadow({x}) & shadow({y})}
    return max(1+packing_number(rest), packing_number(F-{x}))


def main():
    switches, covers, closed_cases = 0, 0, 0
    events = set()
    for n in (2, 3, 4, 6, 8, 24, 64):
        dom, f, left, right = chain(n)
        assert len(f) == 6*n + n-1
        for mask in range(16):
            F = f | {t for j, t in enumerate(left+right) if mask & (1 << j)}
            trace = []
            kind = audit(F, dom, trace=trace)
            events.update(trace)
            assert kind == ("packing" if mask & 10 == 10 else "cover")
            switches += kind == "packing"
            covers += kind == "cover"
            if n == 2:
                assert packing_number(F) == 6 + (kind == "packing")
            if n <= 8 and closed(F) == F:
                closed_cases += 1
        assert any(e == "exchange" for e in events)
    print(f"Chain variants, 2 to 64 domains: {covers} covers, {switches} augmentations.")
    print(f"Shadow-closed variants among the 80 cases through eight domains: {closed_cases}.")
    assert {"direct", "absorbed", "exchange"} <= events

    # A nonperfect matching, a star, and a graph with a forcing triangle.
    star = ((0, 1), [[(2, 3)], [(2, 4)], [(2, 5)]])
    full5 = {frozenset(u) for u in combinations(range(5), 4)}
    tri = ((0, 1), [[(2, 3)], [(2, 4)], [(3, 4)]])
    assert audit(rows([star]), [star]) == "cover"
    crossed = []
    assert audit(full5, [tri], trace=crossed) == "cover"
    assert packing_number(full5) == 1
    assert audit(full5 | {frozenset((10, 11, 12, 13))}, [tri]) == "packing"
    # Two distinct single sites, linked by a face.
    sq = ring((0, 1), [2, 3, 4, 5])
    out = []
    assert audit(rows([sq]) | {frozenset((0, 2, 3, 4)), frozenset((0, 3, 4, 5))},
                 [sq], trace=out) == "cover"
    assert "crossed" in out
    print("Nonperfect choices, forcing triangle, crossed endpoints and unblocked member: OK.")

    # At the two ends of a double, the partial-contact restriction matters.
    dom, f, left, right = chain(2)
    extra = next(iter(f - rows(dom)))
    K = set(dom[0][0])
    twin = (extra - K) | (K - extra)
    fails(f | {frozenset(twin)}, dom, "internal partial")
    fails(f - {next(iter(rows(dom)))}, dom, "row missing")
    fails(f, [dom[0], dom[0]], "domains in contact")
    fails(f, [(dom[0][0], dom[0][1][:1])], "compulsory edge")
    fails(f, [((0, 1), [[(2, 3), (3, 4)], [(5, 6), (7, 8)]])], "not a matching")
    print("Five malformed or out-of-scope inputs rejected.")


if __name__ == "__main__":
    main()
