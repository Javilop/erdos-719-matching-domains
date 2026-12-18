"""Independent finite checks for the local matching and collision lemmas."""
from itertools import combinations as choose, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from domains import OutsideScope
from examples import rows, ring, audit


def all_matchings(n, k):
    edges = [frozenset(e) for e in choose(range(n), 2)]
    return [frozenset(M) for M in choose(edges, k) if len(set().union(*M)) == 2*k]


def forcing_tests():
    # The omission argument uses only the chosen option and one
    # option missing an edge. Test every such ordered pair here.
    count = 0
    for n in range(3, 8):
        triples = [frozenset(t) for t in choose(range(n), 3)]
        for k in range(1, n//2 + 1):
            opts = all_matchings(n, k)
            for M, N in product(opts, repeat=2):
                for e in M-N:
                    tight = [t for t in triples if e < t and any(g < t for g in N)]
                    assert len(tight) <= 2
                    count += 1
    print(f"Two-option tests for a missing edge on 3 to 7 points: {count}.")


def patterns(word=(), fresh=6):
    # The first square is fixed. Old labels are free and fresh labels
    # appear in order of first use. Sort the core and orient the rim
    # with its least point first and its smaller neighbor second.
    if len(word) == 6:
        if word[3] < word[5]:
            yield ring(word[:2], word[2:])
        return
    for x in range(fresh+1):
        if x in word or (len(word) == 1 and x < word[0]):
            continue
        if len(word) >= 3 and x < word[2]:
            continue
        yield from patterns(word + (x,), max(fresh, x+1))


def choices(F):
    points = sorted(set().union(*F))
    for cand in choose(points, 4):
        T = frozenset(cand)
        if T not in F:
            yield T


def square_tests():
    # Generate double obstructions by checking triple contacts
    # directly against both options of both domains.
    base = ring((0, 1), [2, 3, 4, 5])
    trials = crosses = checked = altered = 0
    for other in patterns():
        dom = [base, other]
        if any(len(s & t) >= 3 for s in rows([base]) for t in rows([other])):
            continue
        trials += 1
        F = rows(dom)
        all_opts = [rows([(K, [M])]) for K, opts in dom for M in opts]
        paid = {frozenset((*K, v)) for K, opts in dom for e in opts[0] for v in e}
        # A double consists of faces of rows in both graphs.
        # Thus all its points already occur in the union.
        for T in choices(F):
            if any(p <= T for p in paid):
                continue
            if not all(any(len(T & r) >= 3 for r in op) for op in all_opts):
                continue
            crosses += 1
            assert audit(F | {T}, dom) == "cover"
            for K, _ in dom:
                flip = T ^ frozenset(K)
                assert len(flip) == 4
                if any(p <= flip for p in paid):
                    continue
                try:
                    audit(F | {T, flip}, dom)
                except OutsideScope as exc:
                    assert "internal partial" in str(exc)
                    altered += 1
                else:
                    raise AssertionError("an unpaid twin was accepted")
            checked += 1
    assert trials == 355 and crosses > 0 and checked == crosses and altered > 0
    print(f"Separated pairs of squares: {trials} labelled patterns.")
    print(f"Double tests: {checked}. Unpaid twin tests correctly rejected: {altered}.")


if __name__ == "__main__":
    forcing_tests()
    square_tests()
