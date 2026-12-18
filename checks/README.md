# Constructive algorithm and checks

Use Python 3.10 or later with assertions enabled. No third-party packages are needed.

```sh
python3 -B checks/verify.py
```

The driver runs the two checks in fresh interpreters and compares their output to `counts.txt`. A changed count fails the comparison.

- `domains.py` implements the constructive alternative. Use integer points. A domain is a pair consisting of a two-point core and a list of matchings. A matching is a list of pairs. List only the edges that occur in the options. The first matching of each list is distinguished for the initial payments.
- `examples.py` checks the returned objects against the original family by counting faces and testing inclusion. It includes a direct packing search for the smallest chains, checks closure under taking all tetrahedra of the triple shadow in a finite sample, and tests invalid inputs.
- `geometry.py` tests the missing-edge argument on pairs of matchings on up to seven points. It fixes a first square and considers a second one over the old labels and fresh labels in order of first use. Its count is a count of labelled patterns under the conventions in the code, including isomorphic examples. It tests double obstructions and their one-point changes.

A small input from the repository root gives a cover for all four-subsets of a five-set.

```python
from itertools import combinations
from checks.domains import solve

family = list(combinations(range(5), 4))
domains = [((0, 1), [[(2, 3)], [(2, 4)], [(3, 4)]])]
kind, answer = solve(family, domains)
assert kind == "cover" and len(answer) == 3
```

The other possible output kind is `"packing"`. The exception `OutsideScope` signals invalid data or a failed hypothesis. The tests illustrate the argument. Its general validity rests on the written proof.
