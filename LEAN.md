# Matching domains in Lean 4

The [paper](paper.pdf) uses finite families of four-sets, with triples as the covering sets. The statements below live in `Sauer.Domains`. Each symbol names a declaration that can be inspected with `#print` after importing `DomBridge`.

## Main statements

- [DomLiteral](formal/DomLiteral.lean) gives `matching_domains_literal`. Within each domain choose from a nonempty finite list of equal-size matchings on a common pair of points. Each allowed edge is omitted by some choice. Distinct domains supply mutually compatible rows under every choice. Write m for the sum of the matching sizes. If the separation condition holds whenever every residual member blocks a domain, the family admits a packing of size m + 1 or a cover by at most 3m triples. The statement spells out packing, covering and the two counts using finite sets. `at_maximum` gives the cover when a maximum packing has size m.
- The common-pair result `one_core` also handles edges that cannot be changed in a maximum packing. The hypothesis on the common pair applies to the packed rows.
- [DomJoin](formal/DomJoin.lean) gives the componentwise rank-three application `erdos_719_domains`. [DomHigher](formal/DomHigher.lean) defines `Route` by induction on a supplied reduction through links. It proves the decomposition for such a route and also gives a version for a chosen lift and its residual family.
- [DomBridge](formal/DomBridge.lean) states `erdos_719_restricted` with the original quantifiers and conclusion from Formal Conjectures, inserting `Route r (simplices H r)` as an explicit additional hypothesis. The [comparison script](ci/upstream.py) checks five definitions, the quantifiers, the exact location of this condition and the conclusion against the pinned source. No theorem here supplies such a route for every hypergraph.

## Where the last collision is ruled out

The [audit list](formal/Audit.lean) gives the names of the intermediate results. In Sections 5 and 6, an atom is a minimal nonempty part closed under the two positions of every double. The counts in `Board.Atom.count` and `Board.Piece.end_count` leave at most two free positions. If there are two, `Board.Atom.path` derives saturation. No order along the path is required.

In Section 7, [DomCollision](formal/DomCollision.lean) proves `Board.last_collision` for both a single domain and distinct domains. In the collision configuration it forces the two endpoint triples to be equal. The proof of the main result derives the hypotheses of this step, including saturation. The third pair of [signature tests](ci/positive.lean.in) and [changed signatures](ci/negative.lean.in) specifically checks this implication.

The formal proofs concern the mathematical statements. The running time, the Section 8 example and the implementation of the Python algorithm are outside the Lean claims. The [Python checks](checks/README.md) run independently.

## Reproduce from a clean checkout

Use Lean and Mathlib v4.33.1 on a system with Git, curl, Python 3 and the Lean toolchain. The workflow installs Lean on Ubuntu using the pinned helper in `ci`. The unmodified paper and the Python examples have their own job.

```bash
sha256sum --check SHA256SUMS
python3 -B ci/upstream.py --upstream
python3 -B ci/fetch.py
cd formal
lake exe cache get $(cat MathlibModules.txt)
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean > ../axioms.txt
python3 -B ../ci/upstream.py --axioms ../axioms.txt
lake env leanchecker --fresh -v Audit
cd ..
python3 -B ci/negative-lean.py
```

The dependency fetch is for a clean directory. It checks out the precise revisions in the manifest. The release includes 56 local Lean files counting the audit module. The axiom check reads 166 reports for the new modules and permits only `propext`, `Classical.choice` and `Quot.sound`. The fresh kernel replay is a separate step. The negative controls first recompile eight unchanged uses of the theorems, then change one premise or conclusion per example. A proof error is required in each changed example. Those tests measure sensitivity of these proofs to the edits. They do not decide whether the altered claims are true.
