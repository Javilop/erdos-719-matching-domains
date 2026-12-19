# Matching domains for packing and covering four-sets

Javi Lopez · 18 December 2026

[Article](paper.pdf) · [LaTeX](paper.tex) · [Lean 4](LEAN.md) · [Constructive algorithm](checks/domains.py) · [Checks](checks/README.md) · [Verification runs](https://github.com/Javilop/erdos-719-matching-domains/actions/workflows/verify.yml) · [Erdős #719](https://www.erdosproblems.com/719)

Take a finite family of four-sets. A packing uses no triple twice. A cover is a collection of triples meeting every member by inclusion.

A graph on points outside a fixed pair gives four-sets by adjoining that pair to each edge. Supply one or more such graphs, with lists of matchings of constant size within each graph. Every edge occurs in some list entry and is omitted in some list entry. Rows belonging to different graphs share no triple. Let $m$ be the sum of the matching sizes.

Under the separation test in Section 2, the algorithm constructs either a packing of size $m+1$ or a cover of size at most $3m$. The test is automatic for one graph. Several graphs can obstruct one another through members meeting every choice in two graphs. The proof follows these interactions along paths of arbitrary length.

For a maximum packing of the stated form this proves the factor three in the four-set case of Aharoni and Zerbib. Section 9 applies the criterion to the full family of tetrahedra of a triple system, giving a partial result on Erdős #719. An input outside this class gives no conclusion.

[The Lean theorem on graphs](formal/DomRawLiteral.lean) starts with the graph vertices and edges, lists of matchings and initial choices. [The two separation clauses](formal/DomRawDefinitions.lean) use paths in the graph of domains. Lean proves their equivalence to the internal conditions in [both directions](formal/DomRawSeparation.lean).

The proof does not rely on computer enumeration. The [Lean 4 supplement](LEAN.md) formalizes the packing or covering alternative, including the final collision in Section 7, the common-pair case and the restricted decomposition results. The complexity analysis, examples and Python implementation are separate. The Python job checks the archive hashes, example certificates, local geometry and rejection of altered inputs. These tests are separate from formal verification.

## Reproduction and attribution

Run `python3 -B checks/verify.py` from the repository root with Python 3.10 or later. No third-party Python packages are needed. Full details are in [checks/README.md](checks/README.md). To rebuild the PDF, run `tectonic --untrusted paper.tex` with the TeX Gyre fonts available in the TeX bundle. A rebuild may change the PDF bytes.

The [source notes](THIRD-PARTY-NOTICES.md) identify the earlier methods. Javi Lopez directed the work and used OpenAI Codex extensively for research, proof development, testing, coding and writing.

The code is under [MIT](LICENSE). The article, documentation and numerical output are under [CC BY 4.0](LICENSE-DATA).
