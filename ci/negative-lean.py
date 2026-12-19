"""Check sixteen matching signatures and sixteen targeted changes with Lean."""
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryDirectory

ci = Path(__file__).resolve().parent
formal = ci.parent / "formal"
positive = (ci / "positive.lean.in").read_text()
negative = (ci / "negative.lean.in").read_text()
edits = [
    ("third alternative", "X = Y ∨ X = Z ∨ Y = Z :=", "X = Y ∨ X = Z :="),
    ("double contact", "Double T) : T = U :=", "Double T) : T ≠ U :="),
    ("collision", "W R) : Y = Z :=", "W R) : Y ≠ Z :="),
    ("augmenting path", "b.cost + 1 :=", "b.cost + 2 :="),
    ("cover budget", "3*b.cost ∧ Covers", "2*b.cost ∧ Covers"),
    ("one core", "Pay F (3*A.card) :=", "Pay F (2*A.card) :="),
    ("rank three", "D.card ≤ Hypergraph.cliqueExtremalNumber n 3", "D.card < Hypergraph.cliqueExtremalNumber n 3"),
    ("route", "D.card ≤ Hypergraph.cliqueExtremalNumber n r", "D.card < Hypergraph.cliqueExtremalNumber n r"),
    ("available rows", "T = K₀ i ∪ e :=", "T = K₀ j ∪ e :="),
    ("unpaid set", "p.board.Left T ↔ residual F K₀ M T", "p.board.Left T ↔ residual F K₀ M U"),
    ("blocking graph", "p.board.Block i T ↔ blocks K₀ O T i", "p.board.Block i T ↔ blocks K₀ O T j"),
    ("connectivity", "p.board.Linked i j ↔ connected F K₀ O M i j", "p.board.Linked i j ↔ connected F K₀ O M i i"),
    ("separation", "p.board.Separated ↔ separation F K₀ G O M", "p.board.Separated ↔ separation F K₀ M O M"),
    ("total size", "p.board.cost = ∑ i, k i", "p.board.cost = (∑ i, k i) + 1"),
    ("graph theorem", "C.card ≤ 3 * (∑ i, k i)", "C.card ≤ 2 * (∑ i, k i)"),
    ("actual maximum", "P.card ≤ ∑ i, k i", "P.card < ∑ i, k i"),
]
want = positive
for label, a, b in edits:
    if want.count(a) != 1:
        raise ValueError(f"Signature changed for {label}.")
    want = want.replace(a, b)
if want != negative:
    raise ValueError("Unexpected edit in negative tests.")

with TemporaryDirectory(dir=formal) as folder:
    file = Path(folder) / "Signature.lean"
    for txt, changed in [(positive, False), (negative, True)]:
        file.write_text(txt)
        args = ["lake", "env", "lean", "-j1", "-M4096", "-DwarningAsError=true",
                str(file.relative_to(formal))]
        test = sp.run(args, cwd=formal, text=True, capture_output=True)
        log = test.stdout + test.stderr
        if not changed:
            if test.returncode != 0 or log.strip():
                raise RuntimeError(log)
            print("Accepted sixteen unchanged signatures.", flush=True)
            continue
        if test.returncode != 1 or any(term in log.lower() for term in
                ["unknown module", "unknown identifier", "unexpected token",
                 "unexpected end", "invalid field", "maximum recursion",
                 "maximum number of heartbeats", "out of memory"]):
            raise RuntimeError(log)
        errors = re.findall(r"Signature.lean:(\d+):\d+: error: (.*)", log)
        if [int(n) for n, _ in errors] != [12, 17, 33, 38, 44, 48, 55, 62, 72, 77, 82, 87, 92, 97, 106, 113]:
            raise RuntimeError(log)
        for (line, reason), (label, _, _) in zip(errors, edits):
            if "type mismatch" not in reason.lower():
                raise RuntimeError(log)
            print(f"Rejected edit to {label} at line {line}. {reason}", flush=True)
