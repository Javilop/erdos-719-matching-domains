"""Upstream comparison and verification of axiom reports for the main results."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess as sp

root = Path(__file__).resolve().parents[1]
formal = root / "formal"
rev = "7f9b65c76dcfa68df420cf2418345bcdad40c19d"
upstream = {
    "FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean":
    "0823fba654c8fd849c821338e6624aefac6935a92836523dde9eb6524874949a",
    "FormalConjectures/ErdosProblems/719.lean":
    "7aa1bb617ff3de9f3a68e6f2e91e5055acd2eecced677628f341a342130f18d5",
}
reports = {
    "Sauer.Domains.Board.Atom.count",
    "Sauer.Domains.Board.Atom.cover",
    "Sauer.Domains.Board.Atom.cross",
    "Sauer.Domains.Board.Atom.cross_touch",
    "Sauer.Domains.Board.Atom.extend",
    "Sauer.Domains.Board.Atom.path",
    "Sauer.Domains.Board.Atom.remote",
    "Sauer.Domains.Board.Atom.same",
    "Sauer.Domains.Board.Atom.survive",
    "Sauer.Domains.Board.Block.inc",
    "Sauer.Domains.Board.Block.unique",
    "Sauer.Domains.Board.Double.endpoints",
    "Sauer.Domains.Board.Double.meet",
    "Sauer.Domains.Board.Double.not_single",
    "Sauer.Domains.Board.Double.other",
    "Sauer.Domains.Board.Double.ports_two",
    "Sauer.Domains.Board.Entry.absence",
    "Sauer.Domains.Board.Entry.assigned",
    "Sauer.Domains.Board.Entry.away",
    "Sauer.Domains.Board.Entry.find_tip",
    "Sauer.Domains.Board.Entry.keep",
    "Sauer.Domains.Board.Entry.other_tip",
    "Sauer.Domains.Board.Entry.same_tip",
    "Sauer.Domains.Board.Entry.two",
    "Sauer.Domains.Board.Free.gain",
    "Sauer.Domains.Board.Held.blocked",
    "Sauer.Domains.Board.Held.cover",
    "Sauer.Domains.Board.Held.due_all",
    "Sauer.Domains.Board.Held.regions",
    "Sauer.Domains.Board.Inc.across",
    "Sauer.Domains.Board.Inc.comm",
    "Sauer.Domains.Board.Inc.data",
    "Sauer.Domains.Board.Inc.meets",
    "Sauer.Domains.Board.Inc.opposite",
    "Sauer.Domains.Board.Inc.paid_at",
    "Sauer.Domains.Board.Inc.pivot",
    "Sauer.Domains.Board.Inc.slot_of",
    "Sauer.Domains.Board.Inc.sub",
    "Sauer.Domains.Board.Inc.unique_tip",
    "Sauer.Domains.Board.Path.crosses",
    "Sauer.Domains.Board.Path.pay",
    "Sauer.Domains.Board.Path.prescriptions",
    "Sauer.Domains.Board.Path.uniform",
    "Sauer.Domains.Board.Piece.capture",
    "Sauer.Domains.Board.Piece.contained",
    "Sauer.Domains.Board.Piece.diff",
    "Sauer.Domains.Board.Piece.end_count",
    "Sauer.Domains.Board.Piece.stay",
    "Sauer.Domains.Board.Piece.total",
    "Sauer.Domains.Board.Single.near",
    "Sauer.Domains.Board.Slot.ambient",
    "Sauer.Domains.Board.Slot.combine",
    "Sauer.Domains.Board.Slot.mono",
    "Sauer.Domains.Board.Slot.paid",
    "Sauer.Domains.Board.Slot.row",
    "Sauer.Domains.Board.Slot.single",
    "Sauer.Domains.Board.absorb",
    "Sauer.Domains.Board.all_faces",
    "Sauer.Domains.Board.by_atoms",
    "Sauer.Domains.Board.cannot_block_both",
    "Sauer.Domains.Board.choice",
    "Sauer.Domains.Board.common_ends",
    "Sauer.Domains.Board.contains_slot",
    "Sauer.Domains.Board.disjoint_offers",
    "Sauer.Domains.Board.double_at",
    "Sauer.Domains.Board.double_mem",
    "Sauer.Domains.Board.due_split",
    "Sauer.Domains.Board.edge_tip",
    "Sauer.Domains.Board.end_pay",
    "Sauer.Domains.Board.exclusive",
    "Sauer.Domains.Board.face_disjoint",
    "Sauer.Domains.Board.gain",
    "Sauer.Domains.Board.in_slots",
    "Sauer.Domains.Board.inner_mem",
    "Sauer.Domains.Board.last_collision",
    "Sauer.Domains.Board.list_iff",
    "Sauer.Domains.Board.main_row",
    "Sauer.Domains.Board.only",
    "Sauer.Domains.Board.option_row",
    "Sauer.Domains.Board.path_sub",
    "Sauer.Domains.Board.plan",
    "Sauer.Domains.Board.port",
    "Sauer.Domains.Board.price_cost",
    "Sauer.Domains.Board.room",
    "Sauer.Domains.Board.roster",
    "Sauer.Domains.Board.row_all",
    "Sauer.Domains.Board.row_chosen",
    "Sauer.Domains.Board.single_count",
    "Sauer.Domains.Board.single_mem",
    "Sauer.Domains.Board.slot_count",
    "Sauer.Domains.Board.slot_end",
    "Sauer.Domains.Board.strong_test",
    "Sauer.Domains.Board.tail",
    "Sauer.Domains.Board.taken_count",
    "Sauer.Domains.Board.taken_iff",
    "Sauer.Domains.Board.two_faces",
    "Sauer.Domains.Board.type_of",
    "Sauer.Domains.Board.used",
    "Sauer.Domains.Board.valid_option",
    "Sauer.Domains.ByComponents.result",
    "Sauer.Domains.Common.extra",
    "Sauer.Domains.Common.forced",
    "Sauer.Domains.Common.local_pay",
    "Sauer.Domains.Common.outside",
    "Sauer.Domains.Common.private_of",
    "Sauer.Domains.Common.tail",
    "Sauer.Domains.Deck.Exposed",
    "Sauer.Domains.Deck.Force.out",
    "Sauer.Domains.Deck.Option.core_sub",
    "Sauer.Domains.Deck.Option.size",
    "Sauer.Domains.Deck.at_least",
    "Sauer.Domains.Deck.bound",
    "Sauer.Domains.Deck.card_row",
    "Sauer.Domains.Deck.collision_same",
    "Sauer.Domains.Deck.exterior",
    "Sauer.Domains.Deck.face",
    "Sauer.Domains.Deck.fourth",
    "Sauer.Domains.Deck.fourth_edge",
    "Sauer.Domains.Deck.hits_point",
    "Sauer.Domains.Deck.initial_cost",
    "Sauer.Domains.Deck.lift_pack",
    "Sauer.Domains.Deck.lift_size",
    "Sauer.Domains.Deck.mark",
    "Sauer.Domains.Deck.omitPair",
    "Sauer.Domains.Deck.tail_row",
    "Sauer.Domains.Deck.tetrahedron",
    "Sauer.Domains.Deck.tip_present",
    "Sauer.Domains.Deck.tips",
    "Sauer.Domains.Deck.touch_edge",
    "Sauer.Domains.Deck.two_positions",
    "Sauer.Domains.Deck.unique",
    "Sauer.Domains.Paper.Data.alternative",
    "Sauer.Domains.Paper.Data.blocks",
    "Sauer.Domains.Paper.Data.cover",
    "Sauer.Domains.Paper.Data.free",
    "Sauer.Domains.Paper.Data.friends",
    "Sauer.Domains.Paper.Data.join",
    "Sauer.Domains.Paper.Data.maximum_iff",
    "Sauer.Domains.Paper.Data.paths",
    "Sauer.Domains.Paper.Data.remains",
    "Sauer.Domains.Paper.Data.rows",
    "Sauer.Domains.Paper.Data.separation_iff",
    "Sauer.Domains.Paper.Data.solo",
    "Sauer.Domains.Paper.Data.sufficient",
    "Sauer.Domains.Paper.Data.total",
    "Sauer.Domains.Paper.adjacent_sym",
    "Sauer.Domains.Paper.connected_sym",
    "Sauer.Domains.Paper.erdos_719_on_graphs",
    "Sauer.Domains.Paper.matching_domains_on_graphs",
    "Sauer.Domains.Pay.add",
    "Sauer.Domains.Pay.restrict",
    "Sauer.Domains.Route.sound",
    "Sauer.Domains.Supplied.result",
    "Sauer.Domains.alternative",
    "Sauer.Domains.at_maximum",
    "Sauer.Domains.at_most_two",
    "Sauer.Domains.eq_tip_pair",
    "Sauer.Domains.erdos_719_domain_route",
    "Sauer.Domains.erdos_719_domains",
    "Sauer.Domains.erdos_719_restricted",
    "Sauer.Domains.force_equal",
    "Sauer.Domains.in_union_four",
    "Sauer.Domains.insert_touch",
    "Sauer.Domains.lift_chosen",
    "Sauer.Domains.matching_domains",
    "Sauer.Domains.matching_domains_literal",
    "Sauer.Domains.one_core",
    "Sauer.Domains.opposite_absent",
    "Sauer.Domains.outside_one",
    "Sauer.Domains.pair_pack",
    "Sauer.Domains.pay_all",
    "Sauer.Domains.pay_one",
    "Sauer.Domains.prescribe",
    "Sauer.Domains.remains",
    "Sauer.Domains.remove_tip",
    "Sauer.Domains.repeat_three",
    "Sauer.Domains.save_pair",
    "Sauer.Domains.shared_face",
    "Sauer.Domains.three_common",
    "Sauer.Domains.tips_force_equal",
    "Sauer.Domains.touch_inside_four",
    "Sauer.Domains.triples_touch",
    "Sauer.Domains.two_hit_erase",
    "Sauer.Domains.union_three",
}


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def extract(text, pat):
    m = re.search(pat, text, re.S)
    require(m, "Pattern missing: " + pat)
    return m[1]


def compare(directory):
    data = {}
    for path, digest in upstream.items():
        name = path.split("/")[-1]
        if directory is not None:
            raw = (directory/name).read_bytes()
        else:
            url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{rev}/{path}"
            raw = sp.check_output(["curl", "-fsSL", "--retry", "4", "--max-time", "75", url])
        require(hashlib.sha256(raw).hexdigest() == digest, f"Unexpected upstream {name}")
        data[name] = raw.decode()
    local = (formal/"Statement.lean").read_text()
    for name in ("IsUniform", "ContainsCompleteHypergraph", "IsCompleteHypergraphDecomposition",
                 "extremalNumber", "cliqueExtremalNumber"):
        pattern = r"(?m)^((?:noncomputable )?def " + name + r" .*?)\n\n"
        require(extract(local, pattern) == extract(data["Finite.lean"], pattern), name)
    def statement(text, name):
        return " ".join(extract(text, r"theorem "+name+r" :(.*?) := by").split())
    stmt = statement(data["719.lean"], "erdos_719")
    prefix = "∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),"
    require(stmt.startswith(prefix), "Unexpected upstream quantifiers")
    body = stmt[len(prefix):]

    source = (formal / "DomBridge.lean").read_text()
    for target,condition in [
            ("erdos_719_restricted"," Route r (simplices H r) →")]:
        require(statement(source,target) == prefix + condition + body, "Condition or restricted conclusion changed")
        print(f"Five definitions and the restricted #719 conclusion match Formal Conjectures at {rev}.")
        print("Inserted hypothesis only:", condition.strip())

def audit(log):
    actual = set()
    for line in log.read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
        if not m:
            require(not line.strip(), "Unparsed axiom report: " + line)
            continue
        require(m[1] not in actual, "Duplicate axiom report for " + m[1])
        actual.add(m[1])
        used = set(m[3].split(", ")) if m[3] else set()
        require(used <= {"propext", "Classical.choice", "Quot.sound"}, line)
    require(actual == reports, f"Unexpected or missing reports {actual ^ reports}")
    print(f"{len(actual)} reports checked. Only standard axioms.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", action="store_true")
    parser.add_argument("--source-dir", type=Path)
    parser.add_argument("--axioms", type=Path)
    args = parser.parse_args()
    if args.upstream or args.source_dir:
        compare(args.source_dir)
    if args.axioms:
        audit(args.axioms)
    if not any((args.upstream, args.source_dir, args.axioms)):
        parser.error("Choose --upstream, --source-dir or --axioms.")
