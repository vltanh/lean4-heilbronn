#!/usr/bin/env python3
"""Transcribe N6_TWO_LOWER_TOP_TABLES.md into arithmetic and geometry modules."""

import port_n10_two_lower_side as shared
import port_n10_two_lower_caps as caps
from check_n6_two_lower_top import ROOTS, read_manuscript
from n6_exterior_geometry import Contradiction, get, initial, put, replay, set_locations

OUTPUT = caps.OUTPUT.with_name("TwoLowerTop")
DATA = caps.DATA.with_name("TwoLowerTop")
NAMESPACE = "Heilbronn.Ten.SixBoundary.TwoLowerTop"
FOOTER = f"\n\nend {NAMESPACE}\n"


def square_arguments(box, coeffs):
    assert len(coeffs) == 15
    return f"{box} ({coeffs[0]}) [" + ", ".join(map(str, coeffs[1:])) + "]"


def factor(name, box, signs, node):
    if name.startswith("SOS"):
        return "squareFactor " + square_arguments(box, node["squares"][name])
    if name.startswith("top_"):
        assert node["witnesses"][name] == ""
        return caps.cap_expression(name, box, node["witnesses"])
    if name.startswith("Q_") and name.endswith("_3"):
        return f"quadFactor {box} {shared.args(name.split('_')[1])} (1000/91)"
    return shared.factor(name, box, signs)


def render_arithmetic(node, signs):
    ident = node["id"]
    box = "." + shared.BOXES[node["kind"]]
    names = caps.factor_names(node)
    indices = {name: i for i, name in enumerate(names)}
    entries = [f"{weight} " + " ".join(map(str, sorted(indices[key] for key in term.split("*"))))
               for weight, term in node["terms"]]
    shared.write(DATA / f"{ident}.txt", "\n".join(entries) + "\n")
    return "\n".join([
        f"def factors{ident} : List Expr := [",
        *[f"  {factor(name,box,signs,node)}{',' if i+1 < len(names) else ']'} -- {name}"
          for i, name in enumerate(names)],
        "",
        f"private def terms{ident} : List (ℤ × List ℕ) :=",
        f'  term_rows% "../../Data/TwoLowerTop/{ident}.txt"',
        "",
        f"/-- The {len(entries)} terms printed at {ident} give the contradiction. -/",
        f"theorem {ident}_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)",
        f"    (h : ∀ E ∈ factors{ident}, 0 ≤ E.eval z) : False :=",
        f"  TableCertificate.row_false factors{ident} terms{ident} (by decide +kernel) z hz h",
    ])


def special_proof(name, box, signs, node):
    if name.startswith("SOS"):
        return "squareFactor_nonneg " + square_arguments(box,node["squares"][name]) + f" (unitCoordinates {box} z)"
    if name.startswith("top_"):
        return caps.render_cap_proof(name,node["witnesses"]).replace("q.capS","q.topS")
    if name == "Qup":
        return ("by\n      have hf := q.upper_area_bound\n"
                "      norm_num [eval_coordinate, physical, s] at hf ⊢\n"
                "      linarith only [hf]")
    if name.startswith("Q_") and name.endswith("_3"):
        word = name.split("_")[1]
        occupants = node["witnesses"][name]
        a,b,c,d = word
        return "\n".join([
            "by",
            f"      have hf := three_quad_cost p {shared.args(word+occupants)} (by decide)",
            "        " + " ".join([shared.hull_tests(word)] + [shared.hull_tests(word,x) for x in occupants]),
            "      simp only [quadFactor, eval_minus, eval_plus, eval_k]",
            f"      rw [{shared.eval_tri(box, a+b+c)}, {shared.eval_tri(box, a+c+d)}]",
            "      norm_num [s] at hf ⊢",
            "      linarith only [hf]",
        ])
    return None


def render_trace(node, signs, mode):
    ident = node["id"]
    source = shared.render_trace(node,signs,"IT",mode).replace("startingSigns .left ", "startingSigns ")
    expected = f"(deduce{ident}.reverse.map Deduction.fact) ++ initial{ident}"
    return source.replace(f"(replay initial{ident} deduce{ident}).getD []", expected)


def render_closure(node, signs, mode):
    ident = node["id"]
    return (shared.render_closure(node,signs,"IT",mode).replace("X .left)", "X)")
            .replace("(startingSigns .left ", "(startingSigns ")
            .replace(f"exact geometry{ident} p hs", f"exact geometry{ident} p.lower hs"))


def render_root(mode, nodes, summary):
    return (shared.render_root("IT",mode,nodes,summary).replace("X .left)", "X)")
            .replace("p.mixed_", "p.lower.mixed_"))


def main():
    summary, nodes = read_manuscript()
    DATA.mkdir(parents=True, exist_ok=True)
    rows, traces, geometry, closures, clusters = [], [], [], [], []
    total_terms = total_steps = 0

    def visit(ident, inherited, mode):
        nonlocal total_terms, total_steps
        node = nodes[ident]
        signs = dict(inherited)
        traces.append(render_trace(node,dict(signs),mode))
        total_steps += len(node["steps"])
        try:
            for tok in node["assumptions"]:
                put(signs,tok[:3],1 if tok[-1] == "+" else -1)
        except Contradiction:
            assert node["exclusion"][0] == "given"
            closures.append(render_closure(node,signs,mode))
            return
        for step in node["steps"]:
            replay(signs,step)
        if "terms" in node:
            rows.append(render_arithmetic(node,signs))
            geometry.append(caps.render_geometry(node,signs,None,special_proof))
            total_terms += len(node["terms"])
        if node.get("exclusion",[""])[0] == "cluster":
            clusters.append(shared.render_cluster(node,signs).replace(
                "{u : Side} (p : Placement a h b c e f X u)", "(p : LowerData a h b c e f X)"))
        for child in node.get("children",{}).values():
            visit(child,signs,mode)
        closures.append(render_closure(node,signs,mode))

    set_locations("IT")
    for root in ROOTS:
        mode = root.split("/")[1]
        visit(summary[root][0],initial("central" if mode.startswith("C") else "mixed"),mode)
    assert (len(rows),len(traces),len(clusters),total_terms,total_steps) == (113,267,29,27514,821)

    trace_header = (shared.TRACE_HEADER.replace(
        "public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Signs", f"public import {NAMESPACE}.Signs")
        .replace("The 107 nodes of the printed orientation tree", "The 267 nodes of the printed orientation tree")
        .replace("namespace Heilbronn.Ten.SixBoundary.TwoLowerSide", f"namespace {NAMESPACE}")
        .replace("open Cover SignTrace", "open Cover SignTrace TwoLowerSide"))
    shared.write(OUTPUT / "TraceData.lean", trace_header + "\n" + "\n\n".join(traces) + FOOTER)

    table_header = (shared.HEADER.replace("N6_TWO_LOWER_SIDE_TABLES","N6_TWO_LOWER_TOP_TABLES")
        .replace("public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors", f"public import {NAMESPACE}.Factors")
        .replace("namespace Heilbronn.Ten.SixBoundary.TwoLowerSide", f"namespace {NAMESPACE}")
        .replace("open Cert Cert.Expr","open Cert Cert.Expr TwoLowerSide"))
    row_header = (shared.ROW_HEADER.replace("public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Costs",
        f"public import {NAMESPACE}.Costs")
        .replace("public import Heilbronn.Ten.SixBoundary.TwoLowerSide.TraceData", f"public import {NAMESPACE}.TraceData")
        .replace("namespace Heilbronn.Ten.SixBoundary.TwoLowerSide", f"namespace {NAMESPACE}")
        .replace("two-lower side-cap leaf factors", "two-lower upper/top-cap leaf factors")
        .replace("open Cert.Expr Cover SignTrace", "open Cert.Expr Cover SignTrace TwoLowerSide")
        .replace("set_option maxRecDepth", "open TwoLowerCaps (top_costs)\n\nset_option maxRecDepth"))

    # Keep the sizeable cubic ledgers in independently buildable batches.
    batches = []
    width = 4
    for start in range(0,len(rows),width):
        number = start//width+1
        table, geom = f"Tables{number:02}", f"GeometryRows{number:02}"
        batches.append(f"public import {NAMESPACE}.{geom}")
        shared.write(OUTPUT / f"{table}.lean", table_header + "\n" + "\n\n".join(rows[start:start+width]) + FOOTER)
        shared.write(OUTPUT / f"{geom}.lean",
            row_header.format(tables=f"public import {NAMESPACE}.{table}") + "\n" +
            "\n\n".join(geometry[start:start+width]) + "\n\nend" + FOOTER)
    shared.write(OUTPUT / "Clusters.lean", row_header.format(tables="").replace(
        "open TwoLowerCaps (top_costs)\n\n","") + "\n" + "\n\n".join(clusters) + "\n\nend" + FOOTER)
    batches.append(f"public import {NAMESPACE}.Clusters")
    assembly_header = (shared.ASSEMBLY_HEADER.replace(
        "public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Rows", "\n".join(batches))
        .replace("namespace Heilbronn.Ten.SixBoundary.TwoLowerSide", f"namespace {NAMESPACE}")
        .replace("open Cover SignTrace", "open Cover SignTrace TwoLowerSide"))
    roots = [render_root(mode,nodes,summary) for mode in ("central","mixed")]
    shared.write(OUTPUT / "Assembly.lean", assembly_header + "\n" +
        "\n\n".join(closures + roots) + "\n\nend" + FOOTER)


if __name__ == "__main__":
    main()
