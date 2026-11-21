#!/usr/bin/env python3
"""Transcribe the mixed exterior rows of N6_TWO_LOWER_CAPS_TABLES.md into Lean."""

import port_n10_two_lower_side as shared
from check_n6_two_lower_caps import ROOTS, read_manuscript
from n6_exterior_geometry import initial, put, replay, set_locations

OUTPUT = shared.OUTPUT.with_name("TwoLowerCaps")
DATA = shared.DATA.with_name("TwoLowerCaps")
NAMESPACE = "Heilbronn.Ten.SixBoundary.TwoLowerCaps"
MODELS = {"RT": ".rightTop", "LT": ".leftTop", "RL": ".rightLeft"}
FOOTER = f"\n\nend {NAMESPACE}\n"


def cap_expression(name, box, witnesses):
    cap, factor, label = name.split("_")
    x, y = (f"coordinate {box} {i}" for i in ([10, 11] if label == "R" else [12, 13]))
    c, e, f, h = (f"coordinate {box} {i}" for i in [2, 3, 4, 5])
    match cap:
        case "right":
            dx, dy, scale_x, scale_y = f"{x} - {c}", f"{e} - {y}", e, f"(1 - {c})"
        case "top":
            dx, dy, scale_x, scale_y = f"{x} - {f}", f"{y} - {e}", f"(1 - {e})", f"(1 - {f})"
        case "left":
            dx, dy, scale_x, scale_y = f"{f} - {x}", f"{y} - {h}", f"(1 - {h})", f
        case _:
            raise ValueError(cap)
    expr = {"x": dx, "y": dy, "px": f"{scale_x} * ({dx})", "py": f"{scale_y} * ({dy})"}[factor]
    cost = "(3*s)" if witnesses[name] else "s"
    return f"{expr} - k {cost}"


def factor_names(node):
    return sorted({key for _, term in node["terms"] for key in term.split("*")})


def render_arithmetic(node, signs):
    ident = node["id"]
    box = "." + shared.BOXES[node["kind"]]
    names = factor_names(node)
    indices = {name: i for i, name in enumerate(names)}
    entries = [f"{weight} " + " ".join(map(str, sorted(indices[key] for key in term.split("*"))))
               for weight, term in node["terms"]]
    shared.write(DATA / f"{ident}.txt", "\n".join(entries) + "\n")
    expressions = [
        cap_expression(name, box, node["witnesses"]) if name.startswith(("right_", "top_", "left_"))
        else f"(1-coordinate {box} 3)*(1-coordinate {box} 4) - k (3*s)" if name == "Top_pair"
        else shared.factor(name, box, signs)
        for name in names
    ]
    return "\n".join([
        f"def factors{ident} : List Expr := [",
        *[f"  {expr}{',' if i+1 < len(names) else ']'} -- {name}"
          for i, (expr, name) in enumerate(zip(expressions, names))],
        "",
        f"private def terms{ident} : List (ℤ × List ℕ) :=",
        f'  term_rows% "../../Data/TwoLowerCaps/{ident}.txt"',
        "",
        f"/-- The {len(entries)} terms printed at {ident} give the contradiction. -/",
        f"theorem {ident}_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)",
        f"    (h : ∀ E ∈ factors{ident}, 0 ≤ E.eval z) : False :=",
        f"  TableCertificate.row_false factors{ident} terms{ident} (by decide +kernel) z hz h",
    ])


def render_trace(node, model, mixed):
    ident = node["id"]
    assumptions = ", ".join(shared.fact(tok[:3], tok[-1] == "+") for tok in node["assumptions"])
    steps = []
    for rule, labels, target, sign in node["steps"]:
        assert rule == "plu"
        steps.append(f"(⟨{shared.tuple_indices(labels)}⟩, {shared.fact(target, int(sign) > 0)})")
    return "\n".join([
        f"def assumptions{ident} : List SFact := [{assumptions}]",
        "",
        f"def initial{ident} : List SFact := assumptions{ident} ++ startingSigns {model} {shared.flag(mixed)}",
        "",
        f"def deductions{ident} : List (Plucker × SFact) :=",
        "  [" + ",\n   ".join(steps) + "]",
        "",
        f"def signs{ident} : List SFact := (applyTrace initial{ident} deductions{ident}).getD []",
        "",
        f"theorem trace{ident}_checked : applyTrace initial{ident} deductions{ident} = some signs{ident} := by",
        "  decide +kernel",
    ])


def render_cap_proof(name, witnesses):
    if name == "Top_pair":
        return ("by\n      have hf := q.top_pair_area\n"
                "      norm_num [eval_coordinate, physical, s] at hf ⊢\n"
                "      linarith only [hf]")
    if name == "Right_support":
        return (f"by\n      have hf := (right_costs p 2 q.capR).2.2.2.2\n"
                "      norm_num [eval_coordinate, physical, s] at hf ⊢\n"
                "      linarith only [hf]")
    cap, factor, label = name.split("_")
    first = label == "R"
    i = 2 if first else 3
    hyp = "q.capR" if first else "q.capS"
    projections = {
        "right": {"x": "1", "y": "2.1", "px": "2.2.1", "py": "2.2.2.1"},
        "top": {"x": "1", "y": "2.1", "px": "2.2.1", "py": "2.2.2"},
        "left": {"x": "1", "y": "2.1", "px": "2.2.1", "py": "2.2.2"},
    }
    proj = projections[cap][factor]
    if witnesses[name]:
        assert cap == "top" and witnesses[name] in "RS" and witnesses[name] != label
        outer = "FE" + label
        pt = witnesses[name]
        return (f"by\n      have ht := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance"
                f" {shared.args(outer+pt)} (by decide) {shared.triangle_inside(outer,pt)}\n"
                f"      change 3 * (93/1000 : ℝ) ≤ sarea (f,1) (1,e) (X {i}) at ht\n"
                f"      rw [sarea_swap₁₂] at ht\n"
                f"      have hf := (top_costs_of_clearance p.anchors (p.square {i}) {hyp} ht).{proj}\n"
                "      norm_num [eval_coordinate, physical, s] at hf ⊢\n"
                "      linarith only [hf]")
    return (f"by\n      have hf := ({cap}_costs p {i} {hyp}).{proj}\n"
            "      norm_num [eval_coordinate, physical, s] at hf ⊢\n"
            "      linarith only [hf]")


def render_geometry(node, signs, model, special_proof=None):
    ident = node["id"]
    box = "." + shared.BOXES[node["kind"]]
    names = factor_names(node)
    uses_sign = any(key.startswith(("T_", "C_", "Q_", "S_", "M_", "DX_", "DY_")) or node["witnesses"].get(key) for key in names) or box == ".narrow"
    lines = [
        f"theorem geometry{ident} (q : Placement a h b c e f X{' ' + model if model else ''})",
        "    (hP : InLowerSupportCell a h b c (X 0) ." + ("II" if box == ".central" else "I") + ")",
        "    (hQ : InLowerSupportCell a h b c (X 1) .II)",
        f"    ({'hs' if uses_sign else '_hs'} : AllHold (SFact.Holds W) signs{ident}) : False := by",
        "  have p := q.lower",
    ]
    need_sums = any(key.startswith(("up_", "low_")) for key in names)
    need_floor = need_sums or "Vlow" in names
    if box == ".narrow":
        lines.extend([f"  have hB := {shared.triangle_inside('BCP','Q')}",
                      "  have hbox := p.narrow_box hP hQ hB"])
        if need_floor or "Ratio_lo" in names or "Ratio_hi" in names:
            cols = ["hfloor" if need_floor else "-", "hratio" if "Ratio_lo" in names else "-",
                    "hratio'" if "Ratio_hi" in names else "-", "-"]
            lines.append("  obtain ⟨" + ",".join(cols) + "⟩ := p.narrow_constraints hP hB")
    elif box == ".central":
        lines.append("  have hbox := p.central_box hP hQ")
        if need_floor or "Product" in names:
            names_use = ("hfloor'" if need_floor else "-") + ", " + ("hprod" if "Product" in names else "-")
            lines += [f"  obtain ⟨{names_use}⟩ := central_support_area_closed p.anchors p.square",
                      "    p.clearance (by decide) p.lowerP p.lowerQ hP hQ"]
            if need_floor:
                lines.append("  have hfloor := hfloor'.le")
    else:
        lines.append("  have hbox := p.mixed_box hP hQ")
        if need_floor:
            lines += ["  have hfloor := mixed_support_area p.anchors p.clearance (by decide)",
                      "    p.lowerP p.lowerQ hP hQ"]
    if need_sums:
        lines.append(f"  have hsums := p.diagonal_sums {box} (by norm_num [Box.rho]; exact hfloor)")
    if "Px" in names or "Py" in names:
        lines += ["  have hmix := mixed_coordinate_constraints p.anchors p.clearance",
                  "    0 (p.lower_open 0 p.lowerP) hP"]
    lines.extend([f"  apply {ident}_false (unitCoordinates {box} z) (unitCoordinates_mem hbox)",
                  f"  simp only [factors{ident}, List.forall_mem_cons]"])
    for key in names:
        proof = special_proof(key, box, signs, node) if special_proof else None
        if proof is None:
            if key in {"Right_support", "Top_pair"} or key.startswith(("right_", "top_", "left_")):
                proof = render_cap_proof(key, node["witnesses"])
            else:
                proof = shared.render_factor(key, box, signs, node["witnesses"])
        lines.extend(["  refine ⟨?_, ?_⟩", "  · exact " + proof])
    lines.append("  exact List.forall_mem_nil _")
    return "\n".join(lines)


def table_header():
    return shared.HEADER.replace("N6_TWO_LOWER_SIDE_TABLES", "N6_TWO_LOWER_CAPS_TABLES").replace(
        "namespace Heilbronn.Ten.SixBoundary.TwoLowerSide", f"namespace {NAMESPACE}").replace(
        "open Cert Cert.Expr", "open Cert Cert.Expr TwoLowerSide")


def row_header(table):
    return shared.ROW_HEADER.format(tables=f"public import {NAMESPACE}.{table}").replace(
        "public import Heilbronn.Ten.SixBoundary.TwoLowerSide.TraceData",
        f"public import {NAMESPACE}.TraceData\npublic import {NAMESPACE}.CapBounds").replace(
        "two-lower side-cap leaf factors", "mixed exterior factors").replace(
        "namespace Heilbronn.Ten.SixBoundary.TwoLowerSide", f"namespace {NAMESPACE}").replace(
        "open Cert.Expr Cover SignTrace", "open Cert.Expr Cover SignTrace TwoLowerSide")


def render_closure(node, signs, location, mode):
    return shared.render_closure(node, signs, location, mode).replace(
        "X .left)", f"X {MODELS[location]})").replace(
        "(startingSigns .left", f"(startingSigns {MODELS[location]}").replace(
        "replay_sound p.noncollinear hall", "applyTrace_sound hall")


def render_root(location, mode, nodes, summary):
    return shared.render_root(location, mode, nodes, summary).replace(
        "X .left)", f"X {MODELS[location]})").replace(
        "p.mixed_", "p.lower.mixed_")


def main():
    summary, nodes = read_manuscript()
    DATA.mkdir(parents=True, exist_ok=True)
    rows, traces, geometry, closures = [], [], [], []
    total_terms = total_steps = 0
    for root in ROOTS:
        location, case = root.split("/")
        if location == "TT":
            continue
        set_locations(location)
        mixed = case.startswith("M")
        node = nodes[summary[root][0]]
        assert node["parent"] == "ROOT" and "terms" in node and not node["squares"]
        signs = initial("mixed" if mixed else "central")
        for tok in node["assumptions"]:
            put(signs, tok[:3], 1 if tok[-1] == "+" else -1)
        for step in node["steps"]:
            replay(signs, step)
        total_terms += len(node["terms"])
        total_steps += len(node["steps"])
        model = MODELS[location]
        rows.append(render_arithmetic(node, signs))
        traces.append(render_trace(node, model, mixed))
        geometry.append(render_geometry(node, signs, model))
        closures.append(render_closure(node, signs, location, case))
    assert (len(rows), total_terms, total_steps) == (24, 619, 941)

    trace_header = shared.TRACE_HEADER.replace(
        "public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Signs", f"public import {NAMESPACE}.Signs").replace(
        "The 107 nodes of the printed orientation tree", "The 941 Plücker deductions in the mixed exterior rows").replace(
        "namespace Heilbronn.Ten.SixBoundary.TwoLowerSide", f"namespace {NAMESPACE}")
    shared.write(OUTPUT / "TraceData.lean", trace_header + "\n" + "\n\n".join(traces) + FOOTER)

    batches = []
    for start in range(0, len(rows), 4):
        number = start // 4 + 1
        table, geom = f"Tables{number:02}", f"GeometryRows{number:02}"
        batches.append(f"public import {NAMESPACE}.{geom}")
        shared.write(OUTPUT / f"{table}.lean", table_header() + "\n" + "\n\n".join(rows[start:start+4]) + FOOTER)
        shared.write(OUTPUT / f"{geom}.lean", row_header(table) + "\n" +
                     "\n\n".join(geometry[start:start+4]) + "\n\nend" + FOOTER)

    assembly_header = shared.ASSEMBLY_HEADER.replace(
        "public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Rows",
        "\n".join(batches)).replace(
        "namespace Heilbronn.Ten.SixBoundary.TwoLowerSide", f"namespace {NAMESPACE}").replace(
        "open Cover SignTrace", "open Cover SignTrace TwoLowerSide")
    roots = [render_root(loc, mode, nodes, summary) for loc in MODELS for mode in ("central", "mixed")]
    shared.write(OUTPUT / "Assembly.lean", assembly_header + "\n" + "\n\n".join(closures + roots) + "\n\nend" + FOOTER)


if __name__ == "__main__":
    main()
