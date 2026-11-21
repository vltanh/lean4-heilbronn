#!/usr/bin/env python3
"""Transcribe the same-top-cap rows of N6_TWO_LOWER_CAPS_TABLES.md into Lean."""

import port_n10_two_lower_caps as mixed
from port_n10_two_lower_side import (
    ASSEMBLY_HEADER, TRACE_HEADER, args, bracket, fact, flag, orientation,
    proof_sign, render_cluster, solve_word, split_signs, tuple_indices, write,
)
from check_n6_two_lower_caps import ROOTS, read_manuscript
from n6_exterior_geometry import get, initial, put, replay, set_locations

OUTPUT = mixed.OUTPUT
NAMESPACE = mixed.NAMESPACE
FOOTER = mixed.FOOTER
MODEL = ".topTop"
HULL = "HABCEF"
TOP_WORDS = ("-++++-", "--+++-", "---++-", "----+-", "-----+")


def render_trace(node, signs, mixed_root):
    ident = node["id"]
    source = (f"startingSigns {MODEL} {flag(mixed_root)}"
              if node["parent"] == "ROOT" else f"signs{node['parent']}")
    assumptions = ", ".join(fact(tok[:3], tok[-1] == "+") for tok in node["assumptions"])
    steps = []
    for step in node["steps"]:
        match step:
            case ["plu", labels, target, sign]:
                expression = f".basic (.plucker ⟨{tuple_indices(labels)}⟩ ({fact(target, int(sign) > 0)}))"
            case ["via", point, triangle, edge, sign]:
                triangle = orientation(triangle, signs)
                if int(sign) < 0:
                    edge = edge[::-1]
                expression = f".basic (.via ⟨{tuple_indices(triangle+point+edge)}⟩)"
            case ["chord", "ABCEFH", pair, edge, point]:
                assert point == pair[0]
                a, b = edge
                c = {"AE": "C", "FB": "H"}[edge]
                assert get(signs,a+c+point) == get(signs,c+b+point) == 1
                sides = [get(signs,i+pair) for i in a+b+c]
                assert len(set(sides)) == 1 and sides[0] != 0
                expression = f".cut ⟨{tuple_indices(a+b+c+pair)},{flag(sides[0] > 0)}⟩"
            case _:
                raise ValueError(step)
        steps.append(expression)
        replay(signs, step)
    listed = "[]" if not steps else "\n  [" + ",\n   ".join(steps) + "]"
    return "\n".join([
        f"def assumptions{ident} : List SFact := [{assumptions}]",
        "",
        f"def initial{ident} : List SFact := assumptions{ident} ++ {source}",
        "",
        f"def deductions{ident} : List TopDeduction :={listed if steps else ' ' + listed}",
        "",
        f"def signs{ident} : List SFact := (topReplay initial{ident} deductions{ident}).getD []",
        "",
        f"theorem trace{ident}_checked : topReplay initial{ident} deductions{ident} = some signs{ident} := by",
        "  decide +kernel",
    ])


def render_top_words():
    lines = [
        "theorem Placement.top_words (p : Placement a h b c e f X .topTop)",
        f"    (sh : OrientHolds false (Bracket.eval W {bracket('HRS')})) :",
    ]
    for j, word in enumerate(TOP_WORDS):
        props = " ∧ ".join(f"OrientHolds {flag(sg == '+')} (Bracket.eval W {bracket(ch+'RS')})"
                           for ch, sg in zip(HULL[1:], word[1:]))
        lines += [f"    ({props})" + (" ∨" if j < 4 else " := by")]
    lines += ["  have hs : AllHold (SFact.Holds W) anchorSigns := anchorSigns_hold p.lower.anchors",
              "  have hp := p.separates",
              "  change Bracket.eval W (4,8,9) * Bracket.eval W (5,8,9) < 0 at hp"]

    def finish(branch):
        v = "".join("+" if branch[ch+"RS"][0] > 0 else "-" for ch in HULL)
        if v in TOP_WORDS:
            j = TOP_WORDS.index(v)
            proof = "Or.inr (" * j
            tail = ")" * j
            if j < 4:
                proof += "Or.inl "
            props = "⟨" + ",".join(branch[ch+"RS"][1] for ch in HULL[1:]) + "⟩"
            return [f"exact {proof}{props}{tail}"]
        if v[-1] == v[-2]:
            lemma = "mul_nonneg" if v[-1] == "+" else "mul_nonneg_of_nonpos_of_nonpos"
            return [f"exact ((not_lt_of_ge ({lemma} sERS.le sFRS.le)) hp).elim"]
        return ["exfalso", *solve_word(HULL, "RS", branch, initial("central"))]
    lines += split_signs([ch+"RS" for ch in HULL[1:]], "  ", finish, {"HRS": (-1,"sh")})
    return "\n".join(lines)


def render_closure(node, lower):
    ident = node["id"]
    mode = "I" if lower.startswith("M") else "II"
    parent = node["parent"]
    source = f"(startingSigns .topTop {flag(mode == 'I')})" if parent == "ROOT" else f"signs{parent}"
    cluster = "exclusion" in node
    hP, hQ = ("_hP","_hQ") if cluster else ("hP","hQ")
    lines = [
        f"private theorem complete{ident} (p : Placement a h b c e f X .topTop)",
        f"    ({hP} : InLowerSupportCell a h b c (X 0) .{mode})",
        f"    ({hQ} : InLowerSupportCell a h b c (X 1) .II)",
        f"    (past : AllHold (SFact.Holds W) {source})",
    ]
    for tok in node["assumptions"]:
        lines.append(f"    (g{tok[:3]} : OrientHolds {flag(tok[-1] == '+')} (Bracket.eval W {bracket(tok[:3])}))")
    facts = ", ".join(f"Bracket.fact_intro {bracket(tok[:3])} {flag(tok[-1] == '+')} g{tok[:3]}"
                      for tok in node["assumptions"])
    lines += ["    : False := by",
              f"  have hall : AllHold (SFact.Holds W) initial{ident} := by",
              "    intro q hq",
              "    rcases List.mem_append.mp hq with hnew | hold",
              f"    · simp only [assumptions{ident},List.mem_cons,List.not_mem_nil,or_false] at hnew",
              "      rcases hnew with " + " | ".join(["rfl"] * len(node["assumptions"])),
              f"      exacts [{facts}]",
              "    · exact past q hold",
              f"  have hs := topReplay_sound p.noncollinear hall trace{ident}_checked"]
    if cluster:
        lines.append(f"  exact geometry{ident} p.lower hs")
    elif "terms" in node:
        lines.append(f"  exact geometry{ident} p hP hQ hs")
    elif node["split"][0] == "sign":
        word = node["split"][1]
        lines += split_signs([word], "  ", lambda br: [
            f"exact complete{node['children'][word + ('+' if br[word][0] > 0 else '-')]} p hP hQ hs {br[word][1]}"])
    else:
        assert node["split"] == ["top"]
        ptn = "⟨sa,sb,sc,se,sf⟩"
        lines.append("  rcases p.top_words gHRS with " + " | ".join([ptn] * len(TOP_WORDS)))
        lines += [f"  · exact complete{node['children'][HULL+word]} p hP hQ hs gHRS sa sb sc se sf"
                  for word in TOP_WORDS]
    return "\n".join(lines)


def render_root(case, nodes, summary):
    central = case == "central"
    names = {tuple((tok[:3], 1 if tok[-1] == "+" else -1) for tok in nodes[value[0]]["assumptions"][:-1]): value[0]
             for root, value in summary.items() if root.startswith("TT/" + ("C" if central else "M"))}
    pairs = {"APQ": (1 if central else -1,"sa"), "BPQ": (1 if central else -1,"sb"),
             "HPQ": (-1 if central else 1,"sh")}
    lines = [
        f"theorem rootsTT{case} (p : Placement a h b c e f X .topTop)",
        f"    (hP : InLowerSupportCell a h b c (X 0) .{'II' if central else 'I'})",
        "    (hQ : InLowerSupportCell a h b c (X 1) .II)",
    ]
    if central:
        lines += [f"    ({name} : OrientHolds {flag(sg > 0)} (Bracket.eval W {bracket(word)}))"
                  for word,(sg,name) in pairs.items()]
    lines += [f"    (ht : OrientHolds false (Bracket.eval W {bracket('HRS')})) : False := by"]
    if not central:
        lines += ["  obtain ⟨sh,sb⟩ := p.lower.mixed_line_ends hP hQ",
                  "  have sa := p.lower.mixed_left_negative hP hQ"]
    lines.append(f"  have hs := startingSigns_hold (mixed := {flag(not central)}) p hP hQ")

    def finish(branch):
        words = tuple(ch+"PQ" for ch in "ABCHEF")
        target = names.get(tuple((w,branch[w][0]) for w in words))
        if target:
            evidence = " ".join(branch[w][1] for w in words)
            return [f"exact complete{target} p hP hQ hs {evidence} ht"]
        return solve_word(HULL, "PQ", branch, initial(case))
    lines += split_signs([ch+"PQ" for ch in "CEF"], "  ", finish, pairs)
    return "\n".join(lines)


def main():
    summary, nodes = read_manuscript()
    mixed.DATA.mkdir(parents=True, exist_ok=True)
    rows, traces, geometry, closures, clusters = [], [], [], [], []
    total_terms = total_steps = 0

    def visit(ident, inherited, lower):
        nonlocal total_terms, total_steps
        node = nodes[ident]
        signs = dict(inherited)
        for token in node["assumptions"]:
            put(signs,token[:3],1 if token[-1] == "+" else -1)
        traces.append(render_trace(node,signs,lower.startswith("M")))
        total_steps += len(node["steps"])
        if "terms" in node:
            assert not node["squares"]
            rows.append(mixed.render_arithmetic(node,signs))
            geometry.append(mixed.render_geometry(node,signs,MODEL))
            total_terms += len(node["terms"])
        if "exclusion" in node:
            assert node["exclusion"][0] == "cluster"
            clusters.append(render_cluster(node,signs).replace(
                "{u : Side} (p : Placement a h b c e f X u)", "(p : LowerData a h b c e f X)"))
        for child in node.get("children",{}).values():
            visit(child,signs,lower)
        closures.append(render_closure(node,lower))

    set_locations("TT")
    for root in ROOTS:
        loc,lower = root.split("/")
        if loc == "TT":
            visit(summary[root][0],initial("central" if lower.startswith("C") else "mixed"),lower)
    assert (len(rows),len(traces),total_terms,total_steps,len(clusters)) == (30,41,4815,310,2)

    trace_header = TRACE_HEADER.replace(
        "public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Signs", f"public import {NAMESPACE}.LineCut").replace(
        "The 107 nodes of the printed orientation tree", "The 41 nodes of the same-top-cap orientation tree").replace(
        "namespace Heilbronn.Ten.SixBoundary.TwoLowerSide", f"namespace {NAMESPACE}")
    write(OUTPUT / "TopTraceData.lean", trace_header + "\n" + "\n\n".join(traces) + FOOTER)

    batches = []
    for start in range(0,len(rows),4):
        number = start//4+1
        table, geom = f"TopTables{number:02}", f"TopRows{number:02}"
        batches.append(f"public import {NAMESPACE}.{geom}")
        write(OUTPUT / f"{table}.lean", mixed.table_header() + "\n" +
              "\n\n".join(rows[start:start+4]) + FOOTER)
        header = mixed.row_header(table).replace(".TraceData", ".TopTraceData").replace(".CapBounds", ".TopGeometry")
        write(OUTPUT / f"{geom}.lean", header + "\n" +
              "\n\n".join(geometry[start:start+4]) + "\n\nend" + FOOTER)
    header = mixed.row_header("TopGeometry").replace(".TraceData", ".TopTraceData").replace(
        f"\npublic import {NAMESPACE}.CapBounds", "")
    write(OUTPUT / "TopClusters.lean", header + "\n" + "\n\n".join(clusters) + "\n\nend" + FOOTER)
    batches.append(f"public import {NAMESPACE}.TopClusters")
    assembly_header = ASSEMBLY_HEADER.replace(
        "public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Rows", "\n".join(batches)).replace(
        "namespace Heilbronn.Ten.SixBoundary.TwoLowerSide", f"namespace {NAMESPACE}").replace(
        "open Cover SignTrace", "open Cover SignTrace TwoLowerSide")
    roots = [render_root(mode,nodes,summary) for mode in ("central","mixed")]
    proof = [render_top_words(),*closures,*roots]
    write(OUTPUT / "TopAssembly.lean", assembly_header + "\n" + "\n\n".join(proof) + "\n\nend" + FOOTER)


if __name__ == "__main__":
    main()
