#!/usr/bin/env python3
"""Transcribe the exact six-contact hull ledgers and their case tree into Lean."""

from collections import defaultdict
from itertools import combinations
import re

import port_n10_two_lower_side as shared
import port_n10_two_lower_caps as caps
import port_n10_two_lower_top as top
from check_n6_exact_hull import ROOTS, read_manuscript
from n6_hull_geometry import HALVES, canonical, get, initial, put, replay

OUTPUT = caps.OUTPUT.with_name("ExactHull")
DATA = caps.DATA.with_name("ExactHull")
NAMESPACE = "Heilbronn.Ten.SixBoundary.ExactHull"
FOOTER = f"\n\nend {NAMESPACE}\n"


def initial_order(root):
    anchors = "ABCEFH"
    triples = [("".join(t),1) for t in combinations(anchors,3)]
    edges = [a+b for a,b in zip(anchors,anchors[1:]+anchors[:1])]
    placement = [(edge+point,1) for point in "PQRS" for edge in edges]
    diagonal = [("HCP",-1),("HCQ",-1),("HCR",1),("HCS",1),
                ("ACP",1),("ACQ",1),("HBP",-1 if root.startswith("M") else 1),("HBQ",1)]
    cross = [(anchor+l+u,sign) for l in "PQ" for u in "RS" for anchor,sign in [("H",1),("C",-1)]]
    return triples+placement+diagonal+cross


def stated_fact(step):
    match step:
        case ["plu", _, word, sign]:
            return word,int(sign)
        case ["via" | "hullvia", point, _, edge, sign]:
            return edge+point,int(sign)
        case ["chord", _, _, edge, point]:
            return edge+point,1
        case _:
            raise ValueError(step)


def use_indexed_signs(source, facts):
    locations = {}
    for index,(word,sign) in enumerate(facts):
        locations.setdefault(canonical(word,sign),index)

    def proof(labels, sign):
        word = "".join(shared.LABELS[int(i)] for i in labels)
        index = locations[canonical(word, 1 if sign == "true" else -1)]
        return f"(sign_at_index hs {index} ({','.join(labels)}) {sign} (by decide +kernel))"

    direct = r"\(show OrientHolds (true|false) \(Bracket.eval W \((\d+),(\d+),(\d+)\)\) from Bracket.read_sound hs \(by decide \+kernel\)\)"
    source = re.sub(direct,lambda m: proof(m.groups()[1:],m[1]),source)
    test = r"\(triangleTests_sound \(a := (\d+)\) \(b := (\d+)\) \(c := (\d+)\) \(x := (\d+)\) hs \(by decide \+kernel\)\)"

    def triangle(m):
        a,b,c,x = m.groups()
        return "⟨" + ", ".join(proof((i,j,x),"true") for i,j in ((a,b),(b,c),(c,a))) + "⟩"

    source = re.sub(test,triangle,source)
    return source.replace("have hB := ⟨", "have hB : InTriangle (X 1) (b,0) (c,0) (X 0) := ⟨")


def factor(name, box, signs, node):
    if name in {"Qlow", "Qup"}:
        if name == "Qup":
            return f"1 - (coordinate {box} 5 - coordinate {box} 3) * (coordinate {box} 2 - coordinate {box} 4) - k (8*s)"
        return f"coordinate {box} 5 * coordinate {box} 2 - coordinate {box} 0 * coordinate {box} 1 - k (8*s)"
    if name.startswith("Q_") and name.endswith("_4"):
        assert name == "Q_ACEH_4"
        return f"quadFactor {box} {shared.args('ACEH')} (5927/500)"
    if name.startswith("M_"):
        assert name == "M_ACE_SRP_con"
        return " + ".join(f"determinant {box} {shared.args(word)}" for word in ("APR", "CSP", "ERS")) + " - k ((2427/500)*s)"
    if name.startswith("S_"):
        word = name.split("_")[1]
        assert not any(set(word) <= set(half) for half in HALVES.values())
    return top.factor(name, box, signs, node)


def render_arithmetic(node, signs):
    ident = node["id"]
    box = ".weakMixed" if node["kind"] == "M0" else "." + shared.BOXES[node["kind"]]
    names = caps.factor_names(node)
    indices = {name: i for i,name in enumerate(names)}
    entries = [f"{weight} " + " ".join(map(str,sorted(indices[key] for key in term.split("*"))))
               for weight,term in node["terms"]]
    shared.write(DATA/f"{ident}.txt","\n".join(entries)+"\n")
    return "\n".join([
        f"def factors{ident} : List Expr := [",
        *[f"  {factor(name,box,signs,node)}{',' if i+1<len(names) else ']'} -- {name}"
          for i,name in enumerate(names)],
        "",
        f"private def terms{ident} : List (ℤ × List ℕ) :=",
        f'  term_rows% "../../Data/ExactHull/{ident}.txt"',
        "",
        f"/-- The {len(entries)} terms printed at {ident} give the contradiction. -/",
        f"theorem {ident}_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)",
        f"    (h : ∀ E ∈ factors{ident}, 0 ≤ E.eval z) : False :=",
        f"  TableCertificate.row_false factors{ident} terms{ident} (by decide +kernel) z hz h",
    ])


def special_proof(name, box, signs, node):
    if name.startswith("T_"):
        word,sg = name[2:5],name[-1] == "+"
        return (f"triangleFactor_nonneg p {box} {shared.args(word)} (by decide) (by decide) (by decide)"
                f" {shared.flag(sg)} {shared.proof_sign(word,1 if sg else -1)}")
    if name in {"Qlow", "Qup"}:
        lemma = "lower_area_bound" if name == "Qlow" else "upper_area_bound"
        return (f"by\n      have hf := q.{lemma}\n"
                "      norm_num [eval_coordinate, physical, s] at hf ⊢\n"
                "      linarith only [hf]")
    if name == "Q_ACEH_4":
        return "\n".join([
            "by",
            f"      have hf := aceh_cost p {shared.triangle_inside('AEH','P')} {shared.triangle_inside('AEH','S')}",
            "        " + " ".join(shared.hull_tests("ACEH",point) for point in "QR"),
            "      simp only [quadFactor, eval_minus, eval_plus, eval_k]",
            f"      rw [{shared.eval_tri(box, 'ACE')}, {shared.eval_tri(box, 'AEH')}]",
            "      norm_num [s] at hf ⊢",
            "      linarith only [hf]",
        ])
    if name == "M_ACE_SRP_con":
        mesh = [shared.triangle_inside(tri,pt)
                for tri,pt in [('ACE','R'),('ACR','P'),('CER','S'),('EAP','R'),
                               ('CEP','S'),('EAS','R'),('ACS','P')]]
        return "\n".join([
            "by",
            f"      have hf := connector_cost p {shared.args('ACESRP')} (by decide) {shared.proof_sign('ACE',1)}",
            "        ⟨" + ", ".join(f"Or.inl {h}" for h in mesh) + "⟩",
            "      simp only [eval_minus, eval_plus, eval_k]",
            f"      rw [{', '.join(shared.eval_tri(box, word) for word in ('APR','CSP','ERS'))}]",
            "      norm_num [s] at hf ⊢",
            "      linarith only [hf]",
        ])
    return top.special_proof(name,box,signs,node)


def render_geometry(node, signs):
    weak = node["kind"] == "M0"
    canonical = node | {"kind": "M1"} if weak else node
    source = caps.render_geometry(canonical,signs,None,special_proof)
    for box_proof in ("central_box","mixed_box","narrow_box","diagonal_sums"):
        source = source.replace(f"p.{box_proof}",f"q.{box_proof}")
    if weak:
        source = source.replace(".mixed",".weakMixed").replace("q.weakMixed_box","q.weak_mixed_box")
        source = source.replace("  have hfloor := mixed_support_area p.anchors p.clearance (by decide)\n"
                                "    p.lowerP p.lowerQ hP hQ",
                                "  have hfloor : (837/1000 : ℝ) ≤ h*c :=\n"
                                "    (by norm_num : (837/1000 : ℝ) ≤ 1510413/1780000).trans\n"
                                "      (mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ)")
    source = source.replace("Box.rho, s", "Box.rho, Box.baseline, TwoLowerSide.Box.rho, s")
    source = source.replace("norm_num [Box.rho]", "norm_num [Box.rho, Box.baseline, TwoLowerSide.Box.rho]")
    return source.replace("Box.lower, Box.upper, s]", "Box.lower, Box.upper, Box.baseline,\n"
                          "        TwoLowerSide.Box.lower, TwoLowerSide.Box.upper, s]")


def render_trace(node, signs, root):
    ident = node["id"]
    parent = node["parent"]
    source = (f"startingSigns {shared.flag(root.startswith('M'))}" if parent == "ROOT"
              else f"signs{parent}")
    assumptions = ", ".join(shared.fact(tok[:3],tok[-1]=="+") for tok in node["assumptions"])
    deductions = []
    for step in node["steps"]:
        match step:
            case ["plu", labels, target, sign]:
                encoded = f".basic (.plucker ⟨{shared.tuple_indices(labels)}⟩ ({shared.fact(target,int(sign)>0)}))"
            case ["via", point, triangle, edge, sign]:
                triangle = shared.orientation(triangle,signs)
                if int(sign) < 0:
                    edge = edge[::-1]
                encoded = f".basic (.via ⟨{shared.tuple_indices(triangle+point+edge)}⟩)"
            case ["hullvia", point, "HABC", edge, "1"]:
                assert point in {"P","Q"}
                assert all(get(signs,e+point)==1 for e in ("HA","AC","CH"))
                assert all(get(signs,edge+c)==1 for c in "HAC")
                encoded = f".basic (.via ⟨{shared.tuple_indices('HAC'+point+edge)}⟩)"
            case ["chord", "ABCEFH", "PR", "AE", "R"]:
                assert all(get(signs,v+"RP")==1 for v in "ACE")
                assert get(signs,"ACR")==get(signs,"CER")==1
                encoded = f".cut ⟨{shared.tuple_indices('AECRP')},true⟩"
            case _:
                raise ValueError(step)
        deductions.append(encoded)
        replay(signs,step)
    listed = " []" if not deductions else "\n  [" + ",\n   ".join(deductions) + "]"
    return "\n".join([
        f"def assumptions{ident} : List SFact := [{assumptions}]",
        "",
        f"def initial{ident} : List SFact := assumptions{ident} ++ {source}",
        "",
        f"def deductions{ident} : List TopDeduction :={listed}",
        "",
        f"def signs{ident} : List SFact := (deductions{ident}.reverse.map TopDeduction.fact) ++ initial{ident}",
        "",
        f"theorem trace{ident}_checked : topReplay initial{ident} deductions{ident} = some signs{ident} := by",
        "  decide +kernel",
    ])


def render_four(node, signs):
    kind, outer, points = node["exclusion"]
    assert kind == "four"
    ident = node["id"]
    outer = shared.orientation(outer,signs)
    return "\n".join([
        f"theorem geometry{ident} (p : TwoLowerSide.LowerData a h b c e f X)",
        f"    (hs : AllHold (SFact.Holds W) signs{ident}) : False :=",
        f"  four_false p {shared.args(outer+points)} (by decide)",
        "    " + " ".join(shared.triangle_inside(outer,point) for point in points),
    ])


def render_closure(node, signs, root):
    ident = node["id"]
    rs_split = node.get("split") == ["rs"]
    is_four = node.get("exclusion",[""])[0] == "four"
    core = node | {"exclusion": ["cluster"]} if is_four else node
    if rs_split:
        # The common formatter produces the premises for an ordinary terminal row.
        core = node | {"terms": []}
    source = (shared.render_closure(core,signs,"II",root).replace("X .left)","X)")
              .replace("(startingSigns .left ","(startingSigns ")
              .replace("replay_sound p.noncollinear","topReplay_sound p.noncollinear")
              .replace(f"exact geometry{ident} p hs",f"exact geometry{ident} p.lower hs")
              .replace(f"private theorem complete{ident}",f"theorem complete{ident}"))
    if not rs_split:
        return source

    def finish(word):
        chosen = "".join(ch for ch in "CEF" if word[ch+"RS"][0] > 0)
        target = node["children"].get(chosen)
        if target:
            return [f"exact complete{target} p hP hQ hs sHRS sCRS sERS sFRS"]
        return shared.solve_word("HCEF","RS",word,signs,True)

    source = source.replace("    : False := by", "    (sHRS : OrientHolds false (Bracket.eval W (1,8,9))) : False := by")
    assembled = source.removesuffix(f"  exact geometry{ident} p hP hQ hs")
    assert assembled != source
    return assembled + "\n".join(shared.split_signs(
        [ch+"RS" for ch in "CEF"],"  ",finish,{"HRS":(-1,"sHRS")}))


def render_roots(mode, nodes, summary):
    summary = {"II/"+k:v for k,v in summary.items()}
    source = shared.render_root("II",mode,nodes,summary).replace("X .left)","X)").replace("p.mixed_","p.lower.mixed_")
    source = source.replace("    : False := by","    (hRS : OrientHolds false (Bracket.eval W (1,8,9))) : False := by")
    for value in summary.values():
        ident = value[0]
        if nodes[ident].get("split") == ["rs"]:
            lines = source.splitlines()
            for k,line in enumerate(lines):
                if f"exact complete{ident} " in line:
                    lines[k] += " hRS"
            source = "\n".join(lines)
    if " hRS" not in source.split(":= by",1)[1]:
        source = source.replace("(hRS :", "(_hRS :")
    return source


def main():
    summary,nodes = read_manuscript()
    DATA.mkdir(parents=True,exist_ok=True)
    traces,closures = defaultdict(list),defaultdict(list)
    rows, geometry, geometric_leaves = [],[],[]
    trace_indices = {}
    total_terms = total_steps = 0

    def visit(ident, inherited, inherited_order, root):
        nonlocal total_terms,total_steps
        node = nodes[ident]
        signs = dict(inherited)
        for tok in node["assumptions"]:
            put(signs,tok[:3],1 if tok[-1]=="+" else -1)
        traces[root].append(render_trace(node,signs,root))
        trace_indices[ident] = ROOTS.index(root) + 1
        total_steps += len(node["steps"])
        assumptions = [(tok[:3],1 if tok[-1] == "+" else -1) for tok in node["assumptions"]]
        order = [stated_fact(step) for step in reversed(node["steps"])] + assumptions + inherited_order

        if "terms" in node:
            rows.append(render_arithmetic(node,signs))
            geometry.append(use_indexed_signs(render_geometry(node,signs),order))
            total_terms += len(node["terms"])
        if "exclusion" in node:
            if node["exclusion"][0] == "four":
                geometric_leaves.append(render_four(node,signs))
            else:
                assert node["exclusion"][0] == "cluster"
                geometric_leaves.append(shared.render_cluster(node,signs).replace(
                    "{u : Side} (p : Placement a h b c e f X u)", "(p : TwoLowerSide.LowerData a h b c e f X)"))
        for child in node.get("children",{}).values():
            visit(child,signs,order,root)
        closures[root].append(render_closure(node,signs,root))

    for root in ROOTS:
        visit(summary[root][0],initial("central" if root.startswith("C") else "mixed"),initial_order(root),root)
    assert (len(rows),sum(map(len,traces.values())),len(geometric_leaves),total_terms,total_steps) == (290,686,229,44924,4388)

    trace_header = shared.TRACE_HEADER.replace(
        "public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Signs",
        f"public import {NAMESPACE}.Signs\npublic import Heilbronn.Ten.SixBoundary.TwoLowerCaps.LineCut").replace(
        "The 107 nodes of the printed orientation tree", "The printed orientation tree for one lower-line root").replace(
        "namespace Heilbronn.Ten.SixBoundary.TwoLowerSide",f"namespace {NAMESPACE}").replace(
        "open Cover SignTrace","open Cover SignTrace\nopen TwoLowerCaps (TopDeduction topReplay)")
    trace_imports = []
    for k,root in enumerate(ROOTS,1):
        name = f"TraceData{k:02}"
        trace_imports.append(f"public import {NAMESPACE}.{name}")
        shared.write(OUTPUT/f"{name}.lean",trace_header+"\n"+"\n\n".join(traces[root])+FOOTER)
    shared.write(OUTPUT/"TraceData.lean","module\n\n"+"\n".join(trace_imports)+"\n")

    table_header = shared.HEADER.replace("N6_TWO_LOWER_SIDE_TABLES","N6_EXACT_HULL").replace(
        "TwoLowerSide.Factors","ExactHull.Factors").replace(
        "namespace Heilbronn.Ten.SixBoundary.TwoLowerSide",f"namespace {NAMESPACE}")
    row_header = shared.ROW_HEADER.replace(
        "public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Costs",f"public import {NAMESPACE}.Costs").replace(
        "public import Heilbronn.Ten.SixBoundary.TwoLowerSide.TraceData",f"public import {NAMESPACE}.TraceData").replace(
        "namespace Heilbronn.Ten.SixBoundary.TwoLowerSide",f"namespace {NAMESPACE}").replace(
        "two-lower side-cap leaf factors","exact-hull leaf factors").replace(
        "open Cert.Expr Cover SignTrace","open Cert.Expr Cover SignTrace\nopen TwoLowerSide (physical vertices triangleTests_sound)\nopen TwoLowerTop (three_quad_cost)")
    def needed_traces(proofs):
        identities = {proof.split()[1].removeprefix("geometry") for proof in proofs}
        indices = sorted({trace_indices[ident] for ident in identities})
        return "\n".join(f"public import {NAMESPACE}.TraceData{i:02}" for i in indices)

    proof_modules = {}
    for start in range(0,len(rows),6):
        number = start//6+1
        table, geom = f"Tables{number:02}",f"GeometryRows{number:02}"
        shared.write(OUTPUT/f"{table}.lean",table_header+"\n"+"\n\n".join(rows[start:start+6])+FOOTER)
        proofs = geometry[start:start+6]
        proof_modules.update({proof.split()[1]: geom for proof in proofs})
        header = row_header.format(tables=f"public import {NAMESPACE}.{table}")
        header = header.replace(f"public import {NAMESPACE}.TraceData", needed_traces(proofs))
        shared.write(OUTPUT/f"{geom}.lean",header+"\n"+"\n\n".join(proofs)+"\n\nend"+FOOTER)
    for start in range(0,len(geometric_leaves),25):
        name=f"GeometricLeaves{start//25+1:02}"
        proofs = geometric_leaves[start:start+25]
        proof_modules.update({proof.split()[1]: name for proof in proofs})
        header = row_header.format(tables="").replace("\nopen TwoLowerTop (three_quad_cost)","")
        header = header.replace(f"public import {NAMESPACE}.TraceData", needed_traces(proofs))
        shared.write(OUTPUT/f"{name}.lean",header+"\n"+"\n\n".join(proofs)+"\n\nend"+FOOTER)
    assembly_header = shared.ASSEMBLY_HEADER.replace(
        "public import Heilbronn.Ten.SixBoundary.TwoLowerSide.LowerLines",
        f"public import {NAMESPACE}.Setting").replace(
        "public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Rows",f"public import {NAMESPACE}.Rows").replace(
        "namespace Heilbronn.Ten.SixBoundary.TwoLowerSide",f"namespace {NAMESPACE}").replace(
        "open Cover SignTrace","open Cover SignTrace\nopen TwoLowerSide (vertices no_alternation)\nopen TwoLowerCaps (topReplay_sound)")
    root_imports=[]
    for k,root in enumerate(ROOTS,1):
        name=f"Root{k:02}"
        root_imports.append(f"public import {NAMESPACE}.{name}")
        proof = "\n\n".join(closures[root])
        modules = sorted({proof_modules[v] for v in re.findall(r"exact (geometryN\d+)",proof)})
        imports = "\n".join(f"public import {NAMESPACE}.{module}" for module in modules)
        header = assembly_header.replace(f"public import {NAMESPACE}.Rows",imports)
        shared.write(OUTPUT/f"{name}.lean",header+"\n"+proof+"\n\nend"+FOOTER)
    root_header = assembly_header.replace(f"public import {NAMESPACE}.Rows","\n".join(root_imports))
    roots=[render_roots(mode,nodes,summary) for mode in ("central","mixed")]
    shared.write(OUTPUT/"Assembly.lean",root_header+"\n"+"\n\n".join(roots)+"\n\nend"+FOOTER)


if __name__ == "__main__":
    main()
