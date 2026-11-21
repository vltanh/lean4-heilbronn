#!/usr/bin/env python3
"""Transcribe a seven-contact side-line class and its checked sign deductions."""

from argparse import ArgumentParser
from itertools import combinations, product
import re

from port_n10_top_three_five import (
    HAND, TEN, fact, factor as top_factor, labels, manuscript as signs, orientation,
    plucker_trace, tree, truth, tuple_of,
)
import check_n7_side_bc_fg as bottom
import check_n7_side_ah_de as vertical
MODULE = "Heilbronn.Ten.SevenBoundary.SingleExterior"


def initial(start, length):
    inside = {(start + k) % 8 for k in range(length)}
    hull = [(t, 1) for t in combinations(range(8), 3)]
    line = [((i, 8, 9), 1 if i in inside else -1) for i in range(8)]
    heptagon = [((5, 7, p), 1) for p in (8, 9)]
    crossing = [(start-1) % 8, start, (start+length-1) % 8, (start+length) % 8]
    chords = [
        ((i, j, p), 1) for i, j in product(range(8), repeat=2) if i != j
        if all(k in (i, j) or ((i < j < k) or (j < k < i) or (k < i < j)) for k in crossing)
        for p in (8, 9)
    ]
    short = [
        ((i, (i+3) % 8, 9 if i in inside else 8), 1)
        for i in range(8) if (i in inside) != ((i+3) % 8 in inside)
    ]
    return hull + line + heptagon + chords + short


def cyclic(vertices):
    return [vertices[k:] + vertices[:k] for k in range(len(vertices))]


def arc_trace(known):
    steps = []
    long_triangles = ("AEF", "BEF", "ABE", "ABF", "CDG", "CGH", "CDH", "DGH")
    while True:
        for rule, t, sg in plucker_trace(known):
            steps.append(f".plucker ⟨{','.join(map(str, rule))}⟩ ({fact(t,sg)})")
        added = False
        for mesh in ("ABEF", "CDGH"):
            v = list(labels(mesh))
            if not all(signs.inside(known,v,p) for p in (8,9)):
                continue
            for i,j,k,l in cyclic(v)[:2]:
                s0,s1 = signs.get(known,(i,8,9)), signs.get(known,(k,8,9))
                if not s0 or s0 != -s1:
                    continue
                new0 = signs.put(known,(i,k,8),-s0)
                new1 = signs.put(known,(i,k,9),s0)
                if new0 or new1:
                    steps.append(f".diagonal ⟨{i},{j},{k},{l},{truth(s0)}⟩")
                    added = True
        for word in long_triangles:
            for i,j,k in cyclic(list(labels(word))):
                for p,q in ((8,9),(9,8)):
                    if not signs.inside(known,[i,j,k],p):
                        continue
                    if signs.get(known,(i,j,q)) or not all(signs.get(known,t)>0 for t in ((j,k,q),(k,i,q))):
                        continue
                    assert signs.put(known,(i,j,q),-1)
                    steps.append(f".capacity ⟨{i},{j},{k},{str(p==8).lower()}⟩")
                    added = True
        if not added:
            return steps


def factor(token, known, paper):
    if match := re.fullmatch(r"([RS])([A-H]{4})_([A-H]{2})",token):
        q = labels(match[2])
        i,j = labels(match[3])
        assert all(signs.inside(known,list(q),p) for p in (8,9)), token
        assert all(signs.get(known,(x,y,8))*signs.get(known,(x,y,9)) == -1 for x,y in ((q[0],q[2]),(q[1],q[3]))), token
        return f".spread {tuple_of(q)} {i} {j} {truth(signs.get(known,(i,j,8)))} {str(match[1]=='S').lower()}"
    if token in {"ELK", "ERK"}:
        ears = ("ABC", "ABH") if token == "ELK" else ("BCD", "CDE")
        witnesses = [(t,p) for t in ears for p in (8,9) if signs.inside(known,list(labels(t)),p)]
        assert witnesses, token
        ear, p = witnesses[0]
        return f".occupiedEar .{ear} {p}"
    if token in {"SUP", "UABCD", "UCDEF", "UEFGH", "UGHAB", "UBR"}:
        return f".{token}"
    if token in {"PAIR_BL", "PAIR_BR"}:
        return ".pair" + token[5:]
    if token.startswith("EAR_"):
        return f".triangleCap {tuple_of(labels(token[4:]))} (121/250)"
    if match := re.fullmatch(r"U([A-H]{3})",token):
        return f".triangleCap {tuple_of(labels(match[1]))} (69/100)"
    if match := re.fullmatch(r"Q1_([A-HOP]{4})",token):
        quad = labels(match[1])
        people = [i for i in (8,9) if i not in quad and signs.inside(known,list(quad),i)]
        assert len(people) == 1, token
        assert all(signs.get(known,t) == 1 for t in combinations(quad,3))
        return f".quadOne {tuple_of(quad)} {people[0]}"
    if match := re.fullmatch(r"F5_([A-H]{5})_([XY])", token):
        t = labels(match[1])
        idx = 1 if match[2] == "X" else 3
        bound = paper.triangle_upper()[tuple(sorted((t[0],t[idx],t[4])))]
        return ".chain ![" + ",".join(map(str,t)) + f"] {'false' if idx == 1 else 'true'} ({bound.numerator}/{bound.denominator})"
    if token.startswith("SQ"):
        den, (constant, *coefficients) = paper.SQUARES[token]
        numbers = ",".join(map(str,coefficients))
        return f".square {den} ({constant}) [{numbers}]"
    return top_factor(token, known)


def module(name, imports, doc):
    return "\n".join([
        "module", "",
        *[f"public import {MODULE}.{x}" for x in imports], "", f"/-! {doc} -/", "",
        "@[expose] public section", "", f"namespace {MODULE}.{name}", "",
        "open ArcFactors (Factor)",
        "open Cover SignTrace",
        "", "set_option maxRecDepth 16384", "set_option maxHeartbeats 0", "",
    ])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--vertical", action="store_true", help="transcribe AH/DE instead of BC/FG")
    args = parser.parse_args()
    if args.vertical:
        family, edges, source, manuscript, start = "VerticalSideLine", "AH/DE", "N7_SIDE_AH_DE.md", vertical, 4
    else:
        family, edges, source, manuscript, start = "BottomSideLine", "BC/FG", "N7_SIDE_BC_FG.md", bottom, 2
    output = TEN / "SevenBoundary" / "SingleExterior" / family
    data = TEN / "Data" / family
    text = (HAND / source).read_text()
    expected = dict(re.findall(r"^\| (R\d+) \| (\d+) \| -\d+/\d+ \|$", text, re.M))
    rows = list(manuscript.ROWS)
    assert rows == list(expected)
    paths = [
        (i, [orientation(token) for token in manuscript.ROWS[name][1].split(",")])
        for i,name in enumerate(rows)
    ]
    data.mkdir(parents=True, exist_ok=True)
    output.mkdir(parents=True, exist_ok=True)
    tight = {row: bool(manuscript.ranges(row)[3]) for row in rows} if args.vertical else {}
    tree_code = module(family, ["ArcTrace"], f"Exhaustive sign branches for the {edges} line class.").replace(
        "open ArcFactors (Factor)\n",""
    )
    tree_code += f"""
abbrev Split := {{t : Bracket //
  t.1 < 10 ∧ t.2.1 < 10 ∧ t.2.2 < 10 ∧ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2}}

def signTree : Cover.Tree Split :=
  {tree(paths)}

def pathFacts : Fin {len(rows)} → List SFact := ![
  """
    tree_code += ",\n  ".join("["+", ".join(fact(t,sg) for t,sg in path)+"]" for _,path in paths) + "]\n"
    if args.vertical:
        tree_code += f"\ndef tight : Fin {len(rows)} → Bool := ![" + ", ".join(str(tight[row]).lower() for row in rows) + "]\n"
    (output / "Tree.lean").write_text(tree_code + f"\nend {MODULE}.{family}\n")
    sections = re.findall(r"^### Row (\w+)\n(.*?)(?=^### Row |\Z)", text, re.M | re.S)
    for batch in range(0,len(sections),5):
        k = 1 + batch//5
        code = module(family, [f"{family}.Factors", "ArcTrace"],
            f"Printed sums from the {edges} line class, rows {batch+1} through {min(batch+5,len(rows))}.")
        code = code.replace("\n\n/-!", "\nmeta import Heilbronn.Common.DataReader\n\n/-!",1)
        for name,body in sections[batch:batch+5]:
            products = re.findall(r"^\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*([^ |]+)\s*\|", body, re.M)
            assert len(products) == int(expected[name])
            assert [int(i) for i,_,_ in products] == list(range(1,len(products)+1))
            known = {}
            for t,sg in initial(start,4) + paths[rows.index(name)][1]:
                signs.put(known,t,sg)
            trace = arc_trace(known)
            terms = [(int(weight), word.split("*")) for _,weight,word in products]
            names = sorted({token for _,tokens in terms for token in tokens})
            index = {token: i for i,token in enumerate(names)}
            (data / f"{name}.txt").write_text(
                "".join(str(w)+" "+" ".join(str(index[token]) for token in tokens)+"\n"
                        for w,tokens in terms)
            )
            fs = ",\n  ".join(factor(token,known,manuscript) for token in names)
            box = f" {str(tight[name]).lower()}" if args.vertical else ""
            config = f"(coord{box}) (affine{box})" if box else "coord affine"
            coord_check = f"(unitCoordinates{box} z)"
            code += f"""
def trace{name} : List ArcStep := [
  """ + ",\n  ".join(trace) + f"""]

def factors{name} : List Factor := [
  {fs}]

private def terms{name} : List (ℤ × List ℕ) := term_rows% "../../../Data/{family}/{name}.txt"

theorem row{name}_false {{z : ℕ → ℝ}} (hz : Box{box} z)
    (hf : ∀ f ∈ factors{name}, 0 ≤ (f.expr {config}).eval {coord_check}) : False := by
  apply TableCertificate.row_false (factors{name}.map (Factor.expr {config})) terms{name}
    (by decide +kernel) _ (unit_mem hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm
"""
        (output / f"Tables{k:02}.lean").write_text(code + f"\nend {MODULE}.{family}\n")
    imports = [f"{family}.Tables{i+1:02}" for i in range((len(rows)+4)//5)]
    if args.vertical:
        imports.append(f"{family}.Tree")
    code = module(family, imports, f"The {len(rows)} checked polynomial rows for the {edges} line class.")
    for var,typ in [("trace","List ArcStep"),("factors","List Factor")]:
        code += f"def {var} : Fin {len(rows)} → {typ} := ![" + ", ".join(var + row for row in rows) + "]\n\n"
    box = " (tight row)" if args.vertical else ""
    config = f"(coord{box}) (affine{box})" if box else "coord affine"
    code += f"""theorem false_of_factors (row : Fin {len(rows)}) {{z : ℕ → ℝ}} (hz : Box{box} z)
    (hf : ∀ f ∈ factors row, 0 ≤ (f.expr {config}).eval (unitCoordinates{box} z)) : False := by
  fin_cases row
"""
    code += "".join(f"  · exact row{name}_false hz hf\n" for name in rows)
    (output / "Tables.lean").write_text(code + f"\nend {MODULE}.{family}\n")


if __name__ == "__main__":
    main()
