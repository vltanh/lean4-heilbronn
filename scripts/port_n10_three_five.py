#!/usr/bin/env python3
"""Transcribe the seven three-vertex arcs in both height orders."""

from fractions import Fraction
import re

from port_n10_side_line import arc_trace, factor, initial
from port_n10_top_three_five import HAND, TEN, fact, labels, manuscript as signs, orientation, tree

import check_n7_three_five_lower_height as lower
import check_n7_three_five_upper_height as upper

MODULE = "Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive"


def header(scope, imports, description, data=False):
    modules = [f"public import {name}" for name in imports]
    if data:
        modules.append("meta import Heilbronn.Common.DataReader")
    return "\n".join([
        "module", "", *modules, "", f"/-! {description} -/", "",
        "@[expose] public section", "", f"namespace {MODULE}.{scope}", "",
        "open Cover SignTrace", "open ArcFactors (Factor)", "",
        "set_option maxRecDepth 16384", "set_option maxHeartbeats 0", "",
    ])


def boolean(value):
    return str(bool(value)).lower()


def row_details(paper, name, projected):
    _, top, _, people = paper.ranges(name)
    person = "none" if not people else "(some " + boolean(people[0] == 8) + ")"
    arc = name[:3] if projected else paper.ROWS[name][0]
    refine = not projected and paper.ROWS[name][2] == "chain"
    r = Fraction(220,251)
    return f"⟨{labels(arc)[0]},{boolean(projected)},{person},{boolean(refine)},{boolean(top[10]==r)},{boolean(top[12]==r)}⟩"


def main(paper, height, projected):
    directory = "Projected" if projected else "Lower"
    target = TEN / "SevenBoundary" / "SingleExterior" / "ThreeFive" / directory
    data = TEN / "Data" / "ThreeFive" / directory
    target.mkdir(parents=True, exist_ok=True)
    data.mkdir(parents=True, exist_ok=True)
    source = (HAND / f"N7_THREE_FIVE_{height}_HEIGHT.md").read_text()
    expected = dict(re.findall(r"^\| (\w+) \| (\d+) \| -\d+/\d+ \|$",source,re.M))
    sections = re.findall(r"^### Row (\w+)\n(.*?)(?=^### Row |\Z)",source,re.M|re.S)
    rows = [name for name,_ in sections]
    assert set(rows) == set(paper.ROWS), (len(rows),len(paper.ROWS))
    paths = []
    starts = []
    for row in rows:
        start, path = (row[:3],paper.ROWS[row]) if projected else paper.ROWS[row][:2]
        starts.append(labels(start)[0])
        paths.append([orientation(token) for token in path.split(",")])
    for start,path in ((row[:3],path) for row,path in paper.GEOMETRIC.items()) if projected else (
        (start,path) for start,path,_ in paper.GEOMETRIC
    ):
        starts.append(labels(start)[0])
        paths.append([orientation(token) for token in path.split(",")])
    count = len(rows)
    leaves = len(paths)
    code = header(directory, ["Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace",
        f"{MODULE}.Factors"], f"The seven sign trees in the {height.lower()} height order.")
    code += """abbrev Split := {t : Bracket //
  t.1 < 10 ∧ t.2.1 < 10 ∧ t.2.2 < 10 ∧ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2}

def signTree (start : Fin 8) : Cover.Tree Split :=
  match start.val with
"""
    for start in range(8):
        if start != 5:
            code += f"  | {start} => " + tree([(i,p) for i,p in enumerate(paths) if starts[i]==start],"    ") + "\n"
    code += "  | _ => .closed 0\n"
    code += f"\ndef rowStart : Fin {leaves} → Fin 8 := ![" + ", ".join(map(str,starts)) + "]\n"
    code += f"\ndef pathFacts : Fin {leaves} → List SFact := ![\n  "
    code += ",\n  ".join("["+", ".join(fact(t,sg) for t,sg in path)+"]" for path in paths) + "]\n"
    (target / "Tree.lean").write_text(code + f"\nend {MODULE}.{directory}\n")
    for batch in range(0,count,5):
        k = 1+batch//5
        code = header(directory, [f"{MODULE}.Factors","Heilbronn.Ten.SevenBoundary.SingleExterior.ArcTrace"],
            f"Printed three-vertex arc sums, rows {batch+1} through {min(batch+5,count)}.", True)
        for i,(name,body) in enumerate(sections[batch:batch+5],batch):
            products = re.findall(r"^\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*([^ |]+)\s*\|",body,re.M)
            assert [int(i) for i,_,_ in products] == list(range(1,len(products)+1))
            if name in expected:
                assert len(products) == int(expected[name])
            known = {}
            for t,sg in initial(starts[i],3) + paths[i]:
                signs.put(known,t,sg)
            proof = arc_trace(known)
            terms = [(int(w),p.split("*")) for _,w,p in products]
            assert terms and all(w > 0 for w,_ in terms)
            fs = sorted({token for _,tokens in terms for token in tokens})
            indexes = {token: i for i,token in enumerate(fs)}
            (data / f"{name}.txt").write_text(
                "".join(str(w) + " " + " ".join(str(indexes[token]) for token in tokens) + "\n"
                        for w,tokens in terms))
            factors = ",\n  ".join(factor(token,known,paper) for token in fs)
            code += f"""
def chart{name} : Chart := {row_details(paper,name,projected)}

def trace{name} : List ArcStep := [
  """ + ",\n  ".join(proof) + f"""]

def factors{name} : List Factor := [
  {factors}]

private def terms{name} : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/ThreeFive/{directory}/{name}.txt"

theorem row{name}_false {{z : ℕ → ℝ}} (hz : chart{name}.Box z)
    (hf : ∀ f ∈ factors{name}, 0 ≤ (f.expr chart{name}.coord chart{name}.affine).eval (chart{name}.unitCoordinates z)) :
    False := by
  apply TableCertificate.row_false (factors{name}.map (Factor.expr chart{name}.coord chart{name}.affine)) terms{name}
    (by decide +kernel) _ (Chart.unit_mem (by decide +kernel) hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm
"""
        (target / f"Tables{k:02}.lean").write_text(code + f"\nend {MODULE}.{directory}\n")
    code = header(directory, [f"{MODULE}.{directory}.Tables{i+1:02}" for i in range((count+4)//5)],
        f"The {count} printed polynomial rows in the {height.lower()} height order.")
    for v,t in (("chart","Chart"),("trace","List ArcStep"),("factors","List Factor")):
        code += f"def {v} : Fin {count} → {t} := ![" + ", ".join(v+name for name in rows) + "]\n\n"
    code += f"""theorem false_of_factors (row : Fin {count}) {{z : ℕ → ℝ}} (hz : (chart row).Box z)
    (h : ∀ f ∈ factors row, 0 ≤ (f.expr (chart row).coord (chart row).affine).eval ((chart row).unitCoordinates z)) :
    False := by
  fin_cases row
"""
    code += "".join(f"  · exact row{name}_false hz h\n" for name in rows)
    (target / "Tables.lean").write_text(code + f"\nend {MODULE}.{directory}\n")
    print(f"{directory}: {count} printed rows, {leaves-count} sign contradictions")


if __name__ == "__main__":
    main(upper,"UPPER",True)
    main(lower,"LOWER",False)
