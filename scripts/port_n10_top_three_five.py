#!/usr/bin/env python3
"""Transcribe the fixed top-arc rows and propose checked Plücker deductions."""

from itertools import combinations
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
HAND = ROOT / "n10" / "hand"
FILE = HAND / "N7_THREE_FIVE_TOP.md"
TEN = ROOT / "Heilbronn" / "Ten"
OUTPUT = TEN / "SevenBoundary" / "SingleExterior" / "TopThreeFive" / "Tables.lean"
DATA = TEN / "Data" / "TopThreeFive"

sys.path.insert(0, str(HAND))
import check_n7_three_five_top as manuscript


def labels(word):
    return tuple(manuscript.LABELS.index(ch) for ch in word)


def tuple_of(seq):
    return "(" + ",".join(map(str, seq)) + ")"


def fact(tri, sign):
    return f"orient {' '.join(map(str, tri))} {truth(sign)}"


def truth(sign):
    assert sign in (-1, 1)
    return "true" if sign == 1 else "false"


def orientation(token):
    return labels(token[:3]), 1 if token[-1] == "+" else -1


def base_extras():
    pairs = [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,0),(0,4),(5,7)]
    facts = [((a,b,j),1) for a,b in pairs for j in (8,9)]
    facts += [orientation(t) for t in ("AFO+","AFP-","DGO+","CHP-","AGP-","BGP-","BHP-","EHO+")]
    return facts


def base():
    facts = [(t,1) for t in combinations(range(8),3)]
    facts += [((i,8,9), -1 if i < 5 else 1) for i in range(8)]
    return facts + base_extras()


def plucker_trace(known):
    trace = []
    pending = True
    while pending:
        pending = False
        for pivot in range(10):
            for a,b,c,d in combinations((i for i in range(10) if i != pivot),4):
                terms = [
                    ((pivot,a,b),(pivot,c,d),1),
                    ((pivot,a,c),(pivot,b,d),-1),
                    ((pivot,a,d),(pivot,b,c),1),
                ]
                signs = [manuscript.get(known,l)*manuscript.get(known,r)*sg for l,r,sg in terms]
                for idx,(left,right,orientation) in enumerate(terms):
                    other1, other2 = signs[(idx+1)%3], signs[(idx+2)%3]
                    if signs[idx] or other1 == 0 or other1 != other2:
                        continue
                    lsign, rsign = manuscript.get(known,left), manuscript.get(known,right)
                    if lsign == 0 and rsign == 0:
                        continue
                    result,sign = ((right,-other1*orientation*lsign) if lsign else
                                   (left,-other1*orientation*rsign))
                    if manuscript.put(known,result,sign):
                        trace.append(((pivot,a,b,c,d),result,sign))
                        pending = True
    return trace


def factor(token, signs):
    if token.startswith("L"):
        return f".affine {token[1:]}"
    if token[-1] in "+-":
        b,sg = orientation(token)
        assert manuscript.get(signs,b) == sg
        return f".tri {tuple_of(b)} {truth(sg)}"
    if match := re.fullmatch(r"C([A-H]{3})_([12])",token):
        vertices = labels(match[1])
        inside = [i for i in (8,9) if manuscript.inside(signs,list(vertices),i)]
        assert len(inside) >= int(match[2])
        return (f".triOne {tuple_of(vertices)} {inside[0]}" if match[2] == "1" else
                f".triTwo {tuple_of(vertices)}")
    if token.startswith("Q"):
        return f".quadBoth {tuple_of(labels(token[1:]))}"
    if token.startswith("R") and "_" in token:
        quad, diag = token[1:].split("_")
        i,j = labels(diag)
        sg = manuscript.get(signs,(i,j,8))
        return f".spread {tuple_of(labels(quad))} {i} {j} {truth(sg)}"
    if token.startswith("P_"):
        return f".{token[2:]}"
    assert token in {"EP","EL","ER","SUPK","UABCD","UEFGH","UBR","UAEF","UBEF"}, token
    return f".{token}"


def tree(rows, indent="  "):
    if len(rows) == 1 and not rows[0][1]:
        return ".closed " + str(rows[0][0])
    (bracket,_) = rows[0][1][0]
    assert all(path and path[0][0] == bracket for _,path in rows)
    sub = [[(row,path[1:]) for row,path in rows if path[0][1] == sign] for sign in (-1,1)]
    return (f".node ⟨{tuple_of(bracket)}, by decide⟩ [\n" + indent +
            (",\n" + indent).join(tree(xs,indent+"  ") for xs in sub) + "]")


def main():
    text=FILE.read_text()
    expected = dict(re.findall(r"^\| (R\d+) \| (\d+) \| -\d+/\d+ \|$",text,re.M))
    DATA.mkdir(parents=True, exist_ok=True)
    paths = [(int(name[1:])-1,[orientation(t) for t in path.split(",")])
             for name,path in manuscript.ROWS.items()]
    blocks = ["""module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Factors
meta import Heilbronn.Common.DataReader

/-! The eleven fixed top-arc sums and their checked sign branches. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive

open Cover SignTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 0

abbrev Split := {t : Bracket //
  t.1 < 10 ∧ t.2.1 < 10 ∧ t.2.2 < 10 ∧ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2}

def signTree : Cover.Tree Split :=
  """ + tree(paths) + "\n",
      "def extraSigns : List SFact := [\n  "+",\n  ".join(fact(t,s) for t,s in base_extras())+"]\n",
      "def pathFacts : Fin 11 → List SFact := ![\n  " +
      ",\n  ".join("["+", ".join(fact(t,s) for t,s in path)+"]" for _,path in paths) + "]\n"]
    for name,body in re.findall(r"^### Row (\w+)\n(.*?)(?=^### Row |\Z)",text,re.M|re.S):
        products = re.findall(r"^\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*([^ |]+)\s*\|",body,re.M)
        assert len(products) == int(expected[name])
        assert [int(i) for i,_,_ in products] == list(range(1,len(products)+1))
        row=int(name[1:])-1
        terms=[(int(w),prod.split("*")) for _,w,prod in products]
        names=sorted({f for _,fs in terms for f in fs})
        index={f:i for i,f in enumerate(names)}
        known={}
        for t,s in base()+paths[row][1]:
            manuscript.put(known,t,s)
        trace=plucker_trace(known)
        assert all(manuscript.get(known,t)==s for t,s in manuscript.signs(name).items())
        (DATA/f"{name}.txt").write_text(
          "".join(str(w)+" "+" ".join(str(index[f]) for f in fs)+"\n" for w,fs in terms))
        blocks.append(f"def trace{name} : List (Plucker × SFact) := [\n  "+
                      ",\n  ".join(f"(⟨{','.join(map(str,p))}⟩, {fact(t,s)})" for p,t,s in trace)+"]\n")
        extra="true" if name=="R5" else "false"
        factors=",\n  ".join(factor(f,known) for f in names)
        blocks.append(f"""def factors{name} : List Factor := [
  {factors}]

private def terms{name} : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/TopThreeFive/{name}.txt"

theorem row{name}_false {{z : ℕ → ℝ}} (hz : Box {extra} z)
    (hf : ∀ f ∈ factors{name}, 0 ≤ (f.expr {extra}).eval (unitCoordinates {extra} z)) : False := by
  apply TableCertificate.row_false (factors{name}.map (Factor.expr {extra})) terms{name}
    (by decide +kernel) _ (unit_mem hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm
""")
    for var,typ in [("trace","List (Plucker × SFact)"),("factors","List Factor")]:
        blocks.append(f"def {var} : Fin 11 → {typ} := !["+ ", ".join(var+n for n in expected)+"]\n")
    blocks.append("end Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive\n")
    OUTPUT.write_text("\n".join(blocks))


if __name__ == "__main__":
    main()
