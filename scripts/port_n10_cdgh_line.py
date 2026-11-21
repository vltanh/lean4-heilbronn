#!/usr/bin/env python3
"""Transcribe the CD/GH line rows and propose checked Plücker deductions."""

from itertools import combinations
import re
from fractions import Fraction

from port_n10_top_three_five import (
    DATA as TOP_DATA,
    HAND,
    OUTPUT as TOP_TABLES,
    fact,
    factor as top_factor,
    labels,
    tuple_of,
    manuscript as signs,
    orientation,
    plucker_trace,
    tree,
)

import check_n7_cdgh_line as manuscript

DATA = TOP_DATA.with_name("OppositeCornerLine")
OUTPUT = TOP_TABLES.parent.with_name("OppositeCornerLine") / "Tables.lean"
FILE = HAND / "N7_CDGH_LINE.md"


def extras():
    cyclic = [((i, (i + 1) % 8, j), 1) for i in range(8) for j in (8, 9)]
    placement = [
        orientation(word) for word in (
            "FHO+", "FHP+", "DGO+", "DGP+", "HCO+", "HCP+",
            "CGO+", "CGP-", "DHO-", "DHP+", "FAP+",
        )
    ]
    return cyclic + placement


def base():
    hull = [(t, 1) for t in combinations(range(8), 3)]
    line = [((i, 8, 9), 1 if 3 <= i <= 6 else -1) for i in range(8)]
    return hull + line + extras()


def rational(number):
    return f"({number.numerator}/{number.denominator})"


def factor(token, known):
    if token == "SCDGH_CG":
        return ".strongCG"
    if token == "SCDGH_DH":
        return ".strongDH"
    if token in {"SUP", "UABCD", "UCDEF", "UEFGH", "UGHAB"}:
        return f".{token}"
    if token in {"PAIR_BL", "PAIR_BR"}:
        return ".pair" + token[5:]
    if token.startswith("EAR_"):
        return f".triangleCap {tuple_of(labels(token[4:]))} {rational(Fraction(121,250))}"
    if match := re.fullmatch(r"U([A-H]{3})",token):
        return f".triangleCap {tuple_of(labels(match[1]))} {rational(Fraction(69,100))}"
    if match := re.fullmatch(r"Q1_([A-HOP]{4})",token):
        quad = labels(match[1])
        inside = [i for i in (8,9) if i not in quad and signs.inside(known,list(quad),i)]
        assert len(inside) == 1, token
        assert all(signs.get(known,t) == 1 for t in combinations(quad,3))
        return f".quadOne {tuple_of(quad)} {inside[0]}"
    if match := re.fullmatch(r"F5_([A-H]{5})_([XY])", token):
        t = labels(match[1])
        idx = 1 if match[2] == "X" else 3
        bound = manuscript.triangle_upper()[tuple(sorted((t[0],t[idx],t[4])))]
        return ".chain ![" + ",".join(map(str,t)) + f"] {'false' if idx == 1 else 'true'} {rational(bound)}"
    if token.startswith("SQ"):
        den, (constant, *coefficients) = manuscript.SQUARES[token]
        numbers = ",".join(map(str,coefficients))
        return f".square {den} ({constant}) [{numbers}]"
    return top_factor(token, known)


def main():
    text = FILE.read_text()
    expected = dict(re.findall(r"^\| (R\d+[a-c]?) \| (\d+) \| -\d+/\d+ \|$", text, re.M))
    DATA.mkdir(parents=True, exist_ok=True)
    rows = list(manuscript.ROWS)
    assert rows == list(expected)
    paths = [
        (i, [orientation(token) for token in manuscript.ROWS[name][1].split(",")])
        for i, name in enumerate(rows)
    ]
    blocks = ["""module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine.Factors
meta import Heilbronn.Common.DataReader

/-! The eighteen fixed CD/GH line sums and their sign branches. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine

open Cover SignTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 0

abbrev Split := {t : Bracket //
  t.1 < 10 ∧ t.2.1 < 10 ∧ t.2.2 < 10 ∧ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2}

def signTree : Cover.Tree Split :=
  """ + tree(paths) + "\n",
        "def extraSigns : List SFact := [\n  " +
        ",\n  ".join(fact(t, sg) for t, sg in extras()) + "]\n",
        "def pathFacts : Fin 18 → List SFact := ![\n  " +
        ",\n  ".join("[" + ", ".join(fact(t, sg) for t, sg in path) + "]"
                     for _, path in paths) + "]\n",
    ]
    for name, body in re.findall(r"^### Row (\w+)\n(.*?)(?=^### Row |\Z)", text, re.M | re.S):
        products = re.findall(r"^\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*([^ |]+)\s*\|", body, re.M)
        assert len(products) == int(expected[name])
        assert all(int(weight) > 0 for _, weight, _ in products)
        assert [int(i) for i, _, _ in products] == list(range(1, len(products) + 1))
        row = rows.index(name)
        terms = [(int(weight), product.split("*")) for _, weight, product in products]
        names = sorted({token for _, tokens in terms for token in tokens})
        index = {token: i for i, token in enumerate(names)}
        known = {}
        for t, sg in base() + paths[row][1]:
            signs.put(known, t, sg)
        trace = plucker_trace(known)
        (DATA / f"{name}.txt").write_text(
            "".join(f"{weight} " + " ".join(str(index[token]) for token in tokens) + "\n"
                    for weight, tokens in terms)
        )
        blocks.append(f"def trace{name} : List (Plucker × SFact) := [\n  " +
                      ",\n  ".join(f"(⟨{','.join(map(str, rule))}⟩, {fact(t, sg)})"
                                    for rule, t, sg in trace) + "]\n")
        factors = ",\n  ".join(factor(token, known) for token in names)
        blocks.append(f"""def factors{name} : List Factor := [
  {factors}]

private def terms{name} : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/OppositeCornerLine/{name}.txt"

theorem row{name}_false {{z : ℕ → ℝ}} (hz : Box z)
    (hf : ∀ f ∈ factors{name}, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factors{name}.map Factor.expr) terms{name}
    (by decide +kernel) _ (unit_mem hz)
  intro e he
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp he
  exact hf f hm
""")
    for var, typ in [("trace", "List (Plucker × SFact)"), ("factors", "List Factor")]:
        blocks.append(f"def {var} : Fin 18 → {typ} := ![" + ", ".join(var + name for name in expected) + "]\n")
    blocks.append("end Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine\n")
    OUTPUT.write_text("\n".join(blocks))


if __name__ == "__main__":
    main()
