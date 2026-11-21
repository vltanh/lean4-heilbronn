#!/usr/bin/env python3
"""Transcribe the AB/EF line rows and propose checked Plücker deductions."""

from itertools import combinations
import re

from port_n10_top_three_five import (
    DATA as TOP_DATA,
    HAND,
    OUTPUT as TOP_TABLES,
    fact,
    factor as top_factor,
    labels,
    manuscript as signs,
    orientation,
    plucker_trace,
    tree,
)

import check_n7_corner_line as manuscript

DATA = TOP_DATA.with_name("CornerLine")
OUTPUT = TOP_TABLES.parent.with_name("CornerLine") / "Tables.lean"
FILE = HAND / "N7_CORNER_LINE.md"


def extras():
    cyclic = [((i, (i + 1) % 8, j), 1) for i in range(8) for j in (8, 9)]
    placement = [
        (labels(word), 1) for word in (
            "BEO", "EAO", "BFO", "FAO", "AEP", "FAP", "BEP", "FBP", "FHO", "FHP"
        )
    ]
    return cyclic + placement


def base():
    hull = [(t, 1) for t in combinations(range(8), 3)]
    line = [((i, 8, 9), 1 if i == 0 or i >= 5 else -1) for i in range(8)]
    return hull + line + extras()


def factor(token, known):
    if token in {"SUP", "ELK", "UABE", "UCDEF", "UGHAB"}:
        return f".{token}"
    if token in {"S_AE", "S_BF"}:
        return ".strong" + token[2:]
    return top_factor(token, known)


def main():
    text = FILE.read_text()
    expected = dict(re.findall(r"^\| (R\d+) \| (\d+) \| -\d+/\d+ \|$", text, re.M))
    DATA.mkdir(parents=True, exist_ok=True)
    paths = [
        (int(name[1:]) - 1, [orientation(token) for token in path.split(",")])
        for name, path in manuscript.ROWS.items()
    ]
    paths.append((18, [orientation(token) for token in ("ADO+", "BGO-", "CFP+", "EHP+")]))
    blocks = ["""module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine.Factors
meta import Heilbronn.Common.DataReader

/-! The eighteen fixed AB/EF line sums and the remaining projected-sign row. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine

open Cover SignTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 0

abbrev Split := {t : Bracket //
  t.1 < 10 ∧ t.2.1 < 10 ∧ t.2.2 < 10 ∧ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2}

def signTree : Cover.Tree Split :=
  """ + tree(paths) + "\n",
        "def extraSigns : List SFact := [\n  " +
        ",\n  ".join(fact(t, sg) for t, sg in extras()) + "]\n",
        "def pathFacts : Fin 19 → List SFact := ![\n  " +
        ",\n  ".join("[" + ", ".join(fact(t, sg) for t, sg in path) + "]"
                     for _, path in paths) + "]\n",
    ]
    for name, body in re.findall(r"^### Row (\w+)\n(.*?)(?=^### Row |\Z)", text, re.M | re.S):
        products = re.findall(r"^\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*([^ |]+)\s*\|", body, re.M)
        assert len(products) == int(expected[name])
        assert [int(i) for i, _, _ in products] == list(range(1, len(products) + 1))
        row = int(name[1:]) - 1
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
  term_rows% "../../../Data/CornerLine/{name}.txt"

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
    blocks.append("end Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine\n")
    OUTPUT.write_text("\n".join(blocks))


if __name__ == "__main__":
    main()
