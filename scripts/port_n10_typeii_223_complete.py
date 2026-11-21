#!/usr/bin/env python3
"""Transcribe the eighteen printed Type II (2, 2, 3) central-point rows."""

from fractions import Fraction
import re

from port_n10_u3_three_side import ROOT

SOURCE = ROOT / "n10" / "hand" / "TYPE_II_223_COMPLETE.md"
MODULE = "Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.Complete"
NAMESPACE = "Heilbronn.Ten.AdjacentCorners.TwoTwoThree.Complete"
TABLE = ROOT / (MODULE.replace(".", "/") + "/Tables.lean")
DATA = ROOT / "Heilbronn/Ten/Data/TypeII223Complete"
LABELS = "DEBH FCPXY".replace(" ", "")


def factor(name):
    if re.fullmatch(r"L\d+", name) and int(name[1:]) <= 37:
        return f".affine {int(name[1:])}"
    if name == "EBHcap":
        return ".bridgeCap"
    match = re.fullmatch(rf"([+-])([{LABELS}]{{3}})(?:o([0-9/]+))?", name)
    if match:
        sign, labels, threshold = match.groups()
        assert len(set(labels)) == 3
        indices = " ".join(str(LABELS.index(c)) for c in labels)
        floor = Fraction(threshold or "1")
        scalar = str(floor.numerator) if floor.denominator == 1 else f"({floor.numerator} / {floor.denominator})"
        return f".triangle {'true' if sign == '+' else 'false'} {indices} {scalar}"
    raise ValueError(f"unrecognized factor {name}")


def rows():
    text = SOURCE.read_text()
    summary = text.split("## 7.", 1)[1].split("### Row 1", 1)[0]
    counts = {int(n): (box, int(terms))
              for n, box, terms in re.findall(r"^\| (\d+) \| ([A-I]) \| (\d+) \|", summary, re.M)}
    pattern = r"^### Row (\d+)\s*(.*?)(?=^### Row |^## |\Z)"
    for row, body in re.findall(pattern, text, re.M | re.S):
        entries = []
        for weight, product in re.findall(r"\|\s*(\d+)\s*\|\s*`([^`]+)`(?=\s*\|)", body):
            terms = product.split("*")
            assert int(weight) > 0 and len(terms) <= 3
            entries.append((int(weight), terms))
        box, count = counts[int(row)]
        assert len(entries) == count, (row, len(entries), count)
        yield int(row), box, entries


def render(row, box, entries):
    names = sorted({term for _, terms in entries for term in terms})
    index = {name: i for i, name in enumerate(names)}
    (DATA / f"Row{row}.txt").write_text(
        "".join(f"{weight} {' '.join(str(i) for i in sorted(index[n] for n in terms))}\n"
                for weight, terms in entries))
    factors = ",\n".join(f"  {factor(name)}" for name in names)
    return f'''/-- Printed row {row}, on box {box}. -/
def names{row} : List Factor := [
{factors}]

def factors{row} : List Expr := names{row}.map (Factor.expression {ord(box) - ord("A")})

private def products{row} : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII223Complete/Row{row}.txt"

/-- The {len(entries)} weighted products in row {row} rule out its geometric premises. -/
theorem row{row}_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors{row}, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors{row} products{row} (by decide +kernel) z hz h
'''


def main():
    source = list(rows())
    assert [row for row, _, _ in source] == list(range(1, 19))
    DATA.mkdir(parents=True, exist_ok=True)
    names = ", ".join(f"names{row}" for row, _, _ in source)
    boxes = ", ".join(str(ord(box) - ord("A")) for _, box, _ in source)
    branches = "\n".join(f"  · exact row{row}_false z hz h" for row, _, _ in source)
    TABLE.write_text(f"""module

public import {MODULE}.Factors
meta import Heilbronn.Common.DataReader

/-! The eighteen polynomial rows of {SOURCE.name}. -/

@[expose] public section

namespace {NAMESPACE}

open Cert

set_option maxRecDepth 16384
set_option maxHeartbeats 0

"""
        + "\n".join(render(*data) for data in source)
        + f'''
/-- Factor names in the eighteen printed rows. -/
def rowNames : Fin 18 → List Factor := ![{names}]

/-- The box index of each printed row, where box A is zero. -/
def rowBox : Fin 18 → Fin 9 := ![{boxes}]

/-- Any printed row rules out its full collection of geometric premises. -/
theorem row_false (i : Fin 18) (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (pos : ∀ a ∈ rowNames i, 0 ≤ (a.expression (rowBox i)).eval z) : False := by
  have h : ∀ e ∈ (rowNames i).map (Factor.expression (rowBox i)), 0 ≤ e.eval z := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact pos a ha
  fin_cases i
{branches}

end {NAMESPACE}
''')


if __name__ == "__main__":
    main()
