#!/usr/bin/env python3
"""Transcribe the nine printed rows of the quadrilateral capacity theorem."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
HAND = ROOT / "n10" / "hand"
sys.path.insert(0, str(HAND))

from check_quadrilateral_three import LABELS, ROWS, get, read_rows, signs

OUTPUT = ROOT / "Heilbronn" / "Ten" / "Hulls" / "QuadrilateralThree" / "Tables.lean"
DATA = ROOT / "Heilbronn" / "Ten" / "Data" / "QuadrilateralThree"


def boolean(value):
    return "true" if value else "false"


def factor(name, row):
    pattern = ROWS[row][0]
    if name.startswith("L"):
        return f"affineFactor .{pattern} {int(name[1:])}"
    if name.startswith("C_"):
        _, word, count = name.split("_")
        vertices = [LABELS.index(letter) for letter in word]
        positive = len(vertices) == 4 or get(signs(row)[0], vertices) == 1
        return (f"occupancyFactor .{pattern} {vertices} "
                f"{boolean(positive)} {int(count)}")
    vertices = " ".join(str(LABELS.index(letter)) for letter in name[:3])
    return f"triangleFactor .{pattern} {boolean(name[3] == '+')} {vertices}"


def render(row, entries):
    factors = sorted({name for product, _ in entries for name in product.split("*")})
    indices = {name: i for i, name in enumerate(factors)}
    lines = []
    for product, weight in entries:
        indices_in_term = sorted(indices[name] for name in product.split("*"))
        lines.append(f"{weight} " + " ".join(map(str, indices_in_term)))
    DATA.mkdir(parents=True, exist_ok=True)
    (DATA / f"{row}.txt").write_text("\n".join(lines) + "\n")
    return "\n".join([
        f"/-- The factors in the manuscript's row {row}. -/",
        f"def factors{row} : List Expr := [",
        *[f"  {factor(name, row)}{',' if i + 1 < len(factors) else ']'} -- {name}"
          for i, name in enumerate(factors)],
        "",
        f"private def weights{row} : List (ℤ × List ℕ) :=",
        f'  term_rows% "../../Data/QuadrilateralThree/{row}.txt"',
        "",
        f"/-- The {len(entries)} printed terms in row {row} give a contradiction. -/",
        f"theorem row{row}_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)",
        f"    (h : ∀ e ∈ factors{row}, 0 ≤ e.eval z) : False :=",
        f"  TableCertificate.row_false factors{row} weights{row} (by decide +kernel) z hz h",
    ])


def main():
    rows = [(row, entries) for row, entries, _ in read_rows()]
    assert len(rows) == 9
    assert sum(len(entries) for _, entries in rows) == 139
    header = """module

public import Heilbronn.Ten.Hulls.QuadrilateralThree.Factors
meta import Heilbronn.Common.DataReader

/-! The nine sums printed in `n10/hand/QUADRILATERAL_THREE.md`. -/

@[expose] public section

namespace Heilbronn.Ten.QuadrilateralThree

open Cert

set_option maxRecDepth 8192
set_option maxHeartbeats 0
"""
    OUTPUT.write_text(header + "\n" + "\n\n".join(render(*row) for row in rows)
                      + "\n\nend Heilbronn.Ten.QuadrilateralThree\n")


if __name__ == "__main__":
    main()
