#!/usr/bin/env python3
"""Transcribe the five printed seven-contact upper cap rows."""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "n10" / "hand" / "N7_SAME_UPPER_CAP.md"
OUTPUT = ROOT / "Heilbronn" / "Ten" / "SevenBoundary" / "SameUpperCap" / "Tables.lean"
DATA = ROOT / "Heilbronn" / "Ten" / "Data" / "SameUpperCap"
LABELS = "ABCDEFGHX"


def factor(name):
    if name.startswith("L"):
        return f"affineFactor {int(name[1:])}"
    special = {"C_FGH": "capFactor", "EP": "endpointFactor", "EL": "leftEarFactor",
               "ER": "rightEarFactor", "SUP": "supportFactor"}
    if name in special:
        return special[name]
    assert re.fullmatch(r"[ABCDEFGHX]{3}[+-]", name)
    sign = "true" if name[-1] == "+" else "false"
    return f"triangleFactor {sign} " + " ".join(str(LABELS.index(letter)) for letter in name[:3])


def rows():
    source = SOURCE.read_text()
    for row in range(1, 6):
        section = source.split(f"### Row R{row}\n", 1)[1].split("\n### ", 1)[0]
        terms = re.findall(r"^\| (\d+) \| (\d+) \| ([A-Z0-9+*_\-]+) \|$", section, re.M)
        assert all(int(index) == i for i, (index, _, _) in enumerate(terms, 1))
        yield row, [(name, int(weight)) for _, weight, name in terms]


def render(row, terms):
    factors = sorted({name for product, _ in terms for name in product.split("*")})
    indices = {name: i for i, name in enumerate(factors)}
    lines = []
    for product, weight in terms:
        indices_in_term = sorted(indices[name] for name in product.split("*"))
        lines.append(f"{weight} " + " ".join(map(str, indices_in_term)))
    DATA.mkdir(parents=True, exist_ok=True)
    (DATA / f"R{row}.txt").write_text("\n".join(lines) + "\n")
    return "\n".join([
        f"/-- Factors in row R{row} of the manuscript. -/",
        f"def factorsR{row} : List Expr := [",
        *[f"  {factor(name)}{',' if i + 1 < len(factors) else ']'} -- {name}"
          for i, name in enumerate(factors)],
        "",
        f"private def weightsR{row} : List (ℤ × List ℕ) :=",
        f'  term_rows% "../../Data/SameUpperCap/R{row}.txt"',
        "",
        f"/-- The {len(terms)} printed terms in row R{row} give a contradiction. -/",
        f"theorem rowR{row}_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)",
        f"    (h : ∀ e ∈ factorsR{row}, 0 ≤ e.eval z) : False :=",
        f"  TableCertificate.row_false factorsR{row} weightsR{row} (by decide +kernel) z hz h",
    ])


def main():
    table = list(rows())
    assert [len(terms) for _, terms in table] == [113, 98, 99, 128, 85]
    header = """module

public import Heilbronn.Ten.SevenBoundary.SameUpperCap.Factors
meta import Heilbronn.Common.DataReader

/-! The five rational sums of `N7_SAME_UPPER_CAP.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SameUpperCap

open Cert

set_option maxRecDepth 8192
set_option maxHeartbeats 0
"""
    OUTPUT.write_text(header + "\n" + "\n\n".join(render(row, terms) for row, terms in table)
                      + "\n\nend Heilbronn.Ten.SevenBoundary.SameUpperCap\n")


if __name__ == "__main__":
    main()
