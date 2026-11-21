#!/usr/bin/env python3
"""Transcribe the six printed rows of U3_FOUR_ONE_SIDE.md for the Lean checker."""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "n10" / "hand" / "U3_FOUR_ONE_SIDE.md"
TABLE = ROOT / "Heilbronn" / "Ten" / "Corners" / "U3FourSide" / "Tables.lean"
DATA = ROOT / "Heilbronn" / "Ten" / "Data" / "U3FourSide"


def factor(name):
    if re.fullmatch(r"L\d+", name):
        return f"affineFactor {int(name[1:])}"
    constructors = {"B": "bFactor", "C": "cFactor", "T": "triFactor"}
    if re.fullmatch(r"[BC][1-4]{2}|T[0-4]{3}", name):
        return constructors[name[0]] + " " + " ".join(name[1:])
    raise ValueError(f"unrecognized factor {name}")


def row_data():
    pattern = r"^### Case (\d+): .*?cyclic order \(([0-4, ]+)\)\s*(.*?)(?=^### Case |^## |\Z)"
    for identity, order, body in re.findall(pattern, SOURCE.read_text(), re.M | re.S):
        block = re.search(r"```text\n(.*?)\n```", body, re.S).group(1)
        entries = []
        order = [int(j) for j in order.split(",")]
        positions = {j: i for i, j in enumerate(order)}
        for line in re.split(r"[;\n]", block):
            if not line.strip():
                continue
            weight, product = line.split()
            names = product.split("*")
            for name in names:
                if name.startswith("T"):
                    a, b, c = map(int, name[1:])
                    assert 0 < (positions[b] - positions[a]) % 5 < (positions[c] - positions[a]) % 5
            entries.append((int(weight), names))
        yield identity, order, entries


def render(identity, order, entries):
    names = sorted({part for _, parts in entries for part in parts})
    indices = {name: i for i, name in enumerate(names)}
    (DATA / f"Case{identity}.txt").write_text(
        "".join(f"{weight} {' '.join(str(i) for i in sorted(indices[n] for n in terms))}\n"
                for weight, terms in entries)
    )
    factors = ",\n".join("  " + factor(name) for name in names)
    def justify(name):
        if name.startswith("L"):
            return f"  · exact frame.affineClear {int(name[1:])} (by decide)"
        indices = " ".join(name[1:])
        if name.startswith(("B", "C")):
            return f"  · exact frame.{name[0].lower()}Clear {indices} (by decide) (by decide) (by decide)"
        return f"  · exact positive {indices} (by decide)"

    labels = ", ".join(str(i) for i in order)
    alternatives = " | ".join(["rfl"] * len(names))
    reasons = "\n".join(justify(name) for name in names)
    return f'''/-- The factors in case {identity}, using the manuscript's strip and cyclic order. -/
def factors{identity} : List Expr := [
{factors}]

private def weights{identity} : List (ℤ × List ℕ) :=
  term_rows% "../../Data/U3FourSide/Case{identity}.txt"

/-- The {len(entries)} printed products in case {identity} contradict factor nonnegativity. -/
theorem case{identity}_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors{identity}, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors{identity} weights{identity} (by decide +kernel) z hz h

/-- The cyclic order from Case {identity}, with the strip and clearance hypotheses, is impossible. -/
theorem excludes_order{identity} (z : ℕ → ℝ) (frame : Frame z)
    (positive : ∀ i j l, Follows [{labels}] i j l → 0 ≤ (triFactor i j l).eval z) : False := by
  apply case{identity}_false z frame.box
  intro e he
  simp only [factors{identity}, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with {alternatives}
{reasons}
'''


def main():
    rows = list(row_data())
    assert len(rows) == 6
    assert sum(len(terms) for _, _, terms in rows) == 269
    DATA.mkdir(parents=True, exist_ok=True)
    TABLE.write_text(
        """module

public import Heilbronn.Ten.Corners.U3FourSide.Factors
meta import Heilbronn.Common.DataReader

/-! The six polynomial rows of U3_FOUR_ONE_SIDE.md. -/

@[expose] public section

namespace Heilbronn.Ten.Corners.U3FourSide

open Cert

set_option maxRecDepth 8192
set_option maxHeartbeats 0

"""
        + "\n".join(render(*row) for row in rows)
        + "\nend Heilbronn.Ten.Corners.U3FourSide\n"
    )


if __name__ == "__main__":
    main()
