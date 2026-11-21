#!/usr/bin/env python3
"""Transcribe the five seven-contact short-arc tables into Lean certificates."""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "n10" / "hand" / "N7_OP_LINE_CAPS.md"
TEN = ROOT / "Heilbronn" / "Ten"
OUTPUT = TEN / "SevenBoundary" / "SingleExterior" / "Metric" / "Tables.lean"
DATA = TEN / "Data" / "SingleExterior"
EXPECTED = {"BR": 53, "TR": 523, "ABCD": 523, "CDEF": 601, "GHAB": 554}


def factor(token, row):
    if token.startswith("L"):
        return f".affine {int(token[1:])}"
    if token.endswith("+"):
        return ".triangle " + " ".join(str("ABCDEFGH".index(c)) for c in token[:-1])
    if token.startswith("P_"):
        return "." + token[2:]
    if token == "BAD":
        return f".bad .{row}"
    assert token in {"EP", "EL", "ER", "SUP"}
    return f".{token}"


def main():
    text = SOURCE.read_text()
    DATA.mkdir(parents=True, exist_ok=True)
    rows = {}
    for row, body in re.findall(r"^### Row (\w+)\n(.*?)(?=^### Row |\Z)", text, re.M | re.S):
        products = re.findall(r"^\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*([^ |]+)\s*\|", body, re.M)
        assert len(products) == EXPECTED[row]
        assert [int(i) for i, _, _ in products] == list(range(1, len(products) + 1))
        terms = [(int(w), word.split("*")) for _, w, word in products]
        names = sorted({name for _, term in terms for name in term})
        indices = {name: i for i, name in enumerate(names)}
        (DATA / f"{row}.txt").write_text(
            "".join(f"{weight} " + " ".join(str(indices[f]) for f in term) + "\n" for weight, term in terms)
        )
        rows[row] = names
    assert list(rows) == list(EXPECTED)
    header = """module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.Metric.Factors
meta import Heilbronn.Common.DataReader

/-! The five fixed short-arc sums from `N7_OP_LINE_CAPS.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.Metric

set_option maxRecDepth 8192
set_option maxHeartbeats 0
"""
    blocks = [header]
    for row, names in rows.items():
        expressions = ",\n".join(f"  {factor(name, row)}" for name in names)
        blocks.append(f"""
def factors{row} : List Factor := [
{expressions}]

private def terms{row} : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/SingleExterior/{row}.txt"

theorem row{row}_false {{z : ℕ → ℝ}} (hz : Box z)
    (hf : ∀ f ∈ factors{row}, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factors{row}.map Factor.expr) terms{row} (by decide +kernel)
    _ (unit_mem hz)
  intro e he
  obtain ⟨f, hm, rfl⟩ := List.mem_map.mp he
  exact hf f hm
""")
    blocks.append("\nend Heilbronn.Ten.SevenBoundary.SingleExterior.Metric\n")
    OUTPUT.write_text("".join(blocks))


if __name__ == "__main__":
    main()
