#!/usr/bin/env python3
"""Transcribe the two seven-contact projected-chamber tables into Lean certificates."""

from pathlib import Path
from itertools import combinations
import re

from port_n10_top_three_five import fact, labels, manuscript, plucker_trace

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "n10" / "hand" / "N7_PROJECTED_SIGNS.md"
TEN = ROOT / "Heilbronn" / "Ten"
OUTPUT = TEN / "SevenBoundary" / "SingleExterior" / "ProjectedSigns" / "Tables.lean"
DATA = TEN / "Data" / "ProjectedSigns"
EXPECTED = {"HLE": 346, "HGE": 296}

def sign_tables():
    extras = [((i,(i+1)%8,j),1) for i in range(8) for j in (8,9)]
    extras += [(labels(word),1) for word in
               ("BEO","EAO","BFO","FAO","AEP","FAP","BEP","FBP","ADO","CFP","EHP","FHO","FHP")]
    extras.append((labels("BGO"),-1))
    known = {}
    initial = [(t,1) for t in combinations(range(8),3)]
    initial += [((i,8,9),1 if i == 0 or 5 <= i else -1) for i in range(8)]
    for t, sign in initial + extras:
        manuscript.put(known,t,sign)
    trace = plucker_trace(known)
    return (
        "def extraSigns : List SFact := [\n  " +
        ",\n  ".join(fact(t,s) for t,s in extras) + "]\n\n" +
        "def trace : List (Plucker × SFact) := [\n  " +
        ",\n  ".join(f"(⟨{','.join(map(str,p))}⟩, {fact(t,s)})" for p,t,s in trace) + "]\n"
    )


def factor(token):
    if token.startswith("L"):
        return f".affine {int(token[1:])}"
    if token[-1] in "+-":
        indices = ",".join(str("ABCDEFGHOP".index(c)) for c in token[:-1])
        return f".triangle ({indices}) {'true' if token[-1] == '+' else 'false'}"
    assert token == "S2"
    return ".spreadAE"


def main():
    text = SOURCE.read_text()
    DATA.mkdir(parents=True, exist_ok=True)
    rows = {}
    for row, body in re.findall(r"^### Row (\w+)\n(.*?)(?=^### |\Z)", text, re.M | re.S):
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

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedSigns.Factors
meta import Heilbronn.Common.DataReader

/-! The two fixed projected-chamber sums from `N7_PROJECTED_SIGNS.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedSigns

open Cover SignTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 0
"""
    blocks = [header, "\n", sign_tables()]
    for row, names in rows.items():
        expressions = ",\n".join(f"  {factor(name)}" for name in names)
        height = "true" if row == "HGE" else "false"
        blocks.append(f"""
def factors{row} : List Factor := [
{expressions}]

private def terms{row} : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/ProjectedSigns/{row}.txt"

theorem row{row}_false {{z : ℕ → ℝ}} (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hf : ∀ f ∈ factors{row}, 0 ≤ (f.expr {height}).eval z) : False := by
  apply TableCertificate.row_false (factors{row}.map (Factor.expr {height})) terms{row} (by decide +kernel) z hz
  intro e he
  obtain ⟨f, hm, rfl⟩ := List.mem_map.mp he
  exact hf f hm
""")
    blocks.append("\nend Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedSigns\n")
    OUTPUT.write_text("".join(blocks))


if __name__ == "__main__":
    main()
