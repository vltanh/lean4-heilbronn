#!/usr/bin/env python3
"""Transcribe the twenty printed U3_THREE_ONE.md rows for Lean."""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "n10" / "hand" / "U3_THREE_ONE.md"
TABLE = ROOT / "Heilbronn" / "Ten" / "Corners" / "U3ThreeSide" / "Tables.lean"
DATA = ROOT / "Heilbronn" / "Ten" / "Data" / "U3ThreeSide"
LABELS = "ABCYZXPQR"


def factor(name):
    if re.fullmatch(r"L\d+", name) and 0 <= int(name[1:]) <= 45:
        return f".affine {int(name[1:])}"
    if re.fullmatch(r"H[1-5]", name):
        return f".quadratic {int(name[1:])}"
    if re.fullmatch(r"E_[PQR](wide|low)", name):
        tail = name[3:].title()
        return f".conditional .{name[2].lower()}{tail}"
    if re.fullmatch(r"T[+-][{LABELS}]{{3}}".format(LABELS=LABELS), name):
        assert len(set(name[2:])) == 3
        indices = " ".join(str(LABELS.index(c)) for c in name[2:])
        return f".triangle {'true' if name[1] == '+' else 'false'} {indices}"
    raise ValueError(f"unrecognized factor {name}")


def rows():
    text = SOURCE.read_text()
    pattern = r"^### Row (\d+): basic (\d+); extra (\([+-0,]+\))\s*(.*?)(?=^### Row |^## |\Z)"
    for row, basic, extra, body in re.findall(pattern, text, re.M | re.S):
        block = re.search(r"```text\n(.*?)\n```", body, re.S).group(1)
        count = int(re.search(r"(\d+) positive integer entries", body).group(1))
        entries = []
        for segment in re.split(r"[;\n]", block):
            if not segment.strip():
                continue
            weight, names = segment.split()
            assert int(weight) > 0
            terms = names.split("*")
            assert len(terms) <= 3
            entries.append((int(weight), terms))
        assert len(entries) == count
        yield int(row), basic, extra, entries


def render(row, description, entries, *, data, data_path, decode):
    names = sorted({name for _, terms in entries for name in terms})
    index = {name: i for i, name in enumerate(names)}
    (data / f"Row{row}.txt").write_text(
        "".join(f"{weight} {' '.join(str(i) for i in sorted(index[n] for n in terms))}\n"
                for weight, terms in entries)
    )
    factors = ",\n".join(f"  {decode(name)}" for name in names)
    return f'''/-- Printed row {row}, {description}. -/
def names{row} : List Factor := [
{factors}]

def factors{row} : List Expr := names{row}.map Factor.expression

private def products{row} : List (ℤ × List ℕ) :=
  term_rows% "{data_path}/Row{row}.txt"

/-- The {len(entries)} products in row {row} contradict factor nonnegativity. -/
theorem row{row}_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factors{row}, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors{row} products{row} (by decide +kernel) z hz h
'''


def write_tables(source, table, data, manuscript, decode, entries, count, *, namespace=None, data_path=None, module=None):
    assert [row for row, _, _ in source] == list(range(1, count + 1))
    assert sum(len(products) for _, _, products in source) == entries
    data.mkdir(parents=True, exist_ok=True)
    names = ", ".join(f"names{row}" for row, _, _ in source)
    branches = "\n".join(f"  · exact row{row}_false z hz h" for row, _, _ in source)
    namespace = namespace or f"Heilbronn.Ten.Corners.{data.name}"
    data_path = data_path or f"../../Data/{data.name}"
    table.write_text(
        f"""module

public import {module or namespace}.Factors
meta import Heilbronn.Common.DataReader

/-! The polynomial rows of {manuscript}. -/

@[expose] public section

namespace {namespace}

open Cert

set_option maxRecDepth 16384
set_option maxHeartbeats 0

"""
        + "\n".join(render(*row, data=data, data_path=data_path, decode=decode) for row in source)
        + f'''
/-- Factor names in the {count} printed rows. -/
def rowNames : Fin {count} → List Factor := ![{names}]

/-- Any coefficient row contradicts nonnegativity of all its factors. -/
theorem row_false (i : Fin {count}) (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (pos : ∀ a ∈ rowNames i, 0 ≤ a.expression.eval z) : False := by
  have h : ∀ e ∈ (rowNames i).map Factor.expression, 0 ≤ e.eval z := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact pos a ha
  fin_cases i
{branches}

end {namespace}
'''
    )


def main():
    source = [
        (row, f"with basic sign row {basic} and additional signs `{extra}`", entries)
        for row, basic, extra, entries in rows()
    ]
    write_tables(source, TABLE, DATA, SOURCE.name, factor, 1392, 20)


if __name__ == "__main__":
    main()
