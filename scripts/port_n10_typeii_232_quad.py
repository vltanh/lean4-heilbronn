#!/usr/bin/env python3
"""Transcribe the eleven fixed quadrilateral-left Type II rows into Lean."""

import re

from port_n10_u3_three_side import ROOT

SOURCE = ROOT / "n10" / "hand" / "TYPE_II_232_LEFT_QUADRILATERAL.md"
MODULE = "Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.Quadrilateral"
NAMESPACE = "Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Quadrilateral"
TABLE = ROOT / (MODULE.replace(".", "/") + "/Tables.lean")
DATA = ROOT / "Heilbronn/Ten/Data/TypeII232Quad"
LABELS = "DE/PBCXYZ".replace("/", "")

WITNESSES = {
    "BCP": "X", "BCY": "X", "BCZ": "X", "DBY": "Z", "DEC": "Y",
    "ECY": "Z", "EPX": "Z", "BPY": "Z", "ECP": "XZ", "ECX": "Z",
}


def indices(labels):
    assert len(set(labels)) == len(labels)
    return " ".join(str(LABELS.index(c)) for c in labels)


def factor(name):
    if re.fullmatch(r"L\d+", name) and int(name[1:]) <= 21:
        return f".affine {int(name[1:])}"
    if name == "ear_DBC_DBZ":
        return ".ear"
    if name == "connect_DBC_XYZ":
        return ".connectors"
    if name == "center_ZXY":
        return ".center"
    match = re.fullmatch(rf"quad_([{LABELS}]{{4}})_([{LABELS}]{{1,2}})", name)
    if match:
        hull, interior = match.groups()
        return f".quad{'One' if len(interior) == 1 else 'Two'} {indices(hull + interior)}"
    match = re.fullmatch(rf"([+-])([{LABELS}]{{3}})(o3|o933/125)?", name)
    if match:
        sign, vertices, floor = match.groups()
        direction = "true" if sign == "+" else "false"
        if floor is None:
            return f".triangle {direction} {indices(vertices)}"
        interior = WITNESSES[vertices]
        assert len(interior) == (1 if floor == "o3" else 2)
        kind = "oneInside" if len(interior) == 1 else "twoInside"
        return f".{kind} {direction} {indices(vertices + interior)}"
    raise ValueError(f"unrecognized factor {name}")


def rows():
    pattern = r"^### (R[1-4][mp][mp])\s*(.*?)(?=^### R|^## |\Z)"
    for label, body in re.findall(pattern, SOURCE.read_text(), re.M | re.S):
        entries = []
        for weight, product in re.findall(r"\|\s*(\d+)\s*\|\s*`([^`]+)`(?=\s*\|)", body):
            terms = product.split("*")
            assert int(weight) > 0 and len(terms) <= 3
            entries.append((int(weight), terms))
        yield label, entries


def render(i, label, entries):
    names = sorted({term for _, terms in entries for term in terms})
    index = {name: j for j, name in enumerate(names)}
    (DATA / f"{label}.txt").write_text(
        "".join(f"{weight} {' '.join(str(j) for j in sorted(index[n] for n in terms))}\n"
                for weight, terms in entries))
    factors = ",\n".join(f"  {factor(name)}" for name in names)
    flags = [label[1] in "34", label[1] in "24", label[2] == "p", label[3] == "p"]
    flag_values = ", ".join(str(b).lower() for b in flags)
    return f'''/-- Printed row {label}. -/
def names{i} : List Factor := [
{factors}]

def flags{i} : Signs := ⟨{flag_values}⟩

def factors{i} : List Expr := names{i}.map (Factor.expression flags{i}.epsilon)

private def products{i} : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII232Quad/{label}.txt"

theorem row{i}_false (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (h : ∀ e ∈ factors{i}, 0 ≤ e.eval z) : False :=
  EightBoundary.Tables.row_false factors{i} products{i} (by decide +kernel) z hz h
'''


def main():
    source = list(rows())
    assert [label for label, _ in source] == [
        "R1mp", "R1pp", "R2mm", "R2mp", "R2pm", "R2pp",
        "R3mp", "R3pp", "R4mm", "R4mp", "R4pp"]
    assert sum(len(entries) for _, entries in source) == 410
    DATA.mkdir(parents=True, exist_ok=True)
    names = ", ".join(f"names{i}" for i in range(11))
    boxes = ", ".join(f"flags{i}" for i in range(11))
    branches = "\n".join(f"  · exact row{i}_false z hz h" for i in range(11))
    TABLE.write_text(f"""module

public import {MODULE}.Factors
meta import Heilbronn.Common.DataReader

/-! The eleven coefficient rows of {SOURCE.name}. -/

@[expose] public section

namespace {NAMESPACE}

open Cert

set_option maxRecDepth 16384
set_option maxHeartbeats 0

"""
        + "\n".join(render(i, *row) for i, row in enumerate(source))
        + f'''
def rowNames : Fin 11 → List Factor := ![{names}]

def rowSigns : Fin 11 → Signs := ![{boxes}]

theorem row_false (i : Fin 11) (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (pos : ∀ a ∈ rowNames i, 0 ≤ (a.expression (rowSigns i).epsilon).eval z) : False := by
  have h : ∀ e ∈ (rowNames i).map (Factor.expression (rowSigns i).epsilon), 0 ≤ e.eval z := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact pos a ha
  fin_cases i
{branches}

end {NAMESPACE}
''')


if __name__ == "__main__":
    main()
