#!/usr/bin/env python3
"""Transcribe the six printed Type II (2, 2, 3) core rows for Lean."""

from fractions import Fraction
import re

from port_n10_u3_three_side import ROOT, write_tables

SOURCE = ROOT / "n10" / "hand" / "TYPE_II_223_CORE.md"
TABLE = ROOT / "Heilbronn/Ten/Corners/AdjacentCorners/TwoTwoThree/Tables.lean"
DATA = ROOT / "Heilbronn/Ten/Data/TypeII223Core"
LABELS = "DEBH FCPX".replace(" ", "")


def factor(name):
    if re.fullmatch(r"L\d+", name) and int(name[1:]) <= 30:
        return f".affine {int(name[1:])}"
    if name == "EBHcap":
        return ".bridgeCap"
    if re.fullmatch(r"S[0-6]", name):
        return f".square {name[1:]}"
    match = re.fullmatch(rf"([+-])([{LABELS}]{{3}})(?:o([0-9/]+))?", name)
    if match:
        sign, labs, threshold = match.groups()
        assert len(set(labs)) == 3
        indices = " ".join(str(LABELS.index(c)) for c in labs)
        q = Fraction(threshold or "1")
        scalar = str(q.numerator) if q.denominator == 1 else f"({q.numerator} / {q.denominator})"
        return f".triangle {'true' if sign == '+' else 'false'} {indices} {scalar}"
    raise ValueError(f"unrecognized factor {name}")


def rows():
    pattern = r"^### Row ([A-F])\s*(.*?)(?=^### Row |^## |\Z)"
    for name, body in re.findall(pattern, SOURCE.read_text(), re.M | re.S):
        entries = []
        for weight, product in re.findall(r"^\|\s*(\d+)\s*\|\s*`([^`]+)`\s*\|", body, re.M):
            assert int(weight) > 0
            entries.append((int(weight), product.split("*")))
        yield ord(name) - ord("A") + 1, f"labeled {name} in the manuscript", entries


if __name__ == "__main__":
    source = list(rows())
    assert [len(terms) for _, _, terms in source] == [29, 54, 56, 35, 71, 179]
    write_tables(source, TABLE, DATA, SOURCE.name, factor, 424, 6,
                 namespace="Heilbronn.Ten.AdjacentCorners.TwoTwoThree",
                 data_path="../../../Data/TypeII223Core",
                 module="Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree")
