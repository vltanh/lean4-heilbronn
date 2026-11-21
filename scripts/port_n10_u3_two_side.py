#!/usr/bin/env python3
"""Transcribe the seventeen printed U3_TWO_TWO.md rows for Lean."""

import re

from port_n10_u3_three_side import ROOT, write_tables

SOURCE = ROOT / "n10" / "hand" / "U3_TWO_TWO.md"
TABLE = ROOT / "Heilbronn" / "Ten" / "Corners" / "U3TwoSide" / "Tables.lean"
DATA = ROOT / "Heilbronn" / "Ten" / "Data" / "U3TwoSide"
LABELS = "ABCYZXPRS"


def factor(name):
    if re.fullmatch(r"L\d+", name) and int(name[1:]) <= 46:
        return f".affine {int(name[1:])}"
    if re.fullmatch(r"H[12]", name):
        return f".quadratic {int(name[1:])}"
    if name == "E_S":
        return ".conditional .sWide"
    if re.fullmatch(rf"T[+-][{LABELS}]{{3}}", name):
        assert len(set(name[2:])) == 3
        indices = " ".join(str(LABELS.index(c)) for c in name[2:])
        return f".triangle {'true' if name[1] == '+' else 'false'} {indices}"
    raise ValueError(f"unrecognized factor {name}")


def rows():
    pattern = r"^### Row (\d+): signs (\([+,-]+\)); CPS ([+0-])\s*(.*?)(?=^### Row |^## |\Z)"
    for row, signs, cps, body in re.findall(pattern, SOURCE.read_text(), re.M | re.S):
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
        yield int(row), f"with orientation signs `{signs}` and CPS sign `{cps}`", entries


if __name__ == "__main__":
    write_tables(list(rows()), TABLE, DATA, SOURCE.name, factor, 1463, 17)
