#!/usr/bin/env python3
"""Transcribe the printed polynomial products of Type II (1,2,4)."""

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HAND = ROOT / "n10" / "hand"
DATA = ROOT / "Heilbronn" / "Ten" / "Data" / "TypeII124"


def table_rows(text):
    return re.findall(r"\|\s*(\d+)\s*\|\s*`([^`]+)`(?=\s*\|)", text)


def transcribe(rows, names, count, degree, destination):
    assert len(rows) == count
    index = {name: j for j, name in enumerate(names)}
    lines = []
    for weight, product in rows:
        terms = product.split("*")
        assert 0 < int(weight) and 0 < len(terms) <= degree
        lines.append(" ".join([weight, *(str(index[term]) for term in terms)]))
    (DATA / destination).write_text("\n".join(lines) + "\n")


def main():
    DATA.mkdir(parents=True, exist_ok=True)
    text = (HAND / "TYPE_II_R4_MIXED_I.md").read_text()
    names = [f"L{i}" for i in range(15)] + ["B0", "E1", "E2", "D1", "F1", "M", "PY", "Z", "NZ"]
    transcribe(table_rows(text), names, 86, 4, "MixedI.txt")

    text = (HAND / "TYPE_II_R4_MIXED_III.md").read_text()
    positive, negative = text.split("### EPQ negative")
    names = [f"L{i}" for i in range(27)] + [
        "-BCQ", "-CFP", "-DFQ", "-DPQ", "+BHF", "+HFP", "+BPQ",
        "+FPQ", "+DFP", "+DEB", "+EBH", "OCHF",
    ]
    transcribe(table_rows(positive), names + ["+EPQ"], 28, 3, "MixedIIIPositive.txt")
    transcribe(table_rows(negative), names + ["-EPQ"], 33, 3, "MixedIIINegative.txt")

    text = (HAND / "TYPE_II_R4_TWO_UPPER.md").read_text()
    names = [f"L{i}" for i in range(31)] + [
        "T_DEB", "T_DBP", "T_DRP", "T_CEZ", "T_CEP", "T_CBZ", "T_CRX", "T_CXY",
        "T_EBY", "T_EBP", "T_EZX", "T_EZP", "T_BZX", "T_BXY", "T_RZX", "T_RZY",
        "T_RZP", "T_RYP", "T_ZXY", "T_DYZ", "T_DZX", "T_DPY", "T_PYZ", "T_PZX",
        "J", "H",
    ]
    rows = re.findall(r"^\s*(\d+) ([A-Z0-9_*]+)$", text, re.M)
    transcribe(rows, names, 76, 3, "TwoUpper.txt")


if __name__ == "__main__":
    main()
