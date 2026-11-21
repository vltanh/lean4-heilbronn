#!/usr/bin/env python3
"""Transcribe the four printed N8 coefficient tables for the Lean checker."""

import ast
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
HAND = ROOT / "n10" / "hand"
TABLES = ROOT / "Heilbronn" / "Ten" / "EightBoundary" / "Tables"
DATA = ROOT / "Heilbronn" / "Ten" / "Data" / "EightBoundary"
LABELS = "ABCDEFGHOP"

SOURCES = (
    ("THREE_FIVE", "ThreeFive", "threeFive", 10, 1807),
    ("SIDE_CONTAINED", "SideContained", "sameSide", 4, 867),
    ("SIDE_OUTSIDE", "SideOutside", "sameSide", 13, 2457),
    ("CORNER_OBLIQUE", "CornerOblique", "cornerEdge", 7, 1442),
)


def labels(word):
    return " ".join(str(LABELS.index(letter)) for letter in word)


def vertices(word):
    return "[" + ", ".join(labels(word).split()) + "]"


def direction(positive):
    return "true" if positive else "false"


def factor(name, domain):
    if re.fullmatch(r"L\d+", name):
        return f"affineFactor .{domain} {int(name[1:])}"
    if re.fullmatch(r"T[+-][A-HOP]{3}", name):
        return f"triangleFactor {direction(name[1] == '+')} {labels(name[2:])}"
    if re.fullmatch(r"[A-HOP]{3}[+-]", name):
        return f"triangleFactor {direction(name[-1] == '+')} {labels(name[:3])}"
    if name.startswith("K_"):
        return f"capFactor {labels(name[2:])}"
    if name == "K":
        return "capFactor 0 4 5"
    if name.startswith("C_") or (name.startswith("H") and "_" in name):
        word, number = name.removeprefix("C_").removeprefix("H").split("_")
        return f"occupancyFactor {vertices(word)} {number}"
    if name.startswith("R_"):
        _, hull, diag = name.split("_")
        arc_end = 5 if domain == "threeFive" else 4
        positive = LABELS.index(diag[1]) >= arc_end
        return f"spreadFactor {vertices(hull)} {labels(diag)} {direction(positive)} (29 / 5)"
    if name in ("S", "S_BF"):
        return "spreadFactor [0, 1, 4, 5] 1 5 true 6"
    if name == "S_AE":
        return "spreadFactor [0, 1, 4, 5] 0 4 false 6"
    raise ValueError(f"unknown factor {name!r}")


def read_rows(source):
    text = source.read_text()
    pattern = r"^### Row (\S+?)(?:: [^\n]+)?\n(.*?)(?=^### Row |^## |\Z)"
    for row, body in re.findall(pattern, text, re.M | re.S):
        block = re.search(r"```text\n(.*?)\n```", body, re.S).group(1)
        if block.startswith("('"):
            entries = ast.literal_eval("[" + ",".join(block.splitlines()) + "]")
        else:
            entries = []
            for entry in re.split(r"[;\n]", block):
                if entry.strip():
                    weight, names = entry.strip().split()
                    entries.append((names, int(weight)))
        yield row, entries


def render_row(module, domain, row, entries):
    ident = row.replace("+", "Pos").replace("-", "Neg")
    factors = sorted({part for product, _ in entries for part in product.split("*")})
    indices = {name: i for i, name in enumerate(factors)}
    output = DATA / module / f"{ident}.txt"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text("".join(
        str(weight) + " " + " ".join(str(i) for i in sorted(
            indices[name] for name in product.split("*"))) + "\n"
        for product, weight in entries
    ))
    return "\n".join([
        f"/-- The factors used in the manuscript's row {row}, in data-file index order. -/",
        f"def factors{ident} : List Expr := [",
        *[f"  {factor(name, domain)}{',' if i + 1 < len(factors) else ']'} -- {name}"
          for i, name in enumerate(factors)],
        "",
        f"private def weights{ident} : List (ℤ × List ℕ) :=",
        f'  term_rows% "../../Data/EightBoundary/{module}/{ident}.txt"',
        "",
        f"/-- The {len(entries)} printed terms in row {row} give a contradiction. -/",
        f"theorem row{ident}_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)",
        f"    (h : ∀ e ∈ factors{ident}, 0 ≤ e.eval z) : False :=",
        f"  row_false factors{ident} weights{ident} (by decide +kernel) z hz h",
    ])


def main():
    for filename, module, domain, count, terms in SOURCES:
        source = HAND / f"N8_{filename}.md"
        rows = list(read_rows(source))
        assert len(rows) == count, (filename, len(rows))
        assert sum(len(entries) for _, entries in rows) == terms, filename
        blocks = [
            "module", "",
            "public import Heilbronn.Ten.EightBoundary.Tables.Factors",
            "meta import Heilbronn.Common.DataReader", "",
            f"/-! The polynomial rows of `n10/hand/{source.name}`.",
            "The geometry must supply nonnegativity of each named factor. -/", "",
            "@[expose] public section", "",
            f"namespace Heilbronn.Ten.EightBoundary.Tables.{module}", "",
            "open Cert", "",
            "set_option maxRecDepth 8192",
            "set_option maxHeartbeats 0",
        ]
        return_path = TABLES / f"{module}.lean"
        return_path.write_text("\n".join(blocks) + "\n\n" + "\n\n".join(
            render_row(module, domain, row, entries) for row, entries in rows
        ) + f"\n\nend Heilbronn.Ten.EightBoundary.Tables.{module}\n")


if __name__ == "__main__":
    main()
