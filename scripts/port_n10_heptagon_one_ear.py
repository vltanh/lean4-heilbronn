#!/usr/bin/env python3
"""Transcribe the two N7 one-ear orientation traces and fixed cubic sums."""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "n10" / "hand" / "N7_HEPTAGON_ONE_EAR.md"
OUTPUT = ROOT / "Heilbronn" / "Ten" / "SevenBoundary" / "HeptagonOneEar" / "Tables.lean"
DATA = ROOT / "Heilbronn" / "Ten" / "Data" / "HeptagonOneEar"
LABELS = "ABCDEFHGOP"


def indices(labels):
    return [str(LABELS.index(label)) for label in labels]


def boolean(positive):
    return "true" if positive else "false"


def factor(name):
    if re.fullmatch(r"L\d+", name):
        return f".affine {name[1:]}"
    if match := re.fullmatch(r"QCDE([FGO])_1", name):
        return f".quad {indices(match[1])[0]}"
    other = {"EL": ".earLower", "ER": ".earRight", "CCDE_1": ".earArea", "F5_EHACD": ".extra"}
    if name in other:
        return other[name]
    assert re.fullmatch(r"[ABCDEFHGOP]{3}[+-]", name), name
    return f".triangle ({','.join(indices(name[:3]))}) {boolean(name[-1] == '+')}"


def block(source, row, name):
    return source.split(f"```n7-ear-R{row}-{name}\n", 1)[1].split("```", 1)[0].splitlines()


def render(source, row):
    factors = set()
    terms = []
    for number, line in enumerate(block(source, row, "sum"), 1):
        index, weight, product = line.split()
        assert int(index) == number and int(weight) > 0
        names = product.split("*")
        terms.append((weight, names))
        factors.update(names)
    assert len(terms) == (137, 212)[row - 1]
    factors = sorted(factors)
    factor_ids = {name: index for index, name in enumerate(factors)}
    DATA.mkdir(parents=True, exist_ok=True)
    terms_text = [
        weight + " " + " ".join(map(str, sorted(factor_ids[name] for name in names)))
        for weight, names in terms
    ]
    (DATA / f"R{row}.txt").write_text("\n".join(terms_text) + "\n")
    deductions = []
    for line in block(source, row, "trace"):
        kind, premises, conclusion, sign = line.split()
        assert kind == "plu" and sign in {"1", "-1"}
        step = "⟨" + ",".join(indices(premises)) + "⟩"
        result = f"orient {' '.join(indices(conclusion))} {boolean(sign == '1')}"
        deductions.append(f"  ({step}, {result})")
    assert len(deductions) == (24, 28)[row - 1]
    return "\n".join([
        f"def traceR{row} : List (Plucker × SFact) := [",
        ",\n".join(deductions) + "]",
        "",
        f"def factorsR{row} : List Factor := [",
        ",\n".join(f"  {factor(name)}" for name in factors) + "]",
        "",
        f"private def termsR{row} : List (ℤ × List ℕ) :=",
        f'  term_rows% "../../Data/HeptagonOneEar/R{row}.txt"',
        "",
        f"theorem rowR{row}_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)",
        f"    (h : ∀ f ∈ factorsR{row}, 0 ≤ f.expr.eval z) : False := by",
        f"  apply TableCertificate.row_false (factorsR{row}.map Factor.expr) termsR{row} (by decide +kernel) z hz",
        "  intro e he",
        "  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he",
        "  exact h f hf",
    ])


def main():
    source = SOURCE.read_text()
    header = """module

public import Heilbronn.Ten.SevenBoundary.HeptagonOneEar.Factors
meta import Heilbronn.Common.DataReader

/-! The two fixed contradictions and their sign traces. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.HeptagonOneEar

open Cert Cover SignTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 0
"""
    OUTPUT.write_text(header + "\n" + "\n\n".join(render(source, row) for row in (1, 2))
                      + "\n\nend Heilbronn.Ten.SevenBoundary.HeptagonOneEar\n")


if __name__ == "__main__":
    main()
