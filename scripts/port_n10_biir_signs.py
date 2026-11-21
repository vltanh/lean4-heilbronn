#!/usr/bin/env python3
"""Transcribe the fixed heptagon and upper-line signs of the BIIR ledger."""

from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "n10" / "hand"))

from audit_n6_biir_core import DOMAINS, HULL
from n6_contact_rows import RegionGeometry


NAMESPACE = "Heilbronn.Ten.SixBoundary.LowerUpperPairSide"
OUTPUT = ROOT / "Heilbronn/Ten/SixBoundary/LowerUpperPairSide/InitialSigns.lean"
LABELS = "ABCEFHPQRS"
EDGES = [HULL[i] + HULL[(i + 1) % len(HULL)] for i in range(len(HULL))]
CLIPPED = {
    ("AB", "FH"): "FHC", ("BC", "FH"): "FHC",
    ("AB", "SE"): "HCE", ("CS", "HA"): "HCE", ("SE", "HA"): "HCE",
    ("CS", "EF"): "CEF",
}


def lean_bracket(word):
    return "(" + ",".join(str(LABELS.index(label)) for label in word) + ")"


def lemma(word, sign, proof):
    return f"Bracket.fact_intro {lean_bracket(word)} {str(sign > 0).lower()} ({proof})"


def base_proof(word):
    if set(word) <= set(HULL):
        indices = sorted(HULL.index(label) for label in word)
        oriented = "".join(HULL[i] for i in indices)
        return lemma(oriented, 1, f"S.hull_convex {' '.join(map(str, indices))} (by decide) (by decide)")
    if word == "AQR":
        return lemma(word, 1, "S.upper_order")
    free = next(label for label in word if label in "PQR")
    i = "PQR".index(free)
    chord = word.replace(free, "")
    for j, edge in enumerate(EDGES):
        if set(chord) == set(edge):
            return lemma(edge + free, 1, f"S.interior_in_hull {i} {j}")
    above = dict(P="S.lower_above_CE", Q="S.upperQ.2.1", R="S.upperR.2.1")
    if chord == "CE":
        return lemma(chord + free, 1, above[free])
    if chord == "CH":
        if free == "P":
            return lemma("CHP", 1, "S.lower.2.2.2")
        return lemma("HC" + free, 1, f"S.upper{free}.1")
    raise ValueError(word)


def on_left(a, b, c):
    if c in (a, b):
        return True
    i, j, k = map(HULL.index, (a, b, c))
    return i < j < k or j < k < i or k < i < j


def arc_proof(edges, word, sign):
    u, v = map(EDGES.index, edges)
    if set("QR") <= set(word):
        h = next(label for label in word if label in HULL)
        i = HULL.index(h)
        positive = not u < i <= v
        return lemma(h + "QR", 1 if positive else -1,
                     f"hc.{'positive' if positive else 'negative'} (i := {i}) (by decide)")

    p = next(label for label in word if label in "QR")
    i, j = [label for label in word if label != p]
    if RegionGeometry.sign({word: sign}, i + j + p) < 0:
        i, j = j, i
    m, n = map(HULL.index, (i, j))
    projection = "1" if p == "Q" else "2"
    if all(on_left(i, j, label) for label in "".join(edges)):
        proof = f"(S.chord_of_crossing hc (i := {m}) (j := {n}) (by decide) (by decide)).{projection}"
    else:
        triangle = CLIPPED[edges]
        x, y, z = map(HULL.index, triangle)
        assert all(on_left(i, j, label) for label in triangle)
        proof = (f"(S.chord_of_clip hc (i := {x}) (j := {y}) (k := {z}) (m := {m}) (n := {n})"
                 f" (by decide) (by decide) (by decide) (by decide) (by decide)).{projection}")
    return lemma(i + j + p, 1, proof)


def render(name, signs, proofs, args=""):
    entries = ",\n    ".join(f"Bracket.fact {lean_bracket(word)} {str(sign > 0).lower()}"
                             for word, sign in signs.items())
    proof = ",\n    ".join(proofs)
    return f"""def {name} : List SFact :=
  [{entries}]

theorem {name}_hold (S : Setting a h b c e f X){args} :
    AllHold (SFact.Holds W) {name} := by
  simp only [AllHold,{name},List.forall_mem_cons]
  exact ⟨{proof},List.forall_mem_nil _⟩
"""


def main():
    blocks = []
    base = RegionGeometry("biir").base()
    blocks.append(render("baseSigns", base, (base_proof(word) for word in base)))
    for edges, signs in DOMAINS.items():
        u, v = map(EDGES.index, edges)
        arguments = f" (hc : Crosses (hull a h b c e f X) (X 1) (X 2) {u} {v})"
        name = "signs" + "".join(edges)
        blocks.append(render(name, signs, (arc_proof(edges, word, sign) for word, sign in signs.items()), arguments))
    OUTPUT.write_text(f"""module

public import {NAMESPACE}.ActualPoints

/-! Initial signs transcribed by scripts/port_n10_biir_signs.py. -/

@[expose] public section

noncomputable section
namespace {NAMESPACE}

open Cover SignTrace

variable {{a h b c e f : ℝ}} {{X : Fin 4 → Point}}
local notation "W" => pointAt a h b c e f X

set_option maxRecDepth 8192
set_option maxHeartbeats 0

{chr(10).join(blocks)}
end {NAMESPACE}
""")


if __name__ == "__main__":
    main()
