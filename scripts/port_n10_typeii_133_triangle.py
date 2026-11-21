#!/usr/bin/env python3
"""Transcribe the printed triangular-right cases of Type II (1,3,3)."""

from fractions import Fraction
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
HAND = ROOT / "n10" / "hand"
sys.path.insert(0, str(HAND))
from check_type_ii_133_triangular_right import (  # noqa: E402
    CENTERS, MESHES, get, initial, mesh_words, parse, put, replay,
)

BASE = "Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree"
TABLE = ROOT / Path(*BASE.split(".")) / "TriangleTables"
DATA = ROOT / "Heilbronn" / "Ten" / "Data" / "TypeII133Triangle"
LABELS = "DEBHFCXYZR"
CUT = {1: "one", 2: "two", 3: "three"}


def labels(word):
    return ", ".join(str(LABELS.index(c)) for c in word)


def tup(word):
    return f"({labels(word)})"


def boolean(sg):
    return "true" if sg > 0 else "false"


def fact(word, sign):
    indices = [LABELS.index(c) for c in word]
    inversions = sum(a > b for i, a in enumerate(indices) for b in indices[i + 1:])
    order = ", ".join(map(str, sorted(indices)))
    return f"(({order}), {boolean(sign * (-1)**inversions)})"


def interior(word):
    if not word:
        return ".none"
    kind = {1: "one", 2: "two", 3: "three"}[len(word)]
    return f"(.{kind} {labels(word).replace(', ', ' ')})"


def factor(name, leaf):
    if name.startswith("L"):
        return f".affine {int(name[1:])}"
    if name == "+BHCo933/125":
        return ".rightHull"
    if name.startswith(("+", "-")):
        match = re.fullmatch(r"([+-])([A-Z]{3})(?:o(.+))?", name)
        sign, tri, cost = match.groups()
        witness = leaf["witnesses"][name] if cost else ""
        if cost:
            assert len(witness) == {Fraction(3): 1, Fraction(933, 125): 2, Fraction(4427, 500): 3}[Fraction(cost)]
        return f".triangle {tup(tri)} {boolean(1 if sign == '+' else -1)} {interior(witness)}"
    if name.startswith("quad_"):
        _, hull, witness = name.split("_")
        return f".quad {tup(hull)} {interior(witness)}"
    if name.startswith("ear_"):
        _, outer, ear = name.split("_")
        points = MESHES[outer]
        return f".ear {tup(outer)} {tup(points)} {mesh_words(outer, points)[:3].index(ear)}"
    if name.startswith("connect_"):
        _, outer, points = name.split("_")
        return f".connector {tup(outer)} {tup(points)}"
    if name.startswith("center_"):
        _, middle = name.split("_")
        outer, points = CENTERS[middle]
        return f".center {tup(outer)} {tup(points)}"
    if name == "EBHcap":
        return ".ebhCap"
    raise ValueError(name)


def step(entry):
    if entry[0] == "P":
        _, pivot, target = entry
        arguments = f".plucker ⟨{labels(pivot)}⟩"
    else:
        kind, outer, inside, target = entry
        assert kind == "M"
        arguments = f".mesh {tup(outer)} {tup(inside)}"
    return f"{arguments} {fact(target[1:], 1 if target[0] == '+' else -1)}"


def terminal(name, leaf):
    if "bad" in leaf:
        kind, outer, inside = leaf["bad"]
        if kind == "nomesh":
            return f".nomesh {tup(outer)} {tup(inside)}"
        assert kind == "four"
        known = initial()
        for tri, sign in leaf["extra"].items():
            put(known, tri, sign)
        for entry in leaf["trace"]:
            replay(known, entry)
        sign = get(known, outer)
        assert sign
        return f".four {tup(outer)} ![{labels(inside)}] {boolean(sign)}"
    box = leaf["box"].lower() if leaf["box"] != "G" else "global"
    products = [(weight, term.split("*")) for weight, term in leaf["products"]]
    names = sorted({factor for _, factors in products for factor in factors})
    index = {factor: j for j, factor in enumerate(names)}
    weights = []
    for weight, factors in products:
        assert weight > 0 and len(factors) <= 3
        weights.append(" ".join([str(weight), *(str(index[f]) for f in factors)]))
    (DATA / f"{name}.txt").write_text("\n".join(weights) + "\n")
    expressions = ",\n    ".join(factor(nm, leaf) for nm in names)
    return f'''.polynomial .{box} [
    {expressions}]
    (term_rows% "../../../../Data/TypeII133Triangle/{name}.txt")'''


def render_leaf(name, leaf):
    steps = ",\n    ".join(step(entry) for entry in leaf["trace"])
    return f'''/-- The printed terminal case {name}. -/
def {name} : TriangleLeaf :=
  ⟨[{steps}],
   {terminal(name, leaf)}⟩
'''


def render_tree(name, splits):
    if name not in splits:
        return f".leaf {name}"
    left = render_tree(name + "m", splits)
    right = render_tree(name + "p", splits)
    return f".split {tup(splits[name])} ({left}) ({right})"


def main():
    TABLE.mkdir(parents=True, exist_ok=True)
    DATA.mkdir(parents=True, exist_ok=True)
    splits, leaves = parse()
    assert len(splits) == 28
    assert len(leaves) == 52
    assert sum(len(leaf.get("products", [])) for leaf in leaves.values()) == 2194
    for ec in range(1, 4):
        base = f"E{ec}"
        namespace = f"Heilbronn.Ten.AdjacentCorners.OneThreeThree.TriangleTables.{base}"
        leaf_defs = "\n".join(render_leaf(name, leaf) for name, leaf in leaves.items() if name.startswith(base))
        roots = ",\n   ".join(f"(if sign then {render_tree(f'{base}H{dh}p', splits)} else {render_tree(f'{base}H{dh}m', splits)})"
                            for dh in range(4))
        (TABLE / f"{base}.lean").write_text(f"""module

public import {BASE}.TriangleReplay
meta import Heilbronn.Common.DataReader

/-! The printed triangular-right branch {base}. -/

@[expose] public section

namespace {namespace}

open Cover SignTrace

set_option maxHeartbeats 0
set_option maxRecDepth 16384

{leaf_defs}

def root (dh : Fin 4) (sign : Bool) : TriangleTree :=
  ![{roots}] dh

theorem checked (dh : Fin 4) (sign : Bool) : (root dh sign).check .{CUT[ec]} (triangleRoot .{CUT[ec]} dh sign) = true := by
  fin_cases dh <;> cases sign <;> decide +kernel

end {namespace}
""")


if __name__ == "__main__":
    main()
