#!/usr/bin/env python3
"""Transcribe the printed nontriangular support cells of Type II (1,3,3)."""

from pathlib import Path

from port_n10_typeii_133_triangle import BASE, ROOT, boolean, fact, interior, labels, tup

import check_type_ii_133_nontriangular as hand

TABLE = ROOT / Path(*BASE.split(".")) / "SupportTables"
DATA = ROOT / "Heilbronn" / "Ten" / "Data" / "TypeII133Support"
CELLS = {"I": "lower", "II": "middle", "III": "upper"}
CUTS = ("zero", "one", "two", "three")


def print_bounds():
    lines = []
    for printed_cell, cell in CELLS.items():
        for ec, cut in enumerate(CUTS):
            # The zero cut never occurs in I and III. Copy a fixed positive-width box
            # so the coordinate expression is total for these two unused inputs.
            source = 2 if ec == 0 and cell != "middle" else ec
            bounds, _ = hand.bounds(printed_cell, source)
            pairs = ", ".join(f"({lo}, {hi})" for lo, hi in bounds)
            lines.append(f"  | .{cell}, .{cut} =>\n    ![{pairs}]")
    filename = ROOT / Path(*BASE.split(".")) / "SupportBoxData.lean"
    filename.write_text(f"""module

public import {BASE}.SupportRoots

/-! The ten printed rational boxes of the nontriangular support cells. -/

@[expose] public section

namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

def SupportBox.bounds : Cell → ECCut → Fin 14 → ℚ × ℚ
{chr(10).join(lines)}

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
""")


def render_step(known, entry):
    kind, *args = entry
    if kind == "plu":
        p, target, sg = args
        result = f".basic (.plucker ⟨{labels(p)}⟩ {fact(target, int(sg))})"
    elif kind == "mesh":
        outer, inside, target, sg = args
        result = f".basic (.mesh {tup(outer)} {tup(inside)} {fact(target, int(sg))})"
    elif kind == "line":
        hull, pair, vertex, sg = args
        typ = "anchors" if hull == hand.ANCHORS else "central"
        result = f".line .{typ} {labels(pair).replace(', ', ' ')} ⟨{hull.index(vertex)}, by decide⟩ {boolean(int(sg))}"
    elif kind == "via":
        point, hull, edge, sg = args
        result = f".via (.triangle {tup(hull)} {boolean(hand.get(known, hull))}) {tup(edge)} {labels(point)} {boolean(int(sg))}"
    elif kind == "chord":
        hull, pair, edge, point = args
        edges = [a + b for a, b in zip(hull, hull[1:] + hull[:1])]
        ab = next(word for word in edges if hand.get(known, pair + word[0]) == 1
                  and hand.get(known, pair + word[1]) == -1)
        cd = next(word for word in edges if hand.get(known, pair + word[0]) == -1
                  and hand.get(known, pair + word[1]) == 1)
        result = f".chord {labels(pair).replace(', ', ' ')} {tup(ab + cd)} {tup(edge)} {boolean(1 if point == pair[1] else -1)}"
    else:
        raise ValueError(entry)
    hand.replay(known, entry)
    return result


def render_factor(name, leaf):
    if name.startswith("L"):
        return f".affine {int(name[1:])}"
    if name[0] in "+-":
        bracket, *cost = name[1:].split("o")
        inside = leaf["witnesses"][name] if cost else ""
        return f".triangle {tup(bracket)} {boolean(1 if name[0] == '+' else -1)} {interior(inside)}"
    if name.startswith("quad_"):
        _, hull, points = name.split("_")
        if len(points) <= 3:
            return f".quad {tup(hull)} {interior(points)}"
        assert len(points) == 4
        return f".quadFour {tup(hull)} ![{labels(points)}]"
    if name.startswith(("ear_", "connect_", "center_")):
        outer, points = leaf["meshes"][name]
        if name.startswith("ear_"):
            word = name.split("_")[-1]
            index = hand.mesh_words(outer, points)[:3].index(word)
            return f".ear {tup(outer)} {tup(points)} {index}"
        if name.startswith("connect_"):
            return f".connector {tup(outer)} {tup(points)}"
        return f".center {tup(outer)} {tup(points)}"
    return {"contact_height": ".contactHeight", "R_height": ".rightHeight", "R_width": ".rightWidth"}[name]


def render_terminal(name, leaf, known):
    if "bad" in leaf:
        bad, hull, pts, *cap = leaf["bad"]
        hand.check_exclusion(known, leaf["bad"])
        if bad == "four":
            return f".bad (.four {tup(hull)} ![{labels(pts)}] {boolean(hand.get(known, hull))})"
        if bad == "nomesh":
            return f".bad (.nomesh {tup(hull)} {tup(pts)})"
        assert bad == "cap"
        kind = "upperTwo" if hull == "DFC" else "leftTwo" if cap == ["1"] else "leftThree"
        return f".bad (.capacity (.{kind} {labels(pts).replace(', ', ' ')}))"
    names = sorted({f for _, row in leaf["products"] for f in row.split("*")})
    index = {f: i for i, f in enumerate(names)}
    terms = [" ".join([str(w), *(str(index[f]) for f in row.split("*"))]) for w, row in leaf["products"]]
    (DATA / f"{name}.txt").write_text("\n".join(terms) + "\n")
    factors = ",\n    ".join(render_factor(n, leaf) for n in names)
    return f""".polynomial [
    {factors}]
    (term_rows% "../../../../Data/TypeII133Support/{name}.txt")"""


def render_tree(name, splits):
    if name not in splits:
        return f".leaf {name}"
    return f".split {tup(splits[name])} ({render_tree(name + 'm', splits)}) ({render_tree(name + 'p', splits)})"


def render_table(cell_name, ec, splits, all_leaves):
    cell = CELLS[cell_name]
    cut = CUTS[ec]
    hand.CELL = cell_name
    hand.EC = ec
    hand.BASE_HULLS = {**dict.fromkeys("XYZ", "DBC"),
                      "R": {"I": "BHF", "II": "BHC", "III": "HFC"}[cell_name]}
    prefix = f"{cell_name}_E{ec}"
    leaf_defs = []
    for name, leaf in all_leaves.items():
        if not name.startswith(prefix):
            continue
        known = hand.initial()
        for t, sg in leaf["extra"].items():
            hand.put(known, t, sg)
        steps = ",\n    ".join(render_step(known, entry) for entry in leaf["trace"])
        term = render_terminal(name, leaf, known)
        leaf_defs.append(f"def {name} : SupportLeaf :=\n  ⟨[{steps}],\n   {term}⟩")
    roots = []
    for dh in range(4):
        for dg in range(dh + 1):
            for rh, rg in [(False, False), (True, False), (True, True)]:
                if cell == "lower" and rg or cell == "upper" and not rh:
                    continue
                suffix = ("p" if rh else "m") + ("p" if rg else "m")
                name = f"{prefix}H{dh}F{dg}{suffix}"
                case = f"{dh}, {dg}, {str(rh).lower()}, {str(rg).lower()}"
                roots.append(f"  | {case} => some ({render_tree(name, splits)})")
    namespace = f"{BASE}.SupportTables.{prefix}".replace("Heilbronn.Ten.Corners.", "Heilbronn.Ten.")
    filename = TABLE / f"{prefix}.lean"
    filename.write_text(f"""module

public import {BASE}.SupportReplay
meta import Heilbronn.Common.DataReader

/-! The printed support cell {cell_name}, EC cut {ec}. -/

@[expose] public section

namespace {namespace}

set_option maxHeartbeats 0
set_option maxRecDepth 16384

{chr(10).join(leaf_defs)}

def root : Fin 4 → Fin 4 → Bool → Bool → Option SupportTree
{chr(10).join(roots)}
  | _, _, _, _ => none

theorem checked (dh dg : Fin 4) (rh rg : Bool) (horder : dg ≤ dh)
    (hsigns : rg = true → rh = true)
    (hcell : (.{cell} : Cell) = .lower → rg = false)
    (hub : (.{cell} : Cell) = .upper → rh = true) :
    ((root dh dg rh rg).map (fun t => t.check .{cell} .{cut} (supportRoot .{cell} .{cut} dh dg rh rg))) =
      some true := by
  fin_cases dh <;> fin_cases dg <;> cases rh <;> cases rg
  all_goals first
    | (exfalso; exact (by decide : ¬ _ ) horder)
    | (exfalso; exact (by decide : ¬ _ ) hsigns)
    | (exfalso; exact (by decide : ¬ _ ) hcell)
    | (exfalso; exact (by decide : ¬ _ ) hub)
    | decide +kernel

end {namespace}
""")


def main():
    TABLE.mkdir(parents=True, exist_ok=True)
    DATA.mkdir(parents=True, exist_ok=True)
    print_bounds()
    for cell in CELLS:
        counts, splits, leaves = hand.parse(cell)
        assert len(leaves) == sum(counts[:2])
        assert sum(len(q.get("products", [])) for q in leaves.values()) == counts[2]
        for ec in range(0 if cell == "II" else 1, 4):
            render_table(cell, ec, splits, leaves)


if __name__ == "__main__":
    main()
