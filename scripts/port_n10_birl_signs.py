#!/usr/bin/env python3
"""Transcribe the initial signed determinant tables for the mixed opposite-side placements."""

from port_n10_iirl_signs import (
    ROOT, GENERATED as UPPER_TEMPLATE, HULL, NS, bracket, fact, flag, get,
    hull_orientation, halfplane_proof, chord_holds, source_data, write,
)

SOURCE = ROOT / "n10/hand/N6_BIRL_TABLES"
TARGET = ROOT / "Heilbronn/Ten/SixBoundary/OppositeCaps/MixedSigns"
LOWER_EDGES = {"HA", "AB", "BC"}
LOWER_SIDES = {"HA": "1", "AB": "2.1", "BC": "2.2.1", "CH": "2.2.2"}
UPPER_SIDES = {"HC": "1", "CE": "2.1", "EF": "2.2.1", "FH": "2.2.2"}
SQUARE_SIDES = {HULL[i]+HULL[(i+1)%8]: i for i in range(8)}

TEMPLATE = (UPPER_TEMPLATE
            .replace("OppositeCaps.Upper\n", "OppositeCaps.Mixed\n")
            .replace(".UpperSigns.", ".MixedSigns.")
            .replace("UpperPlacement", "MixedPlacement")
            .replace("p.upper_in_radial_octagon 0 p.upperP", "p.lower_in_radial_octagon")
            .replace("p.upper_in_radial_octagon 1 p.upperQ", "p.upper_in_radial_octagon"))


def cell_chord_holds(edge, point, crossing):
    i, j = map(HULL.index, edge)
    is_lower = point == "P"
    idx = 0 if is_lower else 1
    hull = "HCEF" if is_lower else "HABC"
    other_cell = "upper_hull" if is_lower else "lower_hull"
    propagation = "entry_side h0" if is_lower else "exit_side h1"
    assert all(hull_orientation(edge+c) >= 0 for c in hull + crossing)
    side = "\n".join("      · "+halfplane_proof(edge,c) for c in hull)
    endpoints = [f"(by {halfplane_proof(edge,c)})" for c in crossing]
    return f"""  have h{edge}{point} : 0 < sarea (V {i}) (V {j}) (X {idx}) := by
    have hs : 0 < sarea (V {i}) (V {j}) (X {1-idx}) := by
      apply lt_of_le_of_ne _ (p.chord_ne (i := {i}) (j := {j}) (by decide) {1-idx}).symm
      apply sarea_nonneg_of_hull p.{other_cell}
      intro z hz
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
{side}
    exact hc.{propagation} {endpoints[0]} {endpoints[1]} hs
"""


def render(name, geom):
    first, second = name.split("_")
    if first not in LOWER_EDGES:
        first, second = second, first
    i, j = (HULL.index(edge[0]) for edge in (first, second))
    arc = first+second
    assert len(set(arc)) == 4
    rows, proofs, chords = [], [], []
    for w, sign in geom.items():
        rows.append(fact(w, sign > 0))
        free = [point for point in w if point in "PQ"]
        converted = True
        if not free:
            word = "".join(sorted(w, key=HULL.index))
            points = " ".join(str(HULL.index(c)) for c in word)
            assert get(geom, word) > 0
            proof = f"p.convex {points} (by decide) (by decide)"
        elif len(free) == 2:
            q = next(c for c in w if c not in "PQ")
            k = HULL.index(q)
            word = "PQ"+q
            converted = get(geom, word) > 0
            assert converted == ((j-i)%8 < (k-i)%8 or i == k)
            lemma = "lineWord_true" if converted else f"(lineWord_false (p.line_ne {k}))"
            proof = f"{lemma}.mp ((hc.signs {k}).trans (by decide))"
        else:
            q = free[0]
            edge = "".join(c for c in w if c != q)
            if get(geom, edge+q) < 0:
                edge = edge[::-1]
            word = edge+q
            assert get(geom, word) > 0
            bounds = LOWER_SIDES if q == "P" else UPPER_SIDES
            region = "lowerP" if q == "P" else "upperQ"
            if edge in bounds:
                proof = f"p.{region}.{bounds[edge]}"
            elif edge in SQUARE_SIDES:
                proof = f"h{int(q == 'Q')} {SQUARE_SIDES[edge]}"
            else:
                if all(hull_orientation(edge+c) >= 0 for c in arc):
                    chords.append(chord_holds(edge, q, arc))
                else:
                    chords.append(cell_chord_holds(edge, q, first if q == "P" else second))
                proof = "h"+edge+q
        proofs.append(f"Bracket.fact_intro {bracket(word)} {flag(converted)} ({proof})")
    values = {
        "PAIR": first+"/"+second, "NS": NS, "NAME": name, "DATA": ",\n    ".join(rows),
        "FIRST": str(i), "SECOND": str(j),
        "HULL": ", ".join(f"V {HULL.index(v)}" for v in arc),
        "CHORDS": "".join(chords).rstrip(), "FACTS": ",\n    ".join(proofs),
    }
    out = TEMPLATE
    for key, value in values.items():
        out = out.replace("@"+key+"@", value)
    return out


def main():
    TARGET.mkdir(exist_ok=True)
    for source in sorted(SOURCE.iterdir()):
        if not source.is_dir() or source.name in {"AB_EFlowx", "AB_EFlowy"}:
            continue
        name = source.name.removesuffix("good")
        geom = source_data(source/"domain.md")
        if name == "AB_EF":
            assert all(source_data(SOURCE/(name+suffix)/"domain.md") == geom
                       for suffix in ("lowx", "lowy"))
        write(TARGET/(name.replace("_", "")+".lean"), render(name, geom))


if __name__ == "__main__":
    main()
