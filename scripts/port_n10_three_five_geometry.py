#!/usr/bin/env python3
"""Produce Lean proof applications for the ten printed three-five branches.

The manuscript's sign catalogue selects the arguments to the geometric
lemmas. Lean checks each occupancy and separation from actual sign premises,
as well as coverage of all assignments to the eight branching signs.
"""

from pathlib import Path
import re
import sys

from port_n10_eight_tables import HAND, LABELS, TABLES, read_rows

sys.path.insert(0, str(HAND))
from check_n8_three_five import BASIC, inside, signof  # noqa: E402

SOURCE = HAND / "N8_THREE_FIVE.md"
SPLITS = ["BHO", "DHO", "EHP", "AGO", "BGO", "CHO", "CFP", "BFP"]
CAPS = ["CDH", "DGH", "ABE", "BEF", "CGH", "CDG", "ABF"]


def seq(word):
    return ", ".join(str(LABELS.index(letter)) for letter in word)


def sign(signed):
    return "true" if signed == "+" else "false"


def fact(word, positive):
    return f"(({seq(word)}), {sign('+' if positive else '-')})"


def evidence(word, positive=True):
    key = "".join(sorted(word, key=LABELS.index))
    parity = (-1) ** sum(
        LABELS.index(word[i]) > LABELS.index(word[j])
        for i in range(3) for j in range(i + 1, 3)
    )
    result = f"hs {fact(key, positive == (parity == 1))} (by decide)"
    if word == key:
        return result
    i, j, k = (LABELS.index(ch) for ch in word)
    u, v, w = (LABELS.index(ch) for ch in key)
    known_sign = positive == (parity == 1)
    signed_area = lambda x, y, z, p: (("0 < " if p else "") +
        f"sarea (Q {x}) (Q {y}) (Q {z})" + ("" if p else " < 0"))
    return (f"by have hs' : {signed_area(u, v, w, known_sign)} := {result}; "
            f"change {signed_area(i, j, k, positive)}; "
            "unfold sarea at hs' ⊢; linarith only [hs']")



def edges(word, point):
    return "⟨" + ", ".join(evidence(word[i] + word[(i + 1) % len(word)] + point)
                           for i in range(len(word))) + "⟩"


def min_proof(points):
    return (f"(by apply min_sub hmin _ ![{seq(points)}] (by decide) (by decide); "
            "intro i; fin_cases i <;> rfl)")


def indices(word, names):
    return " ".join(f"({name} := {LABELS.index(point)})" for name, point in zip(names, word))


def point_args(hull):
    vertices = " ".join(f"({name} := Q {LABELS.index(point)})" for name, point in zip("ABCD", hull))
    return vertices + " (O := O) (P := P)"


def factor_proof(name, known):
    if name.startswith("L"):
        i = int(name[1:])
        if i in (36, 37):
            return f"exact hL{i}"
        return f"exact base_affineFactor_nonneg B hmin hO hP .threeFive {i} (by decide)"
    if name.startswith("T"):
        positivity = name[1] == "+"
        return (f"exact triangleFactor_nonneg {indices(name[2:], ['i', 'j', 'l'])} "
                "(by decide) (by decide) (by decide) hmin "
                f"{sign(name[1])} ({evidence(name[2:], positivity)}).le")
    if name.startswith("K_"):
        triangle = name[2:]
        if triangle == "AEF":
            return "exact capFactor_nonneg (i := 0) (j := 4) (l := 5) (sarea_AEF_lt hA hmin).le"
        index = CAPS.index(triangle)
        access = ".2" * index + (".1" if index < 6 else "")
        return f"exact capFactor_nonneg {indices(triangle, ['i', 'j', 'l'])} hcap{access}.le"
    if name.startswith("C_"):
        _, hull, count = name.split("_")
        count = int(count)
        points = [point for point in "OP" if inside(hull, point, known)][:count]
        prefix = "triangle" if len(hull) == 3 else "quad"
        suffix = "one" if count == 1 else "two"
        method = f"{prefix}_occupancyFactor_{suffix}_nonneg"
        proofs = [edges(hull, p) for p in points]
        if prefix == "quad" and count == 2:
            proofs.insert(0, convex(hull))
        names = ["i", "j", "l"] + (["m"] if prefix == "quad" else [])
        names += ["k", "n" if prefix == "quad" else "m"][:count]
        return (f"exact {method} {indices(hull + ''.join(points), names)}\n"
                f"      {min_proof(hull + ''.join(points))} " + " ".join(proofs))
    if name.startswith("R_"):
        _, hull, diag = name.split("_")
        other = [hull[0] + hull[2], hull[1] + hull[3]]
        def separated(i):
            di = other[i]
            ep = [f"({evidence(di + pt, signof(di + pt, known) > 0)})" for pt in "OP"]
            method = "mul_neg_of_pos_of_neg" if signof(di + "O", known) > 0 else "mul_neg_of_neg_of_pos"
            return f"({method} {ep[0]} {ep[1]})"
        positive = LABELS.index(diag[1]) >= 5
        spread = "spread_ac" if diag == other[0] else "spread_bd"
        return (f"apply spreadFactor_nonneg_of_bound {indices(hull + diag, ['a₀', 'b₀', 'c₀', 'd₀', 'i', 'j'])} "
                f"{sign('+' if positive else '-')} (29 / 5)\n"
                f"    simpa only [Rat.cast_div, Rat.cast_ofNat] using\n"
                f"      {spread} {point_args(hull)} {convex(hull)}\n"
                f"        {edges(hull, 'O')} {edges(hull, 'P')}\n"
                f"      {separated(1)} {separated(0)} {min_proof(hull + 'OP')}")
    raise ValueError(f"unexpected factor {name}")


def convex(word):
    return "⟨" + ", ".join(evidence("".join(
        word[(i + j) % 4] for j in range(3))) for i in range(4)) + "⟩"


def array(lines):
    return "[\n" + ",\n".join("  " + line for line in lines) + "]"


def base_proof(word, positive):
    i, j, k = [LABELS.index(c) for c in word]
    if k < 8:
        assert positive
        return f"exact convex {i} {j} {k} (by decide) (by decide)"
    if j == 8 and k == 9:
        return f"exact {'positiveOP' if positive else 'negativeOP'} {i} (by decide)"
    point = LABELS[k]
    if (j < 5 or i >= 5) and positive:
        return f"exact placement.arc{point} {i} {j} (by decide) (by decide)"
    if j == i + 1 and positive:
        return f"exact {point}in {i}"
    if i == 0 and j == 7 and not positive:
        return (
            f"change sarea (0, a) (0, h) {point} < 0\n"
            f"    rw [sarea_swap₁₂ (0, h) (0, a) {point}]\n"
            f"    exact neg_lt_zero.mpr ({point}in 7)"
        )
    field = word.lower()
    assert field in "afo afp agp dgo chp bgp eho bfo cfo dfo ego bhp".split(), field
    return f"exact placement.{field}"


def cover(rows, candidates, known=None, indent="  "):
    if known is None:
        known = {}
    if len(candidates) == 1:
        row = candidates[0]
        assert all(known[k] == v for k, v in rows[row].items())
        return "\n".join([
            f"{indent}refine ⟨{row}, ?_⟩",
            f"{indent}intro f hf",
            f"{indent}simp only [branches, Matrix.cons_val, List.mem_cons, List.not_mem_nil, or_false] at hf",
            f"{indent}rcases hf with " + " | ".join(["rfl"] * len(rows[row])) +
            ("; assumption" if len(rows[row]) == 1 else " <;> assumption"),
        ])
    key = next(k for k in SPLITS if k not in known and all(k in rows[i] for i in candidates)
               and len({rows[i][k] for i in candidates}) == 2)
    tag = f"hw{SPLITS.index(key)}"
    result = [f"{indent}cases {tag} : w {SPLITS.index(key)}"]
    for value in (False, True):
        result.append(f"{indent}case {sign('+' if value else '-')} =>")
        result.append(cover(rows, [i for i in candidates if rows[i][key] == value],
                            known | {key: value}, indent + "  "))
    return "\n".join(result)


def main():
    headings = re.findall(r"^### Row (\d+): ([A-HOP+,-]+)$", SOURCE.read_text(), re.M)
    branches = [dict((token[:3], token[3] == "+") for token in row.split(","))
                for _, row in headings]
    header = (Path(__file__).with_name("n10_three_five_geometry.lean.inc")).read_text()
    header = header.replace("$COVER", cover(branches, list(range(len(branches)))))
    header = header.replace("$BASESIGNLIST", array(fact(word, value > 0) for word, value in sorted(BASIC.items())))
    header = header.replace("$PATTERN", " | ".join(["rfl"] * len(BASIC)))
    header = header.replace("$BASEPROOFS", "\n".join(
        f"  · {base_proof(word, sign > 0)}" for word, sign in sorted(BASIC.items())))
    header = header.replace("$SPLITS", ", ".join(f"({seq(word)})" for word in SPLITS))
    header = header.replace("$BRANCHES", ",\n  ".join(
        "[" + ", ".join(f"({SPLITS.index(word)}, {sign('+' if pos else '-')})"
                         for word, pos in row.items()) + "]" for row in branches))
    rows = []
    for (row, entries), branch in zip(read_rows(SOURCE), branches, strict=True):
        known = BASIC | {word: 1 if pos else -1 for word, pos in branch.items()}
        factors = sorted({name for term, _ in entries for name in term.split("*")})
        proofs = [factor_proof(name, known) for name in factors]
        n = len(proofs)
        rows.append(f'''private theorem excludeRow{row}
    (hs : SignsHold Q (baseSigns ++ rowSigns ({int(row)-1} : Fin 10)))
    (hL36 : 0 ≤ (affineFactor .threeFive 36).eval z)
    ({'hL37' if 'L37' in factors else '_hL37'} : 0 ≤ (affineFactor .threeFive 37).eval z) : False := by
  have B := boundaryBounds_of_min hA hmin
  have hcap := sarea_symmetry_caps hA hmin
  apply row{row}_false z (unitCoordinates_mem (literalCoordinates_mem B hmin hO hP))
  simp only [factors{row}, List.forall_mem_cons]
  refine ⟨{", ".join("?_" for _ in range(n))}, List.forall_mem_nil _⟩
''' + "\n".join("  · " + proof for proof in proofs))
    text = header.replace("$ROWS", "\n\n".join(rows)).replace("$APPLY", "\n".join(
        f"  · exact excludeRow{row} hA hmin hO hP (hBasic.append hbranch) hL36 hL37"
        for row, _ in headings))
    (TABLES / "ThreeFiveGeometry.lean").write_text(text)


if __name__ == "__main__":
    main()
