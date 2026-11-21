#!/usr/bin/env python3
"""Connect each upper cap polynomial factor to its proof in Lean."""

from port_n10_same_upper_cap import LABELS, OUTPUT, rows


def labels(triangle):
    return tuple(LABELS.index(letter) for letter in triangle)


def area(indices):
    return "sarea " + " ".join(f"(V {i})" for i in indices)


def orientation(indices):
    inversions = sum(i > j for pos, i in enumerate(indices) for j in indices[pos + 1:])
    return (-1) ** inversions


def hull_pos(triangle):
    return "hV " + " ".join(map(str, triangle)) + " (by decide) (by decide)"


def hull_side(i, j, t):
    if i == t:
        return f"(by change 0 ≤ {area((i,j,t))}; rw [sarea_self₁₃])"
    if j == t:
        return f"(by change 0 ≤ {area((i,j,t))}; rw [sarea_self₂₃])"
    triple = (i, j, t)
    assert orientation(triple) == 1
    ordered = tuple(sorted(triple))
    evidence = hull_pos(ordered)
    if ordered == triple:
        return f"(({evidence}).le)"
    return (f"(by change 0 ≤ {area(triple)}; "
            f"rw [show {area(triple)} = {area(ordered)} by unfold sarea; ring]; "
            f"exact ({evidence}).le)")


def point_side(word, positive):
    i, j, x = labels(word)
    assert x == 8 and i < j
    if j == 6 and 1 <= i <= 4:
        return f"(hRadial {i - 1})"
    left, right = (i, j) if positive else (j, i)
    for triangle, fact in [((5, 6, 7), "B.X_fgh"), ((0, 5, 6), "B.X_afg")]:
        for k, (a, b) in enumerate(zip(triangle, triangle[1:] + triangle[:1])):
            if (a, b) == (left, right):
                edge = f"{fact}.{('1', '2.1', '2.2')[k]}"
                if positive:
                    return edge
                return (f"(by change {area((i,j,x))} < 0; "
                        f"rw [sarea_swap₁₂ (V {left}) (V {right}), neg_lt_zero]; exact {edge})")
        if all(t in (left, right) or orientation((left, right, t)) == 1 for t in triangle):
            sides = "\n      ".join(hull_side(left, right, t) for t in triangle)
            clear = f"B.area_ne {left} {right} 8 (by decide) (by decide) (by decide)"
            proof = (f"lt_of_le_of_ne (QuadrilateralThree.chord_nonneg (L := V {left}) (M := V {right})\n"
                     f"      {fact}\n      {sides}) ({clear}).symm")
            if positive:
                return f"({proof})"
            return (f"(by\n      change {area((i,j,x))} < 0\n"
                    f"      rw [sarea_swap₁₂ (V {left}) (V {right}), neg_lt_zero]\n"
                    f"      exact {proof.replace(chr(10), chr(10) + chr(32) * 2)})")
    raise ValueError(word)


def factor_proof(name):
    if name.startswith("L"):
        i = int(name[1:])
        if i < 22:
            return f"B.box_factor {i} (by decide)"
        return f"B.extra_factor {i} (by decide) (by decide)"
    specials = {"C_FGH": "cap_factor", "EP": "endpoint_factor", "EL": "left_ear_factor",
                "ER": "right_ear_factor", "SUP": "support_factor"}
    if name in specials:
        return f"B.{specials[name]}"
    i, j, k = labels(name[:3])
    positive = name[3] == "+"
    premise = f"({hull_pos((i, j, k))})" if k < 8 else point_side(name[:3], positive)
    return (f"B.triangle_nonneg {'true' if positive else 'false'} {i} {j} {k} "
            f"(by decide) (by decide) (by decide) {premise}")


def render(row, terms):
    factors = sorted({name for product, _ in terms for name in product.split("*")})
    lines = [f"theorem rowR{row}_geometry {{a h b c d e f : ℝ}} {{G X : Point}}",
             "    (B : Setting a h b c d e f G X)",
             "    (hV : IsConvexPolygon (capHull a h b c d e f G))",
             f"    (hRadial : RadialSigns (capHull a h b c d e f G) X {row - 1}) : False := by",
             "  let V := capNine a h b c d e f G X",
             f"  apply rowR{row}_false (unitCoordinates (physical a h b c d e f G X)) (unitCoordinates_mem B.box)",
             f"  simp only [factorsR{row}, List.forall_mem_cons]"]
    for name in factors:
        lines += ["  refine ⟨?_, ?_⟩", "  · exact " + factor_proof(name)]
    lines += ["  exact List.forall_mem_nil _"]
    return "\n".join(lines)


def main():
    header = """module

public import Heilbronn.Ten.SevenBoundary.SameUpperCap.Radial
public import Heilbronn.Ten.SevenBoundary.SameUpperCap.TableGeometry

/-! Every factor of the five upper cap rows follows from its placement and signs. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SameUpperCap

set_option maxRecDepth 8192
set_option maxHeartbeats 0
"""
    OUTPUT.with_name("Rows.lean").write_text(header + "\n" + "\n\n".join(render(*row) for row in rows())
        + "\n\nend Heilbronn.Ten.SevenBoundary.SameUpperCap\n")


if __name__ == "__main__":
    main()
