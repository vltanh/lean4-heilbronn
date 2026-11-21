#!/usr/bin/env python3
"""Link the nine quadrilateral sums to Lean proofs of their geometric factors."""

import re
from port_n10_quadrilateral_three import LABELS, OUTPUT, ROWS, get, read_rows, signs
from check_quadrilateral_three import SECTORS, canonical, members


def label(index):
    return f"(V {index})"


def area(indices):
    return "sarea " + " ".join(map(label, indices))


def words(indices):
    return "".join(LABELS[i] for i in indices)


def ids(word):
    return tuple(LABELS.index(letter) for letter in word)


def statement(indices, sign):
    return (f"0 < {area(indices)}" if sign == 1 else f"{area(indices)} < 0")


class Proof:
    def __init__(self, row):
        self.row = row
        self.signs = {}
        self.facts = {}
        self.used = set()

    def add(self, tri, sign, evidence):
        key, polarity = canonical(tri, sign)
        if key in self.signs:
            assert self.signs[key] == polarity
            return
        self.signs[key] = polarity
        name = f"h{words(key)}"
        if tuple(tri) == key:
            rhs = evidence
        else:
            parity = 1 if polarity == sign else -1
            rhs = f"by\n    have h := ({evidence} : {statement(tri, sign)})\n"
            expr = area(tri)
            sorted_expr = area(key)
            rhs += (f"    rw [show {expr} = {'-' if parity == -1 else ''}{sorted_expr} "
                    "by unfold sarea; ring] at h\n    linarith only [h]")
        self.facts[name] = f"  have {name} : {statement(key, polarity)} := {rhs}"

    def check(self, tri, polarity):
        assert get(self.signs, tri) == polarity, (self.row, tri, polarity)
        key, sign = canonical(tri, polarity)
        name = f"h{words(key)}"
        self.used.add(name)
        if tuple(tri) == key:
            return name
        parity = 1 if polarity == sign else -1
        rhs = (f"(by rw [show {area(tri)} = {'-' if parity == -1 else ''}{area(key)} "
               "by unfold sarea; ring]; "
               f"linarith only [{name}])")
        return rhs

    def side(self, i, j, k):
        if k == i:
            return "(by rw [sarea_self₁₃])"
        if k == j:
            return "(by rw [sarea_self₂₃])"
        assert get(self.signs, (i, j, k)) == 1, (self.row, (i, j, k))
        return f"(show 0 ≤ {area((i,j,k))} from (show {statement((i,j,k),1)} from {self.check((i,j,k),1)}).le)"

    def inside(self, hull, point):
        return "⟨" + ", ".join(self.check((a, b, point), 1)
                                for a, b in zip(hull, hull[1:] + hull[:1])) + "⟩"

    def seed(self, mesh, tokens):
        for word, term in zip(("ABC", "ABD", "ACD", "BCD"), ("h.b_pos", "h.a_pos", "h.b_lt_one", "h.a_lt_one")):
            self.add(ids(word), 1, f"by linarith only [det{word}, {term}]")
        pattern = ROWS[self.row][0]
        for point, (sx, sy) in enumerate(SECTORS[pattern], 4):
            name = LABELS[point]
            for (a, b), projection in zip(((0, 1), (1, 2), (2, 3), (3, 0)), ("1", "2.1", "2.2.1", "2.2.2")):
                self.add((a, b, point), 1, f"h.{name}_in.{projection}")
            for chord, coordinate, sign in [("AC", 2 * point - 5, sy), ("BD", 2 * point - 6, -sx)]:
                expected = f"z {coordinate}"
                if sign == -1:
                    expected = "-" + expected
                if chord == "BD" and sign == 1:
                    expected = f"-(-z {coordinate})"
                order = f"0 < {expected}" if sign == 1 else f"{expected} < 0"
                self.add((*ids(chord), point), sign,
                         f"by rw [diag_{chord}]; change {order}; linarith only "
                         f"[h.magnitude_pos {coordinate} (by decide) (by decide)]")
        if mesh:
            x, y, z = ids(mesh)
            a, b, c = ids("ACD")
            for i, tri in enumerate(((a,b,z), (b,c,x), (c,a,y), (a,z,y), (b,x,z), (c,y,x),
                                     (z,x,y), (a,z,x), (b,x,y), (c,y,z), (a,x,y), (b,y,z), (c,z,x)), 1):
                self.add(tri, 1, f"mesh{i}")
        for token in tokens:
            word = token[:3]
            self.add(ids(word), 1 if token[-1] == "+" else -1, f"given{word}")

    def infer(self, token, reason):
        match = re.fullmatch(r"(.) inside (...); all vertices on the (nonnegative|nonpositive) side of (..)", reason)
        point, hull, side, chord = match.groups()
        point, hull, chord = LABELS.index(point), ids(hull), ids(chord)
        if get(self.signs, hull) != 1:
            hull = hull[0], hull[2], hull[1]
        if side == "nonpositive":
            chord = chord[::-1]
        i, j = chord
        reason = (f"by\n    exact lt_of_le_of_ne (chord_nonneg (L := {label(i)}) (M := {label(j)})\n"
                  f"      {self.inside(hull, point)}\n      "
                  + "\n      ".join(self.side(i,j,p) for p in hull)
                  + f") (clearance_ne h.clearance {i} {j} {point} (by decide) (by decide) (by decide)).symm")
        # Keep one proof for the orientation delivered by the interpolation rule.
        tri = (*chord, point)
        key, polarity = canonical(tri, 1)
        if tri != key:
            oriented = f"inferred{token[:3]}"
            self.facts[oriented] = f"  have {oriented} : {statement(tri,1)} := {reason}"
            reason = oriented
        self.add(tri, 1, reason)

    def factor(self, name):
        if name.startswith("L"):
            i = int(name[1:])
            if i < 16:
                return f"affine_box_nonneg h.box {i} (by decide)"
            part = i - 15
            return (f"by simp [affineFactor, σ]; linarith only [h.spreads.{part}]")
        if not name.startswith("C_"):
            word, sg = name[:3], name[3] == "+"
            tri = ids(word)
            return (f"signed_factor_nonneg h.clearance {' '.join(map(str,tri))} (by decide) (by decide) (by decide) "
                    f"{'true' if sg else 'false'} "
                    f"{'(neg_pos.mpr ' + self.check(tri, -1) + ')' if not sg else self.check(tri, 1)}")
        _, word, count = name.split("_")
        count = int(count)
        polygon = ids(word)
        points = members(word, self.row)[:count]
        assert count in (1, 2)
        if len(polygon) == 3:
            positive = get(self.signs, polygon) == 1
            orient = polygon if positive else (polygon[0], polygon[2], polygon[1])
            tri = "one_triangle_cost" if count == 1 else "two_triangle_cost"
            args = " ".join(map(str, (*orient, *points)))
            premises = " ".join(self.inside(orient, pt) for pt in points)
            result = f"by\n      have hcap := {tri} h.clearance {args} (by decide) {premises}\n"
            pattern = ROWS[self.row][0]
            a, b, c = polygon
            result += (f"      simp only [occupancyFactor, eval_minus, eval_signed, eval_k, {'ite_true' if positive else 'Bool.false_eq_true, ite_false'}]\n"
                       f"      rw [eval_tri_at .{pattern} z {a} {b} {c} (by decide) (by decide) (by decide)]\n"
                       "      norm_num [σ, K]\n")
            if not positive:
                result += f"      rw [sarea_swap₂₃ {label(a)} {label(b)} {label(c)}] at hcap\n"
            return result + "      linarith only [hcap]"
        assert count == 1
        args = " ".join(map(str, (*polygon, points[0])))
        pattern = ROWS[self.row][0]
        a,b,c,d = polygon
        return (f"by\n      have hcap := one_quad_cost h.clearance {args} (by decide) {self.inside(polygon, points[0])}\n"
                "      simp only [occupancyFactor, eval_minus, eval_plus, eval_k]\n"
                f"      rw [eval_tri_at .{pattern} z {a} {b} {c} (by decide) (by decide) (by decide), eval_tri_at .{pattern} z {a} {c} {d} (by decide) (by decide) (by decide)]\n"
                "      norm_num [σ]\n      linarith only [hcap]")

    def used_facts(self):
        changed = True
        while changed:
            extra = {name for key in self.used for name in re.findall(r"\b(?:h[A-Z]{3}|inferred[A-Z]{3})\b", self.facts[key])
                     if name in self.facts}
            changed = not extra.issubset(self.used)
            self.used.update(extra)
        return [line for name, line in self.facts.items() if name in self.used]


def render(row, entries):
    pattern, mesh, tokens = ROWS[row]
    g = Proof(row)
    g.seed(mesh, tokens)
    for token, reason in signs(row)[1]:
        g.infer(token, reason)
    factors = sorted({name for product, _ in entries for name in product.split("*")})
    bodies = [g.factor(name) for name in factors]
    assumptions = [f"    (h : Placement .{pattern} z)"]
    if mesh:
        assumptions.append("    (hm : MeshLabelled " + " ".join(f"(config .{pattern} z {i})" for i in (*ids("ACD"), *ids(mesh))) + ")")
    for token in tokens:
        assumptions.append(f"    (given{token[:3]} : " + statement(ids(token[:3]), 1 if token[-1] == "+" else -1).replace("(V ", f"(config .{pattern} z ") + ")")
    facts = g.used_facts()
    mesh_binders = ["mesh" + str(i) if any(re.search(rf"\bmesh{i}\b", line) for line in facts) else "-" for i in range(1,14)]
    lines = [f"theorem row{row}_geometry {{z : ℕ → ℝ}}", *assumptions, "    : False := by", f"  let V := config .{pattern} z"]
    if mesh or any("det" in line for line in facts):
        names = [f"det{word}" if (word == "ACD" and mesh) or any(f"det{word}" in line for line in facts) else "-" for word in ("ABC", "ABD", "ACD", "BCD")]
        lines.append("  obtain ⟨" + ", ".join(names) + f"⟩ := hull_determinants (p := .{pattern}) (z := z)")
    if mesh:
        lines += ["  have hp : 0 < sarea (V 0) (V 2) (V 3) := by linarith only [detACD, h.b_lt_one]",
                  "  obtain ⟨" + ", ".join(mesh_binders) + "⟩ := mesh_ccw hp hm"]
    lines += facts
    lines += [f"  apply row{row}_false (unitCoordinates .{pattern} z) (unitCoordinates_mem h.box)",
              f"  simp only [factors{row}, List.forall_mem_cons]"]
    for body in bodies:
        lines += ["  refine ⟨?_, ?_⟩", "  · exact " + body]
    lines += ["  exact List.forall_mem_nil _"]
    return "\n".join(lines)


def main():
    header = """module

public import Heilbronn.Ten.Hulls.QuadrilateralThree.Tables
public import Heilbronn.Ten.Hulls.QuadrilateralThree.Spread

/-! Geometric verification of the nine printed quadrilateral capacity rows. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.QuadrilateralThree

open Cert.Expr
open Heilbronn.Nine.CornerFamilies (MeshLabelled mesh_ccw)

set_option maxRecDepth 8192
set_option maxHeartbeats 0
"""
    OUTPUT.with_name("Rows.lean").write_text(header + "\n" + "\n\n".join(render(row, entries)
        for row, entries, _ in read_rows()) + "\n\nend Heilbronn.Ten.QuadrilateralThree\n")


if __name__ == "__main__":
    main()
