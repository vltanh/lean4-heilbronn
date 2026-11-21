#!/usr/bin/env python3
"""Transcribe the ten square quadrilateral rows and their geometric factors."""

import re

import port_n10_quadrilateral_three as affine
import port_n10_quadrilateral_three_geometry as geometry
import check_square_quadrilateral_three as source

ROOT = affine.ROOT
OUTPUT = ROOT / "Heilbronn/Ten/Hulls/SquareQuadrilateralThree"
DATA = ROOT / "Heilbronn/Ten/Data/SquareQuadrilateralThree"
ROWS = source.q.ROWS
signs = source.q.signs
get = source.q.get
members = source.q.members
ids = geometry.ids
area = geometry.area
statement = geometry.statement
label = geometry.label
affine.ROWS = geometry.ROWS = ROWS


def arguments(indices):
    return " ".join(map(str, indices))


def mesh_ear(row, name):
    x, y, z = ROWS[row][1]
    return ("AC" + z, "CD" + x, "DA" + y).index(name[2:])


def factor(row, name):
    pattern, mesh, _ = ROWS[row]
    if name == "M_connectors":
        return f"connectorFactor .{pattern} {arguments(ids(mesh))}"
    if name.startswith("M_"):
        return f"earFactor .{pattern} {arguments(ids(name[2:]))}"
    if name == "S_ABPD_AP+":
        return "spreadFactor"
    return affine.factor(name, row) + " .square"


def render_table(row, entries):
    factors = sorted({name for product, _ in entries for name in product.split("*")})
    indices = {name: i for i, name in enumerate(factors)}
    terms = [
        f"{weight} " + " ".join(map(str, sorted(indices[name] for name in product.split("*"))))
        for product, weight in entries
    ]
    (DATA / f"{row}.txt").write_text("\n".join(terms) + "\n")
    return "\n".join([
        f"/-- The factors in the manuscript's row {row}. -/",
        f"def factors{row} : List Expr := [",
        *[f"  {factor(row, name)}{',' if i + 1 < len(factors) else ']'} -- {name}"
          for i, name in enumerate(factors)],
        "",
        f"private def weights{row} : List (ℤ × List ℕ) :=",
        f'  term_rows% "../../Data/SquareQuadrilateralThree/{row}.txt"',
        "",
        f"/-- The {len(entries)} printed terms in row {row} give a contradiction. -/",
        f"theorem row{row}_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)",
        f"    (h : ∀ e ∈ factors{row}, 0 ≤ e.eval z) : False :=",
        f"  TableCertificate.row_false factors{row} weights{row} (by decide +kernel) z hz h",
    ])


class Proof(geometry.Proof):
    def eval_tri(self, word):
        pattern = ROWS[self.row][0]
        indices = arguments(ids(word))
        return f"eval_tri_at .{pattern} z {indices} (by decide) (by decide) (by decide) .square"

    def convex(self, hull):
        sides = [hull[i:] + hull[:i] for i in range(4)]
        return "⟨" + ", ".join(self.check(rotate[:3], 1) for rotate in sides) + "⟩"

    def separation(self, chord, p, q):
        a, b = ids(chord)
        tri_p, tri_q = (a, b, p), (a, b, q)
        sign = get(self.signs, tri_p)
        lemma = "mul_neg_of_pos_of_neg" if sign == 1 else "mul_neg_of_neg_of_pos"
        return f"({lemma} {self.check(tri_p, sign)} {self.check(tri_q, -sign)})"

    def factor(self, name):
        if name.startswith("L") and int(name[1:]) >= 16:
            projection = int(name[1:]) - 15
            return (f"by\n      have hspread := h.spreads.{projection}\n"
                    "      simp [affineFactor, Threshold.rat]\n"
                    "      norm_num [Threshold.real] at hspread\n"
                    "      linarith only [hspread]")
        if name.startswith("M_"):
            if name == "M_connectors":
                x, y, z = ROWS[self.row][1]
                expr = "connectorFactor"
                triangles = [f"A{z}{y}", f"C{x}{z}", f"D{y}{x}"]
                proj = "1"
            else:
                expr = "earFactor"
                triangles = ["ACD", name[2:]]
                proj = ("2.1", "2.2.1", "2.2.2")[mesh_ear(self.row, name)]
            return (f"by\n      simp only [{expr}, eval_minus, {'eval_plus, ' if expr == 'connectorFactor' else ''}eval_k]\n"
                    f"      rw [{', '.join(map(self.eval_tri, triangles))}]\n"
                    f"      norm_num [J, Threshold.rat]\n"
                    f"      linarith only [hmeshCosts.{proj}]")
        if name == "S_ABPD_AP+":
            rotated = ids("BPDA")
            p, q = ids("QR")
            return (f"by\n      have hspread := abpd_spread h {self.convex(rotated)}\n"
                    f"        {self.inside(rotated, p)} {self.inside(rotated, q)}\n"
                    f"        {self.separation('BD', p, q)} {self.separation('PA', p, q)}\n"
                    "      simp only [spreadFactor, eval_minus, eval_plus, eval_k]\n"
                    f"      rw [{', '.join(map(self.eval_tri, ('ABP', 'APD', 'PQR', 'AQR')))}]\n"
                    "      norm_num [Threshold.rat, Threshold.real] at hspread ⊢\n"
                    "      linarith only [hspread]")
        if name == "C_ABPD_2":
            hull = ids("ABPD")
            p, q = ids("QR")
            return (f"by\n      have hcap := two_quad_cost h.clearance {arguments((*hull, p, q))} (by decide)\n"
                    f"        {self.convex(hull)} {self.inside(hull, p)} {self.inside(hull, q)}\n"
                    "      simp only [occupancyFactor, eval_minus, eval_plus, eval_k]\n"
                    f"      rw [{self.eval_tri('ABP')}, {self.eval_tri('APD')}]\n"
                    "      norm_num [Threshold.rat, Threshold.real] at hcap ⊢\n"
                    "      linarith only [hcap]")
        body = super().factor(name)
        if name.startswith("C_"):
            body = re.sub(r"(eval_tri_at [^\]\n]+?\(by decide\) \(by decide\) \(by decide\))",
                          r"\1 .square", body)
            body = body.replace("norm_num [σ, K]", "norm_num [Threshold.rat, Threshold.real, K] at hcap ⊢")
            body = body.replace("norm_num [σ]", "norm_num [Threshold.rat, Threshold.real] at hcap ⊢")
        return body


def render_geometry(row, entries):
    pattern, mesh, tokens = ROWS[row]
    g = Proof(row)
    g.seed(mesh, tokens)
    for token, reason in signs(row)[1]:
        g.infer(token, reason)
    factors = sorted({name for product, _ in entries for name in product.split("*")})
    bodies = [g.factor(name) for name in factors]
    assumptions = [f"    (h : Placement .{pattern} z .square)"]
    if mesh:
        indices = (*ids("ACD"), *ids(mesh))
        points = " ".join(f"(config .{pattern} z {i})" for i in indices)
        assumptions.append(f"    (hm : MeshLabelled {points})")
    facts = g.used_facts()
    for token in tokens:
        word = token[:3]
        name = f"given{word}"
        if not any(name in line for line in facts):
            name = "_" + name
        value = statement(ids(word), 1 if token[-1] == "+" else -1)
        assumptions.append(f"    ({name} : {value.replace('(V ', f'(config .{pattern} z ')})")
    lines = [f"theorem row{row}_geometry {{z : ℕ → ℝ}}", *assumptions,
             "    : False := by", f"  let V := config .{pattern} z"]
    if mesh or any("det" in line for line in facts):
        names = [f"det{word}" if (word == "ACD" and mesh) or any(f"det{word}" in line for line in facts)
                 else "-" for word in ("ABC", "ABD", "ACD", "BCD")]
        lines.append("  obtain ⟨" + ", ".join(names) + f"⟩ := hull_determinants (p := .{pattern}) (z := z)")
    if mesh:
        lines.append("  have hp : 0 < sarea (V 0) (V 2) (V 3) := by linarith only [detACD, h.b_lt_one]")
        if any(name.startswith("M_") for name in factors):
            args = arguments((*ids("ACD"), *ids(mesh)))
            lines += [f"  have hmeshCosts := mesh_costs h.clearance {args} (by decide) hp hm",
                      "  dsimp only at hmeshCosts", "  norm_num [Threshold.real] at hmeshCosts"]
        binders = ["mesh" + str(i) if any(re.search(rf"\bmesh{i}\b", line) for line in facts) else "-"
                   for i in range(1, 14)]
        if any(binder != "-" for binder in binders):
            lines.append("  obtain ⟨" + ", ".join(binders) + "⟩ := mesh_ccw hp hm")
    lines += facts
    lines += [f"  apply row{row}_false (unitCoordinates .{pattern} z .square) (unitCoordinates_mem h.box)",
              f"  simp only [factors{row}, List.forall_mem_cons]"]
    for body in bodies:
        lines += ["  refine ⟨?_, ?_⟩", "  · exact " + body]
    lines += ["  exact List.forall_mem_nil _"]
    return "\n".join(lines)


TABLE_HEADER = """module

public import Heilbronn.Ten.Hulls.QuadrilateralThree.Factors
meta import Heilbronn.Common.DataReader

/-! The ten sums printed in `n10/hand/SQUARE_QUADRILATERAL_THREE.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SquareQuadrilateralThree

open Cert Cert.Expr QuadrilateralThree

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- The connectors in the mesh on the upper triangle. -/
def connectorFactor (p : Pattern) (x y z : ℕ) : Expr :=
  tri p 0 z y .square + tri p 2 x z .square + tri p 3 y x .square -
    k ((J - 4) * Threshold.square.rat)

/-- The remainder of the upper triangle after deleting an ear. -/
def earFactor (p : Pattern) (i j l : ℕ) : Expr :=
  tri p 0 2 3 .square - tri p i j l .square - k ((J - 1) * Threshold.square.rat)

/-- The spread across AP in the subquadrilateral ABPD. -/
def spreadFactor : Expr :=
  tri .adjacent 0 1 4 .square + tri .adjacent 0 4 3 .square -
    k (6 * Threshold.square.rat) +
    (tri .adjacent 4 5 6 .square - tri .adjacent 0 5 6 .square)
"""

ROW_HEADER = """module

public import Heilbronn.Ten.Hulls.SquareQuadrilateralThree.Tables
public import Heilbronn.Ten.Hulls.SquareQuadrilateralThree.Geometry

/-! Geometric verification of the ten square quadrilateral capacity rows. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SquareQuadrilateralThree

open Cert.Expr QuadrilateralThree
open Heilbronn.Nine.CornerFamilies (MeshLabelled mesh_ccw)

set_option maxRecDepth 8192
set_option maxHeartbeats 0
"""


def main():
    rows = [(row, entries) for row, entries, _ in source.read_rows()]
    assert len(rows) == 10
    assert sum(len(entries) for _, entries in rows) == 153
    DATA.mkdir(parents=True, exist_ok=True)
    footer = "\n\nend Heilbronn.Ten.SquareQuadrilateralThree\n"
    (OUTPUT / "Tables.lean").write_text(TABLE_HEADER + "\n" +
        "\n\n".join(render_table(*row) for row in rows) + footer)
    (OUTPUT / "Rows.lean").write_text(ROW_HEADER + "\n" +
        "\n\n".join(render_geometry(*row) for row in rows) + footer)


if __name__ == "__main__":
    main()
