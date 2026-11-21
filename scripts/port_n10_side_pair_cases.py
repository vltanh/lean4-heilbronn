#!/usr/bin/env python3
"""Transcribe the three side-pair certificate sums from the two manuscript notes."""

import re
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "n10/hand"))
import check_n6_side_pair_opposite as opposite
import check_n6_one_lower_side_pair_top as top

OUTPUT = ROOT / "Heilbronn/Ten/SixBoundary/SidePairCases"
DATA = ROOT / "Heilbronn/Ten/Data/SidePairCases"
LABELS = "AHBCEFPQRS"


def args(word):
    return " ".join(str(LABELS.index(ch)) for ch in word)


def factor(name, mode):
    a,b,c,e,f,h,p,q,u,v,r,w,j,k = (f"coordinate {mode} {i}" for i in range(14))
    if name.startswith("L") and name[1:].isdigit():
        i = int(name[1:])
        if mode == ".opposite":
            i = [0,1,2,3,4,5,8,9,12,13][i // 2] * 2 + i % 2
        return f"boxFactor {mode} {i}"
    if name.startswith("T_"):
        return f"triangleFactor {mode} {args(name[2:5])} {'true' if name[-1] == '+' else 'false'} 1"
    if name == "C_CEQ_1":
        return f"triangleFactor {mode} {args('CEQ')} false 3"
    if name == "C_ACH_1":
        return f"triangleFactor {mode} {args('ACH')} true 3"
    if name == "Q_BCQE_1":
        return f"quadFactor {mode} {args('BCQE')} (24/5)"
    if name.startswith("F5_"):
        _, word, _ = name.split("_")
        return f"pentagonFactor {mode} {args(word[:2]+word[3:])}"
    if name.startswith("up_"):
        x,y = dict(Q=(u,v),R=(r,w),S=(j,k))[name[-1]]
        floor = "4*s" if mode == ".opposite" else "135501/250000"
        return f"({x} + {y} - k ({floor}+s))"
    if name.startswith("right_"):
        _, op, pt = name.split("_")
        x,y,cost = (u,v,"3*s") if pt == "Q" else (r,w,"s")
        atom = {"x": f"{x} - {c}", "y": f"{e} - {y}",
                "px": f"{e} * ({x} - {c})", "py": f"(1 - {c}) * ({e} - {y})"}[op]
        return f"({atom} - k ({cost}))"
    atoms = {
        "ha": f"{h} - {a}", "ea": f"{e} - {a}", "he": f"{h} - {e}",
        "fb": f"{f} - {b}", "cf": f"{c} - {f}",
        "Right_support": f"{e} * (1 - {b}) - k ((149/20)*s)",
        "Left_support": f"{f} * (1 - {a}) - k (4*s)",
        "left_x_S": f"{f} - {j} - k s", "left_y_S": f"{k} - {h} - k s",
        "left_px_S": f"(1 - {h}) * ({f} - {j}) - k s",
        "left_py_S": f"{f} * ({k} - {h}) - k s",
        "top_x_S": f"{j} - {f} - k s", "top_y_S": f"{k} - {e} - k s",
        "top_px_S": f"(1 - {e}) * ({j} - {f}) - k s",
        "top_py_S": f"(1 - {f}) * ({k} - {e}) - k s",
        "Vlow": f"{h} * {c} - k (135501/250000)",
        "TopCount": f"(1 - {e}) * (1 - {f}) - k s",
        "Order_ac": f"{a} * {c} - {b} * {h}",
        "Order_bh": f"{b} * {h} - {a} * {c}",
        "Central_bh": f"{h} * {b} * ({c} - {b}) - k s * ({c} + {b})",
    }
    return f"({atoms[name]})"


def rows():
    _, terms = opposite.read()
    yield "Opposite", ".opposite", terms
    source = (ROOT / "n10/hand/N6_ONE_LOWER_SIDE_PAIR_TOP.md").read_text()
    for ident, block in zip(("AC", "BH"), re.findall(r"```n6-lpt-sum\n(.*?)```", source, re.S)):
        yield ident, ".top", [(int(w), f) for w, f in map(str.split, block.strip().splitlines())]


def render(name, mode, entries):
    factors = sorted({atom for _, expr in entries for atom in expr.split("*")})
    indices = {atom: i for i, atom in enumerate(factors)}
    data = [f"{weight} " + " ".join(map(str, sorted(indices[atom] for atom in expr.split("*"))))
            for weight, expr in entries]
    (DATA / f"{name}.txt").write_text("\n".join(data) + "\n")
    return "\n".join([
        f"def factors{name} : List Expr := [",
        *[f"  {factor(key, mode)}{',' if i + 1 < len(factors) else ']'} -- {key}"
          for i, key in enumerate(factors)],
        "",
        f"private def terms{name} : List (ℤ × List ℕ) :=",
        f'  term_rows% "../../Data/SidePairCases/{name}.txt"',
        "",
        f"/-- The manuscript's {len(entries)} terms give a contradiction. -/",
        f"theorem row{name}_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)",
        f"    (h : ∀ E ∈ factors{name}, 0 ≤ E.eval z) : False :=",
        f"  TableCertificate.row_false factors{name} terms{name} (by decide +kernel) z hz h",
    ])


HEADER = """module

public import Heilbronn.Ten.SixBoundary.SidePairCases.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed side-pair sums printed in the two N6 manuscript notes. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.SidePairCases

open Cert Cert.Expr

set_option maxHeartbeats 0
set_option maxRecDepth 8192
"""


from itertools import combinations


def bracket(word):
    return "(" + ",".join(args(word).split()) + ")"


def top_sign(word, positive):
    return (f"(show OrientHolds {'true' if positive else 'false'} (Bracket.eval W {bracket(word)}) from "
            "Bracket.read_sound hs (by decide +kernel))")


def eval_tri(mode, word):
    return f"eval_det_at {mode} {args(word)} (by decide) (by decide) (by decide)"


def render_proof(name, mode):
    if name.startswith("L") and name[1:].isdigit():
        n = factor(name, mode).split()[-1]
        return f"boxFactor_nonneg hbox {n} (by decide)"
    if name.startswith("T_"):
        word, sign = name[2:5], name[-1] == "+"
        area = "area_ge" if sign else "area_le"
        fact = top_sign(word, sign) if mode == ".top" else {
            "ABC": "hABC", "ABH": "hABH", "AHS": "hAHS", "BCQ": "hBCQ",
            "FHS": "p.outer", "BCF": "hBCF",
        }[word]
        return (f"by\n      have hf := p.{area} {args(word)} (by decide) (by decide) (by decide) {fact}\n"
                "      simp only [triangleFactor,eval_minus,eval_signed,eval_k]\n"
                f"      rw [{eval_tri(mode,word)}]\n"
                "      norm_num [s]\n      linarith only [hf]")
    if name.startswith("C_"):
        if name == "C_CEQ_1":
            hyp = ("  have hf := p.side_area\n"
                   "      change 3*(93/1000) ≤ sarea (V 4) (V 3) (V 7) at hf\n"
                   "      rw [sarea_swap₁₂] at hf\n")
        else:
            assert name == "C_ACH_1"
            hyp = ("  have ht := p.central.2\n"
                   "      have hf := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance\n"
                   "        0 3 1 6 (by decide) ⟨ht.2.1,ht.2.2,ht.1⟩\n"
                   "      norm_num [QuadrilateralThree.Threshold.real] at hf\n")
        return ("by\n    " + hyp +
                "      simp only [triangleFactor,eval_minus,eval_signed,eval_k]\n"
                f"      rw [{eval_tri(mode,name[2:5])}]\n"
                "      norm_num [s]\n      linarith only [hf]")
    if name == "Q_BCQE_1":
        return ("by\n      have hf := QuadrilateralThree.one_quad_cost (t := .affine) p.clearance 2 3 7 4 8\n"
                "        (by decide) p.in_quad_BCQE\n"
                "      simp only [quadFactor,eval_minus,eval_plus,eval_k]\n"
                f"      rw [{eval_tri(mode,'BCQ')},{eval_tri(mode,'BQE')}]\n"
                "      norm_num [s,QuadrilateralThree.Threshold.real] at hf ⊢\n"
                "      linarith only [hf]")
    if name.startswith("F5_"):
        word = name.split("_")[1]
        conv = {"CEFSB": "p.opposite_pentagons.1", "SBCQE": "p.opposite_pentagons.2",
                "PCQEH": "hPentagon"}[word]
        a,b,_,d,e = word
        return (f"by\n      have hf := p.pentagon {args(word)} (by decide) {conv}\n"
                "      simp only [pentagonFactor,eval_minus,eval_times,eval_k]\n"
                f"      rw [{eval_tri(mode,a+d+e)},{eval_tri(mode,a+b+e)},{eval_tri(mode,a+b+d)}]\n"
                "      norm_num [s]\n      linarith only [hf]")
    factors = {
        "ha": "p.anchors.2.1", "ea": "p.anchors.2.2.2.2.2.2.1", "he": "p.anchors.2.2.2.2.2.2.2.1",
        "fb": "p.anchors.2.2.2.2.2.2.2.2.1", "cf": "p.anchors.2.2.2.2.2.2.2.2.2",
        "Right_support": "p.support", "Left_support": "p.left_costs.2.2.2.2",
        "TopCount": "p.top_costs.2.2.2.2", "Vlow": "p.lower_floor", "up_Q": "huQ",
        "up_R": "huR", "up_S": "huS", "Order_ac": "hOrder", "Order_bh": "hOrder",
        "Central_bh": "p.central_bh hOrder",
    }
    for op, proj in zip(("x","y","px","py"),("1","2.1","2.2.1","2.2.2")):
        for location, point, method in (("right","Q","q_costs"),("right","R","r_costs"),
                                       ("left","S","left_costs"),("top","S","top_costs")):
            projection = proj + ".1" if op == "py" and location != "right" else proj
            factors[f"{location}_{op}_{point}"] = f"p.{method}.{projection}"
    return (f"by\n      have hf := {factors[name]}\n"
            "      norm_num [physical,s] at hf ⊢\n"
            "      linarith only [hf]")


GEOMETRY_HEADER = """module

public import Heilbronn.Ten.SixBoundary.SidePairCases.Tables
public import Heilbronn.Ten.SixBoundary.SidePairCases.TopTrace

/-! Geometric verification of the factors in the three side-pair sums. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.SidePairCases

open Cover SignTrace Cert.Expr
open TwoLowerSide (physical vertices)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
"""


TRACE_HEADER = """module

public import Heilbronn.Ten.SixBoundary.SidePairCases.TopSigns

/-! The signed Plücker deductions printed in the lower/side-pair/top note. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.SidePairCases

open Cover SignTrace
open TwoLowerSide (vertices)

set_option maxRecDepth 8192

def topTrace : List (Plucker × SFact) :=
"""


def render_trace():
    source = (ROOT / "n10/hand/N6_ONE_LOWER_SIDE_PAIR_TOP.md").read_text()
    block = re.search(r"```n6-lpt-geometry\n(.*?)```", source, re.S)[1]
    known = top.initial()
    records = []
    for entry in block.strip().splitlines():
        top.replay(known, entry)
        _, labels, word, sg = entry.split()
        records.append(f"(⟨{','.join(args(labels).split())}⟩, Bracket.fact {bracket(word)} "
                       f"{'true' if int(sg)>0 else 'false'})")
    assert len(records) == 38
    defn = "  [" + ",\n   ".join(records) + "]\n"
    proof = """
def topProvedSigns : List SFact := (applyTrace topStartingSigns topTrace).getD []

set_option maxHeartbeats 0 in
theorem topTrace_checked : applyTrace topStartingSigns topTrace = some topProvedSigns := by
  decide +kernel

/-- Every sign in the replay is an actual signed determinant. -/
theorem topProvedSigns_hold {a h b c e f : ℝ} {X : Fin 4 → Point} (p : Setting a h b c e f X .top) :
    AllHold (SFact.Holds (vertices a h b c e f X)) topProvedSigns :=
  applyTrace_sound (topStartingSigns_hold p) topTrace_checked

end Heilbronn.Ten.SixBoundary.SidePairCases
"""
    return TRACE_HEADER + defn + proof


def render_geometry(name, mode, entries):
    atoms = sorted({atom for _,expr in entries for atom in expr.split("*")})
    lines = [f"theorem geometry{name} (p : Setting a h b c e f X {mode})"]
    if name != "Opposite":
        lines += ["    (hOrder : " + ("b*h ≤ a*c" if name == "AC" else "a*c ≤ b*h") + ")"]
    lines += ["    : False := by", f"  have hbox := p.{mode[1:]}_box"]
    if name == "Opposite":
        lines += [
            "  obtain ⟨hABC,_,_,hABH,_,_,_,_,_,_,_,hBCF,_,_,_,_,_,_,_,_⟩ := Nine.SixBoundaryHull.anchor_triples p.anchors",
            "  have hAHS : sarea (0,a) (0,h) (X 3) < 0 := by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr (p.bottom_signs 3).2.2",
            "  have hBCQ := (p.bottom_signs 1).2.1",
            "  have huQ := p.above_sum p.four_floor 1 (right_signs p.anchors (p.square 1) p.rightQ).2.2.2.2.2.2",
            "  have huS := p.above_sum p.four_floor 3 (left_signs p.anchors (p.square 3) p.outer).2.2.2.2.2.2",
        ]
    else:
        lines += ["  have hs := topProvedSigns_hold p", "  have hPentagon := convex_of_pentagon_tests"]
        lines += ["    " + top_sign("".join(letters), True) for letters in combinations("PCQEH",3)]
        for letter, i in (("Q",1),("R",2),("S",3)):
            if f"up_{letter}" in atoms:
                lines.append(f"  have hu{letter} := p.above_sum p.lower_floor {i} {top_sign('HC'+letter,True)}")
    lines += [f"  apply row{name}_false (unitCoordinates {mode} (physical a h b c e f X)) (unitCoordinates_mem hbox)",
              f"  simp only [factors{name},List.forall_mem_cons]"]
    for atom in atoms:
        lines.extend(["  refine ⟨?_, ?_⟩", "  · exact " + render_proof(atom, mode)])
    lines.append("  exact List.forall_mem_nil _")
    return "\n".join(lines)


if __name__ == "__main__":
    (OUTPUT / "Tables.lean").write_text(HEADER + "\n" +
        "\n\n".join(render(*row) for row in rows()) +
        "\n\nend Heilbronn.Ten.SixBoundary.SidePairCases\n")

    (OUTPUT / "TopTrace.lean").write_text(render_trace())
    (OUTPUT / "GeometryRows.lean").write_text(GEOMETRY_HEADER + "\n" +
        "\n\n".join(render_geometry(*row) for row in rows()) +
        "\n\nend\n\nend Heilbronn.Ten.SixBoundary.SidePairCases\n")
