#!/usr/bin/env python3
"""Transcribe the fixed two-lower/upper/side-cap certificates into Lean."""

from pathlib import Path
from fractions import Fraction
from itertools import combinations
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "n10/hand"))
from check_n6_two_lower_side import ROOTS, read_manuscript
from n6_exterior_geometry import Contradiction, get, initial, put, replay, set_locations

OUTPUT = ROOT / "Heilbronn/Ten/SixBoundary/TwoLowerSide"
DATA = ROOT / "Heilbronn/Ten/Data/TwoLowerSide"
LABELS = "AHBCEFPQRS"
BOXES = {"C": "central", "M1": "mixed", "M2": "narrow"}


def write(path, source):
    if not path.exists() or path.read_text() != source:
        path.write_text(source)


def args(word):
    return " ".join(str(LABELS.index(letter)) for letter in word)


def flag(positive):
    return "true" if positive else "false"


def rational(value):
    value = Fraction(value)
    if value.denominator == 1:
        return str(value)
    return f"({value.numerator}/{value.denominator})"


def fixed_factor(name, B):
    a, b, c, e, f, h, p, q, u, v, r, w, j, k = (f"coordinate {B} {i}" for i in range(14))
    return {
        "ha": f"{h} - {a}", "ea": f"{e} - {a}", "he": f"{h} - {e}",
        "fb": f"{f} - {b}", "cf": f"{c} - {f}",
        "Vlow": f"{h} * {c} - k (Box.rho {B})",
        "Qlow": f"{h} * {c} - {a} * {b} - k (8*s)",
        "Qup": f"1 - ({h} - {e}) * ({c} - {f}) - k ((24/5)*s)",
        "up_R": f"{r} + {w} - k (Box.rho {B} + s)",
        "up_S": f"{j} + {k} - k (Box.rho {B} + s)",
        "low_P": f"k ((1-s) / Box.rho {B}) - {p} - {q}",
        "low_Q": f"k ((1-s) / Box.rho {B}) - {u} - {v}",
        "Px": f"{b} - {p} - k (2*s)", "Py": f"{b} * ({h} - {q}) - k (2*s)",
        "Ratio_lo": f"{b} - k (313/1000) * {c}",
        "Ratio_hi": f"k (297/500) * {c} - {b}",
        "Product": f"({h} - {a}) * ({c} - {b}) - k ((39/50)*(39/50)) * {h} * {c}",
        "Right_support": f"{e} * (1 - {b}) - k (4*s)",
        "Left_support": f"{f} * (1 - {a}) - k (4*s)",
        "right_x_S": f"{j} - {c} - k s",
        "right_y_S": f"{e} - {k} - k s",
        "right_px_S": f"{e} * ({j} - {c}) - k s",
        "right_py_S": f"(1 - {c}) * ({e} - {k}) - k s",
        "left_x_S": f"{f} - {j} - k s",
        "left_y_S": f"{k} - {h} - k s",
        "left_px_S": f"(1 - {h}) * ({f} - {j}) - k s",
        "left_py_S": f"{f} * ({k} - {h}) - k s",
    }[name]


def factor(name, B, known):
    if name.startswith("L") and name[1:].isdigit():
        return f"boxFactor {B} {name[1:]}"
    if name.startswith("T_"):
        word, sg = name[2:5], name[-1]
        assert get(known, word) == (1 if sg == "+" else -1)
        return f"triangleFactor {B} {args(word)} {flag(sg == '+')} 1"
    if name.startswith("C_"):
        _, word, count = name.split("_")
        cost = {1: 3, 2: Fraction(149,20), 3: Fraction(4427,500)}[int(count)]
        assert get(known, word)
        return f"triangleFactor {B} {args(word)} {flag(get(known, word) > 0)} {rational(cost)}"
    if name.startswith("Q_"):
        _, word, count = name.split("_")
        cost = {1: Fraction(24,5), 2: 8}[int(count)]
        return f"quadFactor {B} {args(word)} {rational(cost)}"
    if name.startswith("S_"):
        _, word, pair, direction = name.split("_")
        assert not set(word) <= set("HABCPQ")
        return f"spreadFactor {B} {args(word+pair)} {flag(direction[0] == '1')} {flag(direction[1] == '+')}"
    if name.startswith(("DX_", "DY_")):
        axis = int(name[1] == "Y")
        pair = name[3:]
        i, j = (6 + 2 * "PQRS".index(ch) + axis for ch in pair)
        sg = get(known, ("B" if axis else "A") + pair)
        assert sg and get(known, ("C" if axis else "H") + pair) == -sg
        return f"separationFactor {B} {axis} {i} {j} {flag(sg < 0 if axis else sg > 0)}"
    return fixed_factor(name, B)


def render(node, known):
    name, B = node["id"], "." + BOXES[node["kind"]]
    factors = sorted({key for _, product in node["terms"] for key in product.split("*")})
    indices = {key: i for i, key in enumerate(factors)}
    entries = [f"{weight} " + " ".join(map(str, sorted(indices[key] for key in product.split("*"))))
               for weight, product in node["terms"]]
    write(DATA / f"{name}.txt", "\n".join(entries) + "\n")
    return "\n".join([
        f"def factors{name} : List Expr := [",
        *[f"  {factor(key, B, known)}{',' if i + 1 < len(factors) else ']'} -- {key}"
          for i, key in enumerate(factors)],
        "",
        f"private def terms{name} : List (ℤ × List ℕ) :=",
        f'  term_rows% "../../Data/TwoLowerSide/{name}.txt"',
        "",
        f"/-- The manuscript's {len(entries)} terms at {name} give the contradiction. -/",
        f"theorem {name}_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)",
        f"    (h : ∀ E ∈ factors{name}, 0 ≤ E.eval z) : False :=",
        f"  TableCertificate.row_false factors{name} terms{name} (by decide +kernel) z hz h",
    ])


HEADER = """module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed sums from `N6_TWO_LOWER_SIDE_TABLES.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cert Cert.Expr

set_option maxRecDepth 8192
set_option maxHeartbeats 0
"""


TRACE_HEADER = """module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Signs

/-! The 107 nodes of the printed orientation tree. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cover SignTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 0
"""


def tuple_indices(word):
    return ",".join(args(word).split())


def bracket(word):
    return f"({tuple_indices(word)})"


def fact(word, positive):
    return f"Bracket.fact {bracket(word)} {flag(positive)}"


def render_trace(node, known, location, lower):
    name = node["id"]
    parent = node["parent"]
    source = (f"startingSigns .{'right' if location == 'IR' else 'left'} {flag(lower.startswith('M'))}"
              if parent == "ROOT" else f"signs{parent}")
    assume = [fact(item[:3], item[-1] == "+") for item in node["assumptions"]]
    lines = [f"def assumptions{name} : List SFact := [" + ", ".join(assume) + "]", "",
             f"def initial{name} : List SFact := assumptions{name} ++ {source}"]
    try:
        for item in node["assumptions"]:
            put(known, item[:3], 1 if item[-1] == "+" else -1)
    except Contradiction:
        mode, word, sign = node["exclusion"]
        assert mode == "given"
        sig = int(sign) < 0
        lines += ["", f"theorem conflict{name} : Bracket.read {bracket(word)} ({source}) = some {flag(sig)} := by",
                  "  decide +kernel"]
        return "\n".join(lines)
    steps = []
    for step in node["steps"]:
        rule, *data = step
        if rule == "plu":
            labels, target, sign = data
            steps.append(f".plucker ⟨{tuple_indices(labels)}⟩ ({fact(target, int(sign) > 0)})")
        elif rule == "via":
            point, triangle, edge, sign = data
            if get(known, triangle) < 0:
                triangle = triangle[0] + triangle[2] + triangle[1]
            if int(sign) < 0:
                edge = edge[::-1]
            steps.append(f".via ⟨{tuple_indices(triangle+point+edge)}⟩")
        else:
            raise ValueError(f"Unknown deduction {rule}")
        replay(known, step)
    lines += ["", f"def deduce{name} : List Deduction :=",
              "  [" + ",\n".join(steps).replace("\n", "\n   ") + "]", "",
              f"def signs{name} : List SFact := (replay initial{name} deduce{name}).getD []", "",
              f"theorem trace{name}_checked : replay initial{name} deduce{name} = some signs{name} := by",
              "  decide +kernel"]
    return "\n".join(lines)


def proof_sign(word, sg):
    return f"(show OrientHolds {flag(sg > 0)} (Bracket.eval W {bracket(word)}) from Bracket.read_sound hs (by decide +kernel))"


def orientation(word, known):
    sg = get(known, word)
    assert sg
    return word if sg > 0 else word[0] + word[2] + word[1]


def triangle_inside(word, x):
    return f"(triangleTests_sound (a := {args(word[0])}) (b := {args(word[1])}) (c := {args(word[2])}) (x := {args(x)}) hs (by decide +kernel))"


def hull_tests(word, x=""):
    triples = ([word[i:] + word[:i] for i in range(4)] if not x
               else [aa + bb + x for aa, bb in zip(word, word[1:] + word[:1])])
    return "⟨" + ", ".join(proof_sign(t[:3], 1) for t in triples) + "⟩"


def separation(word, pair, known):
    sg = get(known, word + pair[0])
    assert sg and get(known, word + pair[1]) == -sg
    lemma = "mul_neg_of_pos_of_neg" if sg == 1 else "mul_neg_of_neg_of_pos"
    return f"({lemma} {proof_sign(word+pair[0], sg)} {proof_sign(word+pair[1], -sg)})"


def eval_tri(B, word):
    return f"eval_det_at {B} {args(word)} (by decide) (by decide) (by decide)"


def render_factor(name, B, known, witnesses):
    if name.startswith("L") and name[1:].isdigit():
        return f"boxFactor_nonneg hbox {name[1:]} (by decide)"
    if name.startswith("T_"):
        word, sg = name[2:5], 1 if name[-1] == "+" else -1
        lemma = "area_ge" if sg > 0 else "area_le"
        return (f"by\n      have hf := p.{lemma} {args(word)} (by decide) (by decide) (by decide)\n"
                f"        {proof_sign(word, sg)}\n"
                "      simp only [triangleFactor, eval_minus, eval_signed, eval_k]\n"
                f"      rw [{eval_tri(B, word)}]\n"
                "      norm_num [s]\n      linarith only [hf]")
    if name.startswith("C_"):
        _, word, count = name.split("_")
        count = int(count)
        outer = orientation(word, known)
        inside = " ".join(triangle_inside(outer, pt) for pt in witnesses[name])
        lemma = ("one", "two", "three")[count - 1] + "_triangle_cost"
        lines = ["by", f"      have hf := QuadrilateralThree.{lemma} (t := .affine) p.clearance",
                 f"        {args(outer+witnesses[name])} (by decide) {inside}",
                 "      simp only [triangleFactor, eval_minus, eval_signed, eval_k]",
                 f"      rw [{eval_tri(B, word)}]",
                 "      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢"]
        if outer != word:
            i,j,k = args(word).split()
            lines.append(f"      rw [sarea_swap₂₃ (V {i}) (V {j}) (V {k})] at hf")
        return "\n".join(lines + ["      linarith only [hf]"])
    if name.startswith("Q_"):
        _, word, count = name.split("_")
        count = int(count)
        lemma = "one_quad_cost" if count == 1 else "two_quad_cost"
        witnesses_text = " ".join(hull_tests(word, pt) for pt in witnesses[name])
        if count == 2:
            witnesses_text = hull_tests(word) + "\n        " + witnesses_text
        a,b,c,d = word
        return (f"by\n      have hf := QuadrilateralThree.{lemma} (t := .affine) p.clearance\n"
                f"        {args(word+witnesses[name])} (by decide) {witnesses_text}\n"
                "      simp only [quadFactor, eval_minus, eval_plus, eval_k]\n"
                f"      rw [{eval_tri(B,a+b+c)}, {eval_tri(B,a+c+d)}]\n"
                "      norm_num [QuadrilateralThree.Threshold.real, s] at hf ⊢\n"
                "      linarith only [hf]")
    if name.startswith("S_"):
        _, word, pair, direction = name.split("_")
        a,b,c,d = word
        second = direction[0] == "1"
        sign = direction[1] == "+"
        fst,last = (b,d) if second else (a,c)
        sp1 = separation(b+d if second else c+a, pair, known)
        sp2 = separation(a+c if second else b+d, pair, known)
        lemma = "spread_second" if second else "spread_first"
        simp_ifs = (", ite_true" if second or sign else "") + (
            ", Bool.false_eq_true, ite_false" if not (second and sign) else "")
        triangles = [a+b+c,a+c+d,fst+pair,last+pair]
        f_idx, l_idx = args(fst+last).split()
        x, y = args(pair).split()
        g = f"(sarea (V {f_idx}) (V {x}) (V {y}) - sarea (V {l_idx}) (V {x}) (V {y}))"
        return (f"by\n      have hf := p.{lemma} {args(word+pair)} (by decide)\n"
                f"        {hull_tests(word)}\n"
                f"        {hull_tests(word,pair[0])} {hull_tests(word,pair[1])}\n"
                f"        {sp1} {sp2}\n"
                f"      have hg := {'neg_abs_le' if sign else 'le_abs_self'} {g}\n"
                f"      simp only [spreadFactor, quadFactor, eval_signed, eval_minus, eval_plus, eval_k{simp_ifs}]\n"
                f"      rw [{', '.join(eval_tri(B,t) for t in triangles)}]\n"
                "      norm_num [s]\n      linarith only [hf,hg]")
    if name.startswith(("DX_", "DY_")):
        pair = name[3:]
        horizontal = name[1] == "X"
        anchor, other = "AH" if horizontal else "BC"
        if get(known, anchor+pair) < 0:
            pair = pair[::-1]
        lemma = "horizontal_gap" if horizontal else "vertical_gap"
        proj = 1 if horizontal else 2
        i, j = args(pair).split()
        part = 1 if horizontal else 2
        i_free, j_free = int(i)-6, int(j)-6
        if not horizontal:
            i_free, j_free = j_free, i_free
        return (f"by\n      have hf := p.{lemma} {i} {j} (by decide) (by decide) (by decide) (by decide) (by decide)\n"
                f"        (box_spans hbox).{proj} {proof_sign(anchor+pair,1)} {proof_sign(other+pair,-1)}\n"
                f"      change _ ≤ (X {i_free}).{part}-(X {j_free}).{part} at hf\n"
                "      norm_num [separationFactor, eval_signed, eval_coordinate, physical, Box.hi, Box.lo,\n"
                "        Box.lower, Box.upper, s] at hf ⊢\n"
                "      linarith only [hf]")
    right = ["right_x_S", "right_y_S", "right_px_S", "right_py_S", "Right_support"]
    left = ["left_x_S", "left_y_S", "left_px_S", "left_py_S", "Left_support"]
    up_down = ["up_R","up_S","low_P","low_Q"]
    if name in right + left:
        axis = "right" if name in right else "left"
        index = (right if axis == "right" else left).index(name)
        projection = ["1", "2.1", "2.2.1", "2.2.2.1", "2.2.2.2"][index]
        fact_name = f"p.{axis}_costs.{projection}"
    elif name in up_down:
        projection = ["1","2.1","2.2.1","2.2.2"][up_down.index(name)]
        fact_name = f"hsums.{projection}"
    else:
        fact_name = {
            "ha": "p.anchors.2.1", "ea": "p.anchors.2.2.2.2.2.2.1",
            "he": "p.anchors.2.2.2.2.2.2.2.1", "fb": "p.anchors.2.2.2.2.2.2.2.2.1",
            "cf": "p.anchors.2.2.2.2.2.2.2.2.2", "Vlow": "hfloor",
            "Px": "hmix.1", "Py": "hmix.2.2", "Product": "hprod",
            "Ratio_lo": "hratio", "Ratio_hi": "hratio'",
        }[name]
    return (f"by\n      have hf := {fact_name}\n"
            "      norm_num [eval_coordinate, physical, Box.rho, s] at hf ⊢\n"
            "      linarith only [hf]")


ROW_HEADER = """module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Costs
public import Heilbronn.Ten.SixBoundary.TwoLowerSide.TraceData
{tables}

/-! Geometric verification of the two-lower side-cap leaf factors. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cert.Expr Cover SignTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 0

section

variable {{a h b c e f : ℝ}} {{X : Fin 4 → Point}}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X
"""


def render_geometry(node, known, location):
    name, B = node["id"], "." + BOXES[node["kind"]]
    side = ".right" if location == "IR" else ".left"
    names = sorted({key for _, product in node["terms"] for key in product.split("*")})
    uses_sign = any(key.startswith(("T_", "C_", "Q_", "S_", "DX_", "DY_")) for key in names)
    lines = [f"theorem geometry{name} (p : Placement a h b c e f X {side})",
             "    (hP : InLowerSupportCell a h b c (X 0) ." + ("II" if B == ".central" else "I") + ")",
             "    (hQ : InLowerSupportCell a h b c (X 1) .II)",
             f"    ({'hs' if uses_sign or B == '.narrow' else '_hs'} : AllHold (SFact.Holds W) signs{name}) : False := by"]
    need_sums = any(key.startswith(("up_", "low_")) for key in names)
    need_floor = need_sums or "Vlow" in names
    if B == ".narrow":
        lines.append(f"  have hB := {triangle_inside('BCP','Q')}")
        lines.append("  have hbox := p.narrow_box hP hQ hB")
        if need_floor or "Ratio_lo" in names or "Ratio_hi" in names:
            names_use = [ "hfloor" if need_floor else "-", "hratio" if "Ratio_lo" in names else "-",
                          "hratio'" if "Ratio_hi" in names else "-", "-" ]
            lines.append("  obtain ⟨" + ",".join(names_use) + "⟩ := p.narrow_constraints hP hB")
    elif B == ".central":
        lines.append("  have hbox := p.central_box hP hQ")
        if need_floor or "Product" in names:
            projections = ("hfloor'" if need_floor else "-") + ", " + ("hprod" if "Product" in names else "-")
            lines.append(f"  obtain ⟨{projections}⟩ := central_support_area_closed p.anchors p.square")
            lines.append("    p.clearance (by decide) p.lowerP p.lowerQ hP hQ")
            if need_floor:
                lines.append("  have hfloor := hfloor'.le")
    else:
        lines.append("  have hbox := p.mixed_box hP hQ")
        if need_floor:
            lines += ["  have hfloor := mixed_support_area p.anchors p.clearance (by decide)",
                      "    p.lowerP p.lowerQ hP hQ"]
    if need_sums:
        lines.append(f"  have hsums := p.diagonal_sums {B} (by norm_num [Box.rho]; exact hfloor)")
    if "Px" in names or "Py" in names:
        lines += ["  have hmix := mixed_coordinate_constraints p.anchors p.clearance",
                  "    0 (p.lower_open 0 p.lowerP) hP"]
    lines.extend([f"  apply {name}_false (unitCoordinates {B} z) (unitCoordinates_mem hbox)",
                  f"  simp only [factors{name}, List.forall_mem_cons]"])
    for key in names:
        lines.extend(["  refine ⟨?_, ?_⟩", "  · exact " + render_factor(key, B, known, node["witnesses"])])
    lines.append("  exact List.forall_mem_nil _")
    return "\n".join(lines)


def render_cluster(node, known):
    _, outer, pivot, fan, others = node["exclusion"]
    outer = orientation(outer, known)
    fan = orientation(fan, known)
    for k in range(3):
        rotated = outer[k:] + outer[:k]
        if set(rotated[:2]) | {pivot} == set(fan):
            outer = rotated
            break
    else:
        raise ValueError(fan)
    fan = outer[:2] + pivot
    assert get(known,fan) == 1
    name = node["id"]
    return "\n".join([
        f"theorem geometry{name} {{u : Side}} (p : Placement a h b c e f X u)",
        f"    (hs : AllHold (SFact.Holds W) signs{name}) : False :=",
        f"  p.cluster_false {args(outer+pivot+others)} (by decide)",
        "    " + " ".join(triangle_inside(outer, pt) for pt in pivot+others),
        "    " + " ".join(triangle_inside(fan, pt) for pt in others),
    ])


ASSEMBLY_HEADER = """module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.LowerLines
public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Rows

/-! Exhaustive replay of the lower-line roots, upper words and cross words. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cover SignTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 0

section

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => vertices a h b c e f X
"""


def split_signs(words, depth, final, bound=None):
    """Split one actual noncollinear determinant at each level."""
    if bound is None:
        bound = {}
    if not words:
        return [depth + line for line in final(bound)]
    word, *rest = words
    name = "s" + word
    lines = [depth + f"rcases lt_or_gt_of_ne (p.noncollinear {args(word)} "
             "(by decide) (by decide) (by decide) (by decide) (by decide) (by decide))"
             f" with {name} | {name}"]
    for sg in (-1, 1):
        branch = split_signs(rest, depth + "  ", final, bound | {word: (sg, name)})
        branch[0] = depth + "· " + branch[0].removeprefix(depth + "  ")
        lines.extend(branch)
    return lines


def solve_word(hull, pair, quantities, inherited, is_upper=False):
    signs = [quantities.get(ch + pair, (get(inherited, ch + pair), ""))[0] for ch in hull]
    if is_upper and len(set(signs)) == 1:
        return [f"exact p.not_upper_uniform {flag(signs[0] > 0)} " +
                " ".join(quantities[ch + pair][1] for ch in hull)]
    for i, j, k, l in combinations(range(len(hull)), 4):
        if signs[i] and signs[i] == signs[k] == -signs[j] == -signs[l]:
            word = "".join(hull[ind] for ind in (i,j,k,l))
            triples = ("".join(chars) for chars in combinations(word,3))
            lines = ["exact no_alternation",
                     "  " + " ".join(proof_sign(t,1) for t in triples)]
            evidence = [quantities.get(h + pair, (s, proof_sign(h + pair,s)))[1]
                        for h,s in zip(word,(signs[i],signs[j],signs[k],signs[l]))]
            return lines + [f"  {flag(signs[i] > 0)} " + " ".join(evidence)]
    for word, (sg, name) in quantities.items():
        if get(inherited,word) == -sg:
            old = proof_sign(word, -sg)
            return [f"exact ({'not_lt_of_ge ' + name + '.le' if sg == -1 else 'not_lt_of_ge ' + old + '.le'}) "
                    + (old if sg == -1 else name)]
    raise ValueError((hull, pair, quantities, signs))


def render_closure(node, known, location, lower):
    name = node["id"]
    side = ".right" if location == "IR" else ".left"
    case = "I" if lower.startswith("M") else "II"
    source = (f"(startingSigns {side} {flag(case == 'I')})"
              if node["parent"] == "ROOT" else f"signs{node['parent']}")
    conflict = node.get("exclusion", [""])[0] == "given"
    cluster = node.get("exclusion", [""])[0] == "cluster"
    hP,hQ = ("_hP", "_hQ") if conflict or cluster else ("hP", "hQ")
    p = "_p" if conflict else "p"
    lines = [f"private theorem complete{name} ({p} : Placement a h b c e f X {side})",
             f"    ({hP} : InLowerSupportCell a h b c (X 0) .{case})",
             f"    ({hQ} : InLowerSupportCell a h b c (X 1) .II)",
             f"    (past : AllHold (SFact.Holds W) {source})"]
    active_conflict = node["exclusion"][1] if conflict else None
    for token in node["assumptions"]:
        word, sig = token[:3], token[-1] == "+"
        hyp = "g"+word if not conflict or word == active_conflict else "_g"+word
        lines.append(f"    ({hyp} : OrientHolds {flag(sig)} (Bracket.eval W {bracket(word)}))")
    lines.append("    : False := by")
    if conflict:
        _, word, sg = node["exclusion"]
        sign = int(sg) > 0
        lines.append(f"  have h := show OrientHolds {flag(not sign)} (Bracket.eval W {bracket(word)}) from")
        lines.append(f"    Bracket.read_sound past conflict{name}")
        lines.append(f"  exact (not_lt_of_ge {'h' if sign else 'g'+word}.le) {'g'+word if sign else 'h'}")
        return "\n".join(lines)
    facts = ", ".join(f"Bracket.fact_intro {bracket(token[:3])} {flag(token[-1] == '+')} g{token[:3]}"
                      for token in node["assumptions"])
    lines += [f"  have hall : AllHold (SFact.Holds W) initial{name} := by",
              "    intro q hq",
              f"    rcases List.mem_append.mp hq with hnew | hold",
              f"    · simp only [assumptions{name},List.mem_cons,List.not_mem_nil,or_false] at hnew",
              "      rcases hnew with " + " | ".join(["rfl"] * len(node["assumptions"])),
              f"      exacts [{facts}]",
              "    · exact past q hold",
              f"  have hs := replay_sound p.noncollinear hall trace{name}_checked"]
    if "terms" in node:
        lines.append(f"  exact geometry{name} p hP hQ hs")
    elif cluster:
        lines.append(f"  exact geometry{name} p hs")
    else:
        kind, *rest = node["split"]
        children = node["children"]
        if kind == "sign":
            word, = rest
            lines += split_signs([word], "  ", lambda br: [
                f"exact complete{children[word + ('+' if br[word][0] > 0 else '-')]} p hP hQ hs {br[word][1]}"])
        else:
            hull, pair, variables = ("HCEF","RS","HCEF") if kind == "upper" else ("HABCEF",rest[0],"ABEF")
            def final(branch):
                word = "".join("+" if branch[ch+pair][0] > 0 else "-" for ch in variables)
                child = children.get((hull if kind == "upper" else pair) + word)
                par = " ".join(branch[ch+pair][1] for ch in variables)
                return [f"exact complete{child} p hP hQ hs {par}"] if child else solve_word(
                    hull, pair, branch, known, kind == "upper")
            lines += split_signs([ch+pair for ch in variables], "  ", final)
    return "\n".join(lines)


def render_root(location, mode, all_nodes, summary):
    names = {tuple((tok[:3], 1 if tok[-1] == "+" else -1) for tok in all_nodes[node]["assumptions"]): node
             for (loc, case), node in [(root.split("/"), value[0]) for root, value in summary.items()]
             if loc == location and case.startswith("C" if mode == "central" else "M")}
    side = ".right" if location == "IR" else ".left"
    central = mode == "central"
    case = "II" if central else "I"
    pair = "PQ"
    initial_word = {"APQ": (1 if central else -1,"sa"),
                    "BPQ": (1 if central else -1,"sb"),
                    "HPQ": (-1 if central else 1,"sh")}
    lines = [f"theorem roots{location}{mode} (p : Placement a h b c e f X {side})",
             f"    (hP : InLowerSupportCell a h b c (X 0) .{case})",
             "    (hQ : InLowerSupportCell a h b c (X 1) .II)"]
    if central:
        lines += [f"    ({label} : OrientHolds {flag(sg>0)} (Bracket.eval W {bracket(word)}))"
                  for word,(sg,label) in initial_word.items()]
    lines.append("    : False := by")
    if not central:
        lines += ["  obtain ⟨sh,sb⟩ := p.mixed_line_ends hP hQ", "  have sa := p.mixed_left_negative hP hQ"]
    lines.append(f"  have hs := startingSigns_hold (mixed := {flag(not central)}) p hP hQ")
    def final(branch):
        words = tuple(ch+pair for ch in "ABCHEF")
        ordered = tuple((wd,branch[wd][0]) for wd in words)
        target = names.get(ordered)
        if target:
            args_text = " ".join(branch[wd][1] for wd in words)
            return [f"exact complete{target} p hP hQ hs {args_text}"]
        return solve_word("HABCEF", pair, branch, initial(mode))
    lines += split_signs([ch+pair for ch in "CEF"], "  ", final, initial_word)
    return "\n".join(lines)


def main():
    summary, nodes = read_manuscript()
    DATA.mkdir(parents=True, exist_ok=True)
    rows = []
    traces = []
    geometry = []
    clusters = []
    closures = []
    terms = 0

    def visit(ident, signs, location, lower):
        nonlocal terms
        node = nodes[ident]
        signs = dict(signs)
        traces.append(render_trace(node, dict(signs), location, lower))
        try:
            for item in node["assumptions"]:
                put(signs, item[:3], 1 if item[-1] == "+" else -1)
        except Contradiction:
            assert node["exclusion"][0] == "given"
            closures.append(render_closure(node, signs, location, lower))
            return
        for step in node["steps"]:
            replay(signs, step)
        if "terms" in node:
            assert not node["squares"]
            terms += len(node["terms"])
            rows.append(render(node, signs))
            geometry.append(render_geometry(node, signs, location))
        if node.get("exclusion", [""])[0] == "cluster":
            clusters.append(render_cluster(node, signs))
        for child in node.get("children", {}).values():
            visit(child, signs, location, lower)
        closures.append(render_closure(node, signs, location, lower))

    for root in ROOTS:
        location, case = root.split("/")
        set_locations(location)
        visit(summary[root][0], initial("central" if case.startswith("C") else "mixed"), location, case)
    assert len(rows) == 56 and terms == 5741
    footer = "\n\nend Heilbronn.Ten.SixBoundary.TwoLowerSide\n"
    assert len(traces) == 107
    write(OUTPUT / "TraceData.lean", TRACE_HEADER + "\n" + "\n\n".join(traces) + footer)
    # Independent modules keep the larger certificates in separate Lean processes.
    batch_size = 5
    modules = []
    for start in range(0, len(rows), batch_size):
        ident = f"Tables{start // batch_size + 1:02}"
        modules.append(f"public import Heilbronn.Ten.SixBoundary.TwoLowerSide.{ident}")
        write(OUTPUT / f"{ident}.lean", HEADER + "\n" +
            "\n\n".join(rows[start:start + batch_size]) + footer)
    geometry_modules = []
    for start in range(0, len(rows), batch_size):
        number = start // batch_size + 1
        ident = f"GeometryRows{number:02}"
        table = f"public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Tables{number:02}"
        geometry_modules.append(f"public import Heilbronn.Ten.SixBoundary.TwoLowerSide.{ident}")
        write(OUTPUT / f"{ident}.lean", ROW_HEADER.format(tables=table) + "\n" +
            "\n\n".join(geometry[start:start + batch_size]) + "\n\nend" + footer)
    write(OUTPUT / "Clusters.lean", ROW_HEADER.format(tables="").replace("\n\n\n", "\n\n") +
        "\n" + "\n\n".join(clusters) + "\n\nend" + footer)
    write(OUTPUT / "Rows.lean", "module\n\n" + "\n".join(geometry_modules) +
        "\npublic import Heilbronn.Ten.SixBoundary.TwoLowerSide.Clusters\n")
    assert len(closures) == 107
    roots = [render_root(loc,mode,nodes,summary) for loc in ("IR","IL") for mode in ("central","mixed")]
    write(OUTPUT / "Assembly.lean", ASSEMBLY_HEADER + "\n" +
        "\n\n".join(closures + roots) + "\n\nend" + footer)
    write(OUTPUT / "Tables.lean", "module\n\n" + "\n".join(modules) + "\n")


if __name__ == "__main__":
    main()
