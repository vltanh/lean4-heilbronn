#!/usr/bin/env python3
"""Transcribe the purely geometric terminals supported by the opposite-side rules."""

import json

from port_n10_iirl_signs import ROOT, HULL, flag, bracket, get, write
from port_n10_two_lower_side import LABELS

INDEX = {label: index for index, label in enumerate(LABELS)}

TARGET = ROOT/"Heilbronn/Ten/SixBoundary/OppositeCaps"
LOWER_EDGES = {"HA", "AB", "BC"}
ANCHOR_CAPS = {t: f"p.{t.lower()}_small" for t in ("EFH","AFH","BCE","CEF","ABR","ABS")}
LONG_CAPS = {}
for index, triangle in enumerate(("AEF", "BEF", "ABE", "ABF", "CRS", "CSH", "CRH", "RSH")):
    projection = "2." * index + "1" if index < 7 else ".".join(["2"]*7)
    LONG_CAPS[triangle] = f"p.long_triangle_caps.{projection}"
CAPS = {"".join(sorted(tri)): (tri,proof) for tri,proof in (ANCHOR_CAPS | LONG_CAPS).items()}


def records(file):
    return [json.loads(row) for row in file.read_text().splitlines()
            if row.startswith("[")]


def proof(word, positive, number):
    return (f"Bracket.read_sound (b := {bracket(word)}) (sg := {flag(positive)}) "
            f"ht{number} (by decide)")


def support(edge, vertex, strict=False):
    if vertex in "PQ":
        return f"(h{vertex} {edge})" if strict else f"(h{vertex} {edge}).le"
    k = HULL.index(vertex)
    if not strict:
        return f"p.vertex_edge_nonneg {edge} {k}"
    offset = (k-edge)%8
    assert offset > 1
    return f"p.cyclic_area_pos {edge} (j := 1) (k := {offset}) (by decide) (by decide)"


def triangle_for_test(triangle, target, sg):
    a,b,x = target
    c = next(v for v in triangle if v not in (a,b))
    assert x not in triangle
    return a+b+c if sg < 0 else b+a+c


def pos_tests(tri, point, number):
    a,b,c = tri
    return f"⟨{proof(a+b+point,True,number)}, {proof(b+c+point,True,number)}, {proof(c+a+point,True,number)}⟩"


def cap_tests(word, point, number, assumed=None):
    sides=[word[i]+word[(i+1)%4]+point for i in range(4)]
    return "⟨"+", ".join("hp" if test==assumed else proof(test,True,number) for test in sides)+"⟩"


def cap_exclusion(word, number, assumed=None):
    start=next(i for i in range(8) if set((HULL*2)[i:i+4])==set(word))
    word=(HULL*2)[start:start+4]
    return (f"p.not_two_in_cap (p.interior 2).2.1 (p.interior 3).2.2.2 {start}\n"
            f"      {cap_tests(word,'P',number,assumed)} {cap_tests(word,'Q',number,assumed)}")


def emit_four_cap(row, number):
    _,hull,known,point,out,sg=row
    assert {known,point}=={"P","Q"} and sg==-1
    a,b,c = (INDEX[v] for v in out)
    target = f"Bracket.fact {bracket(out)} false"
    return [f"  have hf{number} : SFact.Holds W ({target}) := by",
            f"    apply Bracket.fact_intro {bracket(out)} false",
            f"    change sarea (W {a}) (W {b}) (W {c}) < 0",
            "    by_contra! hn",
            f"    have hc := p.actual_noncollinear {a} {b} {c} (by decide) (by decide) (by decide)",
            f"    have hp : 0 < Bracket.eval W {bracket(out)} := lt_of_le_of_ne hn hc.symm",
            f"    exact {cap_exclusion(hull,number,out)}"]


def emit_extreme(row, number):
    _, tri, x, out, sg = row
    a,b,c = triangle_for_test(tri,out,sg)
    k = HULL.index(x)
    edge = (k-1)%8 if a == HULL[(k+1)%8] else k
    zero = "sarea_self₁₃" if edge == k else "sarea_self₂₃"
    v = lambda x: f"(W {INDEX[x]})"
    target = f"Bracket.fact {bracket(out)} {flag(sg>0)}"
    lines = [f"  have hf{number} : SFact.Holds W ({target}) := by",
             f"    have hout : ¬ InTriangle {v(x)} {v(a)} {v(b)} {v(c)} :=",
             f"      outside_of_support (I := V {edge}) (J := V {(edge+1)%8})",
             f"        (by change sarea (V {edge}) (V {(edge+1)%8}) (V {k}) = 0; rw [{zero}])",
             f"        ({support(edge,a,True)}) ({support(edge,b)}) ({support(edge,c)})",
             f"    have h := negative_of_triangle_outside hout"
             f" (p.actual_noncollinear {INDEX[a]} {INDEX[b]} {INDEX[x]} (by decide) (by decide) (by decide))",
             f"      ({proof(b+c+x,True,number)}) ({proof(c+a+x,True,number)})",
             f"    apply Bracket.fact_intro {bracket(out)} {flag(sg>0)}"]
    if sg < 0:
        lines.append("    exact h")
    else:
        i,j,k = map(INDEX.__getitem__, out)
        lines += [f"    change 0 < sarea (W {i}) (W {j}) (W {k})",
                  "    rw [sarea_swap₁₂]", "    exact neg_pos.mpr h"]
    return lines


def emit_capacity(row, number):
    _, tri, known, point, out, sg, *_ = row
    if point in HULL:
        return emit_extreme(["extreme",tri,point,out,sg],number)
    a,b,c = triangle_for_test(tri,out,sg)
    i,j,k=map(HULL.index,a+b+c)
    v=lambda x: f"(W {INDEX[x]})"
    target = f"Bracket.fact {bracket(out)} {flag(sg>0)}"
    costs = "hp hq" if known == "P" else "hq hp"
    lines = [f"  have hf{number} : SFact.Holds W ({target}) := by"]
    if known:
        lines += [f"    have hp : InTriangle {v(known)} {v(a)} {v(b)} {v(c)} := {pos_tests(a+b+c,known,number)}"]
    theorem = "two_triangle_cost" if known else "one_triangle_cost"
    argument = costs if known else f"{int(point=='Q')} hq"
    lines += [f"    have hout : ¬ InTriangle {v(point)} {v(a)} {v(b)} {v(c)} := by",
              "      intro hq",
              f"      have hc := p.{theorem} (i := {i}) (j := {j}) (k := {k}) "
              f"(by decide) (by decide) (by decide) {argument}"]
    normal, cap = CAPS["".join(sorted(tri))]
    lines.append(f"      have hcap := {cap}")
    if a+b+c != normal:
        if b+c+a == normal:
            lines.append(f"      rw [← sarea_cycle (V {i}) (V {j}) (V {k})] at hc")
        else:
            assert c+a+b == normal
            lines.append(f"      rw [sarea_cycle (V {k}) (V {i}) (V {j})] at hc")
    closure = "(hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc" if cap.startswith(
        "p.long_triangle_caps") else "hcap.not_ge hc"
    lines.append(f"      exact {closure}")
    lines += [
              f"    have h := negative_of_triangle_outside hout",
              f"      (p.actual_noncollinear {INDEX[a]} {INDEX[b]} {INDEX[point]} (by decide) (by decide) (by decide))",
              f"      ({proof(b+c+point,True,number)}) ({proof(c+a+point,True,number)})",
              f"    apply Bracket.fact_intro {bracket(out)} {flag(sg>0)}"]
    if sg < 0:
        lines.append("    exact h")
    else:
        i,j,k = map(INDEX.__getitem__, out)
        lines += [f"    change 0 < sarea (W {i}) (W {j}) (W {k})",
                  "    rw [sarea_swap₁₂]", "    exact neg_pos.mpr h"]
    return lines


def emit_side_arc(row, number):
    _, hull, edge, point, out, sg = row
    k = HULL.index(hull[0])
    assert out == hull[0]+hull[-1]+point and sg == 1 and edge in [
        hull[i:i+2] for i in range(3)]
    method = "entry_cap_outside" if point == "Q" else "exit_cap_outside"
    return [f"  have hf{number} : SFact.Holds W (Bracket.fact {bracket(out)} true) := by",
            f"    apply Bracket.fact_intro {bracket(out)} true",
            f"    exact p.{method} (k := {k}) hc hP hQ",
            "      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)"]


def emit_chord_cap(row, number):
    _, first, second, tri, out, sg = row
    a,b,c = triangle_for_test(tri,out,sg)
    assert a+b+c in (tri,tri[1:]+tri[:1],tri[2:]+tri[:2])
    i,j,k = map(HULL.index,a+b+c)
    point = out[-1]
    far = point == "Q"
    crossed = first if far else second
    method = "entry" if far else "exit"
    tests = "hP (by simp) " if far else "hQ (by simp) "
    tests += f"(by change V {HULL.index(crossed[1])} ∈ _; simp)"
    target = f"Bracket.fact {bracket(out)} {flag(sg>0)}"
    lines = [f"  have hf{number} : SFact.Holds W ({target}) := by",
             f"    have hout : ¬ InTriangle (W {INDEX[point]}) (V {i}) (V {j}) (V {k}) := by",
             "      intro hfar",
             f"      have hnear := hc.triangle_at_{method} {tests} hfar"]
    hp,hq = ("hnear","hfar") if far else ("hfar","hnear")
    caps = [l for l in range(8) if set(tri) <= set((HULL*2)[l:l+4])]
    if caps:
        lines += [f"      exact p.cap_triangle_not_two {caps[0]} hP hQ (p.interior 2).2.1",
                  f"        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) {hp} {hq}"]
    else:
        normal, cap = CAPS["".join(sorted(tri))]
        lines += [f"      have hc := p.two_triangle_cost (i := {i}) (j := {j}) (k := {k}) "
                  f"(by decide) (by decide) (by decide) {hp} {hq}",
                  f"      have hcap := {cap}"]
        if a+b+c != normal:
            if b+c+a == normal:
                lines.append(f"      rw [← sarea_cycle (V {i}) (V {j}) (V {k})] at hc")
            else:
                assert c+a+b == normal
                lines.append(f"      rw [sarea_cycle (V {k}) (V {i}) (V {j})] at hc")
        closure = "(hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc" if cap.startswith(
            "p.long_triangle_caps") else "hcap.not_ge hc"
        lines.append(f"      exact {closure}")
    lines += [f"    have h := negative_of_triangle_outside hout",
             f"      (p.actual_noncollinear {INDEX[a]} {INDEX[b]} {INDEX[point]} (by decide) (by decide) (by decide))",
             f"      ({proof(b+c+point,True,number)}) ({proof(c+a+point,True,number)})",
             f"    apply Bracket.fact_intro {bracket(out)} {flag(sg>0)}"]
    if sg < 0:
        lines.append("    exact h")
    else:
        i,j,k = map(INDEX.__getitem__, out)
        lines += [f"    change 0 < sarea (W {i}) (W {j}) (W {k})",
                  "    rw [sarea_swap₁₂]", "    exact neg_pos.mpr h"]
    return lines


def emit_central_line(row, number, first, second):
    _, region, line, point, vertex, sg = row
    corners = [HULL[i%8] for i in (first,first+1,second,second+1)]
    assert set(region) == set(corners)
    desired = line if sg > 0 else line[::-1]
    trial = desired if point == vertex else desired[::-1]
    i,j = (INDEX[v] for v in trial)
    weak = []
    for z in corners:
        if z == vertex and point != vertex:
            weak.append("htrial")
        else:
            weak.append(f"vertexTest_sound (i := {i}) (j := {j}) (k := {INDEX[z]}) ht{number} (by decide)")
    pos = next(v for v in corners if v not in trial and (point == vertex or v != vertex))
    k = corners.index(pos)
    nested = ["Or.inl (Or.inl ", "Or.inl (Or.inr ", "Or.inr (Or.inl ", "Or.inr (Or.inr "][k]
    strict = nested+f"({proof(trial+pos,True,number)}))"
    side = f"(hc.both_side_pos hP hQ (F := W {i}) (G := W {j}) " + (
        " ".join(f"({p})" for p in weak)) + f" ({strict})).{1 if point == 'P' else 2}"
    out = line+vertex
    goal = desired+vertex
    v=lambda x:f"(W {INDEX[x]})"
    target = f"Bracket.fact {bracket(out)} {flag(sg>0)}"
    lines = [f"  have hf{number} : SFact.Holds W ({target}) := by"]
    if vertex == point:
        lines += [f"    have h : 0 < sarea {v(goal[0])} {v(goal[1])} {v(goal[2])} :=",
                  f"      {side}"]
    else:
        lines += [f"    have h : 0 < sarea {v(goal[0])} {v(goal[1])} {v(goal[2])} := by",
                  "      by_contra! hn",
                  f"      have htrial : 0 ≤ sarea {v(trial[0])} {v(trial[1])} {v(vertex)} := by",
                  "        rw [sarea_swap₁₂]",
                  "        exact neg_nonneg.mpr hn",
                  f"      have hp : 0 < sarea {v(trial[0])} {v(trial[1])} {v(point)} := {side}"]
        if point in trial:
            zero = "sarea_self₁₃" if point == trial[0] else "sarea_self₂₃"
            lines += [f"      rw [{zero}] at hp", "      exact (lt_irrefl _ hp).elim"]
        else:
            lines += [f"      have hbad := {proof(trial+point,False,number)}",
                      "      exact (not_lt_of_gt hp) hbad"]
    lines += [f"    apply Bracket.fact_intro {bracket(out)} {flag(sg>0)}"]
    if sg > 0:
        lines.append("    exact h")
    else:
        lines += [f"    change sarea {v(out[0])} {v(out[1])} {v(out[2])} < 0",
                  "    rw [sarea_swap₁₂]", "    exact neg_lt_zero.mpr h"]
    return lines


def emit_plucker(row, number):
    _, cols, out, sg = row
    pl = "⟨"+",".join(str(INDEX[c]) for c in cols)+"⟩"
    target = f"Bracket.fact {bracket(out)} {flag(sg>0)}"
    return [f"  have hf{number} : SFact.Holds W ({target}) :=",
            f"    Plucker.infer_sound (p := {pl}) ht{number}",
            f"      (by decide : Plucker.infer {pl} tb{number} = some ({target}))"]


def emit_plucker_group(rows, first):
    """Replay a consecutive group with the shared sign checker."""
    steps, facts = [], []
    for _, columns, word, sign in rows:
        plucker = "⟨" + ",".join(str(INDEX[c]) for c in columns) + "⟩"
        target = f"Bracket.fact {bracket(word)} {flag(sign>0)}"
        steps.append(f"({plucker}, {target})")
        facts.append(f"({target})")
    last = first + len(rows)
    table = " :: ".join([*reversed(facts), f"tb{first}"])
    return [f"  let tb{last} := {table}",
            f"  have ht{last} : AllHold (SFact.Holds W) tb{last} :=",
            f"    applyTrace_sound (steps := [{', '.join(steps)}]) ht{first} (by decide +kernel)"]


def extreme_row(row):
    if row[0] == "extreme":
        return row
    if row[0] == "capacity" and row[3] in HULL:
        _, triangle, _, point, target, sign, *_ = row
        return ["extreme", triangle, point, target, sign]
    return None


def emit_extreme_group(rows, first, parent):
    """Check a sequence of supporting-edge rows with their literal witnesses."""
    steps, facts = [], []
    for _, triangle, point, target, sign in rows:
        a, b, c = triangle_for_test(triangle, target, sign)
        k = HULL.index(point)
        edge = (k-1)%8 if a == HULL[(k+1)%8] else k
        def position(x):
            if x in "PQ":
                return f".central {flag(x == 'Q')}"
            return f".hull {(HULL.index(x)-edge)%8}"
        steps.append(f"⟨{edge}, {position(a)}, {position(b)}, {position(c)}, "
                     f"{flag(edge != k)}, {flag(sign>0)}⟩")
        facts.append(f"(Bracket.fact {bracket(target)} {flag(sign>0)})")
    last = first + len(rows)
    table = " :: ".join([*reversed(facts), f"tb{first}"])
    return [f"  let tb{last} := {table}",
            f"  have ht{last} : AllHold (SFact.Holds W) tb{last} :=",
            f"    applyExtremeSteps_sound {parent}.toPlacement hP hQ "
            f"(steps := [{', '.join(steps)}]) ht{first} (by rfl)"]


def render_trace(path, data, deduction, first, second, mixed, conclusion,
                 extra_params=(), extra_step=None, prelude=(), placement=None,
                 compact_extremes=False):
    _, _, assignment = data["stage"]
    assert data["meshes"] == [[]]
    hs = [f"    (h{w} : OrientHolds {flag(sg>0)} (Bracket.eval W {bracket(w)}))"
          for w,sg in assignment.items()]
    seed = [f"Bracket.fact {bracket(w)} {flag(sg>0)}" for w,sg in assignment.items()]
    placement = placement or ("MixedPlacement" if mixed else "UpperPlacement")
    parent = "p.toMixedPlacement" if "RegionalPlacement" in placement else "p"
    cross = f"    (hc : Crossings V (X 0) (X 1) {first} {second})"
    params = [cross, *extra_params, *hs]
    hP = "p.lower_in_radial_octagon" if mixed else "p.upper_in_radial_octagon 0 p.upperP"
    hQ = "p.upper_in_radial_octagon" if mixed else "p.upper_in_radial_octagon 1 p.upperQ"
    table = " :: ".join([*seed,"base"])
    lines = [f"theorem {path}_excluded (p : {placement} a h b c e f X)",
             *params[:-1], params[-1]+f" : {conclusion} := by",
             f"  have hP := {hP}",
             f"  have hQ := {hQ}",
             *prelude,
             f"  let tb0 := {table}",
             "  have ht0 : AllHold (SFact.Holds W) tb0 := by",
             f"    exact {''.join('List.forall_mem_cons.mpr ⟨Bracket.fact_intro '+bracket(w)+' '+flag(sg>0)+' h'+w+', ' for w,sg in assignment.items())}"
             f"base_holds {parent} hc{'⟩' * len(assignment)}"]
    group_end = 0
    for number,key in enumerate(data["steps"]):
        if number < group_end:
            continue
        row = deduction[key]
        if compact_extremes and (extreme := extreme_row(row)):
            group = [extreme]
            for next_key in data["steps"][number+1:number+8]:
                next_row = extreme_row(deduction[next_key])
                if next_row is None:
                    break
                group.append(next_row)
            lines += emit_extreme_group(group,number,parent)
            group_end = number+len(group)
            continue
        elif row[0] == "extreme":
            lines += emit_extreme(row,number)
        elif extra_step is not None and row[0] in ("capacity","quad_capacity") and row[3] not in HULL and \
                row[-1][0] in ("box","quad_box"):
            lines += extra_step(row,number)
        elif row[0] == "capacity":
            lines += emit_capacity(row,number)
        elif row[0] == "plu":
            group = [row]
            for next_key in data["steps"][number+1:number+8]:
                next_row = deduction[next_key]
                if next_row[0] != "plu":
                    break
                group.append(next_row)
            if len(group) > 1:
                lines += emit_plucker_group(group,number)
                group_end = number+len(group)
                continue
            lines += emit_plucker(row,number)
        elif row[0] == "side_arc_cap":
            lines += emit_side_arc(row,number)
        elif row[0] == "chord_cap6":
            lines += emit_chord_cap(row,number)
        elif row[0] == "four_cap6":
            lines += emit_four_cap(row,number)
        elif row[0] == "side_arc_long":
            _,tri,edge,point,out,sg=row
            entries=(HULL*2)[first:first+2],(HULL*2)[second:second+2]
            assert edge==entries[0 if point=='Q' else 1]
            lines += emit_chord_cap([row[0],*entries,tri,out,sg],number)
        elif row[0] == "central_line":
            lines += emit_central_line(row,number,first,second)
        elif row[0] == "box_sign" and extra_step is not None:
            lines += extra_step(row,number)
        else:
            raise ValueError(row)
        if row[0] in ("capacity","quad_capacity"):
            out,sg = row[4:6]
        elif row[0] == "box_sign":
            out,sg = row[1:3]
        elif row[0] == "central_line":
            out,sg = row[2]+row[-2],row[-1]
        else:
            out,sg = row[-2:]
        target = f"Bracket.fact {bracket(out)} {flag(sg>0)}"
        lines += [f"  let tb{number+1} := ({target}) :: tb{number}",
                  f"  have ht{number+1} : AllHold (SFact.Holds W) tb{number+1} :=",
                  f"    List.forall_mem_cons.mpr ⟨hf{number},ht{number}⟩"]
    return lines


def render_leaf(path, data, deduction, first, second, mixed):
    lines = render_trace(path,data,deduction,first,second,mixed,"False")
    terminal = data["geometry"][0]
    kind = terminal[0]
    num = len(data["steps"])
    if kind in ("side_arc_cap","chord_cap6"):
        lines += emit_side_arc(terminal,num) if kind == "side_arc_cap" else emit_chord_cap(terminal,num)
        out, sg = terminal[-2:]
        forced = f"Bracket.fact_sound {bracket(out)} {flag(sg>0)} hf{num}"
        lines.append(f"  exact not_lt_of_gt ({forced}) ({proof(out,sg<0,num)})")
        return "\n".join(lines)
    if kind == "four_cap6":
        lines.append("  exact "+cap_exclusion(terminal[1],num))
        return "\n".join(lines)
    if kind == "side_arc_long":
        _,tri,edge,point=terminal
        entries=(HULL*2)[first:first+2],(HULL*2)[second:second+2]
        assert edge==entries[0 if point=='Q' else 1]
        out=tri[:2]+point
        lines+=emit_chord_cap([kind,*entries,tri,out,-1],num)
        lines.append(f"  exact not_lt_of_gt (Bracket.fact_sound {bracket(out)} false hf{num}) ({proof(out,True,num)})")
        return "\n".join(lines)
    assert kind == "gp"
    cols = terminal[1]
    a,b,c,d,e = cols
    sg = get(data["signs"][0],a+b+c)*get(data["signs"][0],a+d+e)>0
    lines += ["  let pl : Plucker := ⟨"+",".join(str(INDEX[w]) for w in cols)+"⟩",
              "  have hrel := pl.relation W"]
    for term in ("first","second","third"):
        rel = f"0 < pl.{term}.eval W" if sg else f"pl.{term}.eval W < 0"
        lines += [f"  have h{term} : {rel} := Product.read_sound (p := pl.{term})",
                  f"    (sg := {flag(sg)}) ht{num} (by decide)"]
    lines += ["  linarith only [hrel,hfirst,hsecond,hthird]"]
    return "\n".join(lines)


def can_check(row):
    if row[0] in ("extreme","plu","side_arc_cap","chord_cap6","central_line","four_cap6","side_arc_long"):
        return True
    if row[0] == "capacity":
        _, tri, known, point, *_ = row
        return point in HULL or ({known,point} == {"P","Q"} and "".join(sorted(tri)) in CAPS)
    return False


def closed_leaf_data(path):
    deduction = dict(row for table in sorted(path.glob("deduction-*.md"))
                     for row in records(table))
    for node, kind, _, _ in records(path/"tree.md"):
        if kind != "geometry":
            continue
        rows = records(path/(node+".md"))
        data = {row[0]: row[1:] for row in rows}
        data["steps"] = [step for key,*steps in rows if key == "steps" for step in steps]
        if data["geometry"][0][0] in ("gp","side_arc_cap","chord_cap6","four_cap6","side_arc_long") and data["meshes"] == [[]] and all(
                can_check(deduction[i]) for i in data["steps"]):
            yield node, data, deduction


def main():
    header = """module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.@TABLE@
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder

/-! Geometric terminal rows from the @PAIR@ crossing tables. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.@NAMESPACE@

open Cover SignTrace
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open TwoLowerSide (vertices vertexTest_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

"""
    total = 0
    for family in ("IIRL", "BIRL"):
        mixed = family == "BIRL"
        catalogue = "MixedSigns" if mixed else "UpperSigns"
        source = ROOT/"n10/hand"/f"N6_{family}_TABLES"
        for path in sorted(source.iterdir()):
            if not path.is_dir():
                continue
            domain = path.name.removesuffix("good").removesuffix("lowx").removesuffix("lowy")
            crossed = domain.split("_")
            if mixed and crossed[0] not in LOWER_EDGES:
                crossed.reverse()
            first, second = (HULL.index(edge[0]) for edge in crossed)
            ns = catalogue+"."+domain
            module = catalogue+"."+domain.replace("_","")
            leaves = [render_leaf(node,data,deduction,first,second,mixed)
                      for node,data,deduction in closed_leaf_data(path)]
            name = path.name.replace("_","")+"Geometry.lean"
            destination = TARGET/catalogue/name
            if not leaves:
                destination.unlink(missing_ok=True)
                continue
            title = header.replace("@NAMESPACE@",ns).replace("@TABLE@",module).replace(
                "@PAIR@","/".join(crossed))
            write(destination, title+"\n\n".join(leaves)+
                  "\n\nend Heilbronn.Ten.SixBoundary.OppositeCaps."+ns+"\n")
            total += len(leaves)
    print(f"Wrote Lean sources for {total} geometric leaves.")


if __name__ == "__main__":
    main()
