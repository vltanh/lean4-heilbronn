#!/usr/bin/env python3
"""Transcribe the C1 two-central/right-pair/top proof as Lean certificates."""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
HAND = ROOT / "n10" / "hand"
sys.path.insert(0, str(HAND))
import check_c1_two_central_side_pair_top as hand  # noqa: E402

BASE = "Heilbronn.Ten.OneCorner.CentralPairSidePairTop"
DIRECTORY = ROOT / Path(*BASE.split("."))
TABLES = DIRECTORY / "Rows"
DATA = ROOT / "Heilbronn" / "Ten" / "Data" / "CentralPairSidePairTop"
MARK = chr(96)
FENCE = MARK * 3


def block(section, name):
    return re.search(FENCE + name + r"\n(.*?)" + FENCE, section, re.S)[1].strip().splitlines()


def numbers(word):
    return ", ".join(str(hand.LABELS.index(ch)) for ch in word)


def tup(word):
    return f"({numbers(word)})"


def arr(word):
    return f"[{numbers(word if word != '-' else '')}]"


def boolean(sign):
    return "true" if sign > 0 else "false"


def fact(word, sign):
    tr, parity = hand.canon(word)
    return f"({tup(tr)}, {boolean(sign * parity)})"


def signed(token):
    return token[1:], 1 if token[0] == "+" else -1


def cap_ref(word):
    return f"cap{word}"


def render_cap(line):
    root, word, sign, upper, *subst = line.split()
    assert root == "RRT"
    poly = ", ".join(f"({co * int(sign)}, [{', '.join(map(str, mon))}])"
                     for mon, co in sorted(hand.D(word).items()))
    sub = ", ".join(f"({hand.VARS.index(tok[:-1])}, {boolean(1 if tok[-1] == '+' else -1)})"
                    for tok in subst)
    return f"def {cap_ref(word)} : AreaCap := ⟨{tup(word)}, {boolean(int(sign))}, {upper}, [{poly}], [{sub}]⟩"


def render_step(line):
    key, *tokens = line.split()
    if key == "P":
        word, result = tokens
        return f".plucker ⟨{numbers(word)}⟩ {fact(*signed(result))}"
    assert key == "C"
    hull, known, cand, result, _ = tokens
    assert len(known) == 1
    return f".capacity ⟨{cap_ref(hull)},{numbers(known)},{numbers(cand)},{fact(*signed(result))}⟩"


def render_interval(line):
    kind, word, ps, index, direction, bound = line.split()
    low = "true" if direction == "lower" else "false"
    if kind == "T":
        why = f".leg {tup(word)} {arr(ps)}"
    elif kind in ("S", "X", "Y"):
        assert word == "R"
        slot = {"X": "x", "Y": "y"}.get(kind, "d" if index == "2" else "f")
        why = f".top .{slot} {arr(ps)}"
    elif kind == "B":
        assert ps == "Q"
        why = f".pair {str(word == 'y').lower()} {low}"
    elif kind == "O":
        assert word in ("dh", "fc")
        why = f".order {str(word == 'dh').lower()} {low}"
    else:
        assert (kind, word, ps, index, direction, bound) == ("E", "OD", "YPQ", "2", "lower", "837/1000")
        why = ".endpoint"
    return f"⟨{why},⟨{index},{low},{bound}⟩⟩"


def factor(name, signs):
    if name.startswith("L"):
        return f".affine {int(name[1:])}"
    if name[0] in "+-":
        word, sg = signed(name)
        return f".triangle {tup(word)} {boolean(sg)} []"
    if name in ("PAIRSUP", "TOPCOUNT", "QCENT"):
        return {"PAIRSUP": ".pairSupport", "TOPCOUNT": ".topCount", "QCENT": ".centralQuad"}[name]
    tag, *args = name.split("_")
    if tag in ("Q", "C", "DROP"):
        word, ps = args
        if tag == "Q":
            return f".quad {tup(word)} {arr(ps)}"
        if tag == "C":
            return f".triangle {tup(word)} {boolean(hand.get(signs, word))} {arr(ps)}"
        axis = 2 * hand.LABELS.index(word[-1]) - 6 + (word[1] == "C")
        return f".drop {axis} {tup(word)} {arr(ps)}"
    if tag == "SP":
        hull, points, edge = args
        assert set(hull) != set("HCDF")
        pair = numbers(points).replace(", ", " ")
        diag = numbers(edge[:2]).replace(", ", " ")
        return f".spread {tup(hull)} {pair} {diag} {boolean(int(edge[2:]))}"
    if tag in ("RX", "RY"):
        return f".side {numbers(args[0])} {str(tag == 'RY').lower()}"
    assert tag in ("TX", "TY", "TPX", "TPY") and args[0] == "R"
    return f".top {str(tag.endswith('Y')).lower()} {str(tag.startswith('TP')).lower()} {arr(args[1])}"


def render_terminal(name, section, signs):
    mark = re.search(rf"Exclusion: {MARK}([^{MARK}]+){MARK}", section)
    if mark:
        kind, *args = mark[1].split()
        if kind == "gp":
            return f".geometric (.plucker ⟨{numbers(args[0])}⟩)"
        if kind == "area_cap":
            return f".geometric (.cap {cap_ref(args[0])} {arr(args[1])})"
        assert kind == "cluster"
        a, p, fan, inside = args
        return f".geometric (.cluster {tup(a)} {numbers(p)} {tup(fan)} {numbers(inside).replace(', ', ' ')})"
    prods = [(int(weight), product.split("*")) for line in block(section, "c1top-sum")
             for item in line.split(";") if item.strip() for weight, product in [item.split()]]
    keys = sorted({key for _, row in prods for key in row})
    indices = {k: i for i, k in enumerate(keys)}
    rows = [" ".join([str(w), *(str(indices[k]) for k in row)]) for w, row in prods]
    (DATA / f"{name}.txt").write_text("\n".join(rows) + "\n")
    factors = ",\n    ".join(factor(k, signs) for k in keys)
    bounds = [line.split() for line in block(section, "c1top-box")]
    assert [axis for axis, _, _ in bounds] == list(hand.VARS)
    box = ", ".join(f"({lo},{hi})" for _, lo, hi in bounds)
    return f""".polynomial [{box}]
    [{factors}]
    (term_rows% "../../../Data/CentralPairSidePairTop/{name}.txt")"""


def render_tree(t, indices, splits, depth=2):
    pad = " " * depth
    if t not in splits:
        return f"{pad}.closed {indices[t]}"
    negative = render_tree(t + "m", indices, splits, depth + 2)
    positive = render_tree(t + "p", indices, splits, depth + 2)
    return f"{pad}.node ⟨{tup(splits[t])}, by decide⟩ [\n{negative},\n{positive}\n{pad}]"


def header(imports, doc):
    imps = "\n".join("public import " + n for n in imports)
    return f"""module

{imps}

/-! {doc} -/

@[expose] public section

namespace {BASE}

open Cover SignTrace

"""


def render_batch(group, rows, paths):
    core_imports = f"""module

public import {BASE}.Ledger
public import {BASE}.Cases
public import {BASE}.UpperData
meta import Heilbronn.Common.DataReader

/-! Fixed leaves of the right-pair, top-point case. -/

@[expose] public section

namespace {BASE}

open Cover SignTrace

set_option maxHeartbeats 0
set_option maxRecDepth 16384

"""
    text = core_imports
    for index, name, section in rows:
        geometry = block(section, "c1top-geometry")
        known = hand.initial("RRT")
        for word, sign in paths[name].items():
            hand.put(known, word, sign)
        for line in geometry:
            hand.replay(known, line.split(), "RRT")
        steps = ",\n    ".join(map(render_step, geometry))
        updates = ", ".join(map(render_interval, block(section, "c1top-bounds")))
        terminal = render_terminal(name, section, known)
        text += f"""def {name} : Leaf :=
  ⟨[{steps}],
   [{updates}],
   {terminal}⟩

theorem {name}_checked : {name}.check (initial ++ pathAt {index}) = true := by
  decide +kernel

theorem {name}_false {{h c d f : ℝ}} {{Y Z P Q R : Point}} (S : Core h c d f Y Z P Q R)
    (ht : AllHold (SFact.Holds (TwoLowerSideTop.physicalPoint
      (TwoLowerSideTop.coordinates h c d f Y Z P Q R))) (pathAt {index})) : False :=
  Leaf.sound S (S.initial_signs.append ht) {name}_checked

"""
    (TABLES / f"Rows{group}.lean").write_text(text + f"end {BASE}\n")


def main():
    for path in (TABLES, DATA):
        path.mkdir(parents=True, exist_ok=True)
    paper = (HAND / "C1_TWO_CENTRAL_SIDE_PAIR_TOP.md").read_text()
    prefix, *sections = paper.split("### Leaf ")
    assert len(sections) == 77
    caps = block(prefix, "c1top-upper")
    assert len(caps) == 14
    for line in caps:
        loc, tr, sg, ub, *seq = line.split()
        hand.upper_certificate(loc, tr, int(sg), hand.F(ub), seq)
    cap_file = header([BASE + ".UpperCaps"], "The printed monotonicity certificates.")
    cap_file += "\n".join(map(render_cap, caps))
    (DIRECTORY / "UpperData.lean").write_text(cap_file + f"\n\nend {BASE}\n")
    splits = dict(line.split() for line in block(prefix, "c1top-tree"))
    rows = [(i, sec.splitlines()[0].strip(), sec) for i, sec in enumerate(sections)]
    indices = {name: i for i, name, _ in rows}
    paths = {name: dict(map(signed, re.search(rf"Assumptions: {MARK}([^{MARK}]+)", sec)[1].split()))
             for _, name, sec in rows}
    def verify(name, path):
        if name in splits:
            for abc, sg in (("m", -1), ("p", 1)):
                verify(name + abc, {**path, splits[name]: sg})
        else:
            assert path == paths[name]
            paths[name] = path
    verify("RRT", {})
    status = "\n".join(f"  | {i} => [{', '.join(fact(word,sg) for word,sg in paths[name].items())}]"
                       for i, name, _ in rows)
    case_file = header(["Heilbronn.Ten.OneCorner.Pentagon.CaseTypes"], "The exhaustive binary sign tree.")
    case_file += f"""open Pentagon (Split)

def pathAt : ℕ → List SFact
{status}
  | _ => []

def rootTree : Cover.Tree Split :=
{render_tree("RRT", indices, splits)}

def caseSpec : Spec SFact Split where
  atoms := fun _ => []
  branches := fun _ t => [[t.val.fact false],[t.val.fact true]]
  closedOK := fun fs tag => decide (tag < 77) && pathAt tag == fs

set_option maxRecDepth 16384 in
theorem root_checked : checkTree caseSpec [] rootTree = true := by decide +kernel

end {BASE}
"""
    (DIRECTORY / "Cases.lean").write_text(case_file)
    groups = list(range(0, len(rows), 5))
    for j, i in enumerate(groups, 1):
        render_batch(j, rows[i:i+5], paths)
    table = header([f"{BASE}.Rows.Rows{j}" for j in range(1, len(groups) + 1)],
                   "The checked leaves for the right-pair, top-point count.")
    table += """set_option maxRecDepth 16384 in
theorem leaf_false {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    (i : ℕ) (hi : i < 77) (ht : AllHold (SFact.Holds (TwoLowerSideTop.physicalPoint
      (TwoLowerSideTop.coordinates h c d f Y Z P Q R))) (pathAt i)) : False := by
"""
    patterns = "|".join(["_"] * 77 + ["i"])
    table += f"  rcases i with {patterns}\n"
    table += "".join(f"  · exact {name}_false S ht\n" for _, name, _ in rows)
    table += f"  · omega\n\nend {BASE}\n"
    (DIRECTORY / "Table.lean").write_text(table)


if __name__ == "__main__":
    main()
