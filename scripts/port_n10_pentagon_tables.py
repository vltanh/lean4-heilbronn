#!/usr/bin/env python3
"""Transcribe the exact-pentagon ledger into the shared Lean certificate format."""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
HAND = ROOT / "n10" / "hand"
SOURCE = HAND / "C1_PENTAGON.md"
PENTAGON = ROOT / "Heilbronn" / "Ten" / "OneCorner" / "Pentagon"
DATA = ROOT / "Heilbronn" / "Ten" / "Data" / "Pentagon"

# The manuscript checker reconstructs the orientation recorded for each
# factor. Lean checks the arithmetic, and the geometric proof justifies
# these exact orientations separately.
sys.path.insert(0, str(HAND))
import check_c1_pentagon as manuscript


def truth(sign):
    assert sign in (-1, 1)
    return "true" if sign == 1 else "false"


def labels(word):
    return [str(manuscript.LABELS.index(letter)) for letter in word]


def tuple_of(word):
    return "(" + ",".join(labels(word)) + ")"


def inside_of(word, count):
    points = [] if word == "-" else labels(word)
    assert len(points) == int(count)
    return "[" + ",".join(points) + "]"


def local_factor(known, line):
    token, kind, *args = line.split()
    if kind in ("triangle", "quad"):
        word, count, inside = args
        sign = truth(manuscript.get(known, word[:3]))
        expression = f".{kind} {tuple_of(word)} {sign} {inside_of(inside, count)}"
    elif kind == "drop":
        coordinate, word, count, inside = args
        index = manuscript.VARS.index(coordinate)
        expression = f".drop {index} {tuple_of(word)} {inside_of(inside, count)}"
    elif kind == "ear":
        (name,) = args
        expression = f".ear .{name}"
    elif kind == "mesh":
        word, sign, index = args
        expression = f".mesh {tuple_of(word)} {truth(int(sign))} {index}"
    elif kind == "spread":
        word, inner, diagonal, sign, constant = args
        direction = truth(manuscript.get(known, word[:3]))
        point_labels = " ".join(labels(inner + diagonal))
        expression = f".spread {tuple_of(word)} {direction} {point_labels} {truth(int(sign))} ({constant})"
    else:
        raise ValueError(line)
    return token, expression


def factor(token, local):
    if token in local:
        return local[token]
    if token in manuscript.G:
        return f".global .{token}"
    if re.fullmatch(r"L\d+", token):
        return f".affine {token[1:]}"
    match = re.fullmatch(r"T([pm])([OHCDFYZXPQ]{3})", token)
    assert match, token
    return f".triangle {tuple_of(match[2])} {truth(1 if match[1] == 'p' else -1)} []"


def paths(source):
    nodes = {}
    for line in manuscript.block(source, "c1-tree").splitlines():
        name, triangle, minus, plus = line.split()
        nodes[name] = (triangle, minus, plus)

    def visit(name, assignments):
        if name not in nodes:
            yield name, assignments
            return
        triangle, minus, plus = nodes[name]
        yield from visit(minus, assignments + [(triangle, -1)])
        yield from visit(plus, assignments + [(triangle, 1)])

    for line in manuscript.block(source, "c1-roots").splitlines():
        name, *signs = line.split()
        initial = list(zip(("OPQ", "CPQ", "DPQ", "FPQ"), map(int, signs)))
        yield from visit(name, initial)


def render_row(name, section, assignments):
    known = dict(manuscript.BASE)
    meshes = set()
    for triangle, sign in assignments:
        manuscript.put(known, triangle, sign)
    for line in manuscript.block(section, "c1-geometry").splitlines():
        if line.strip():
            manuscript.apply_step(known, meshes, line.split())
    local = dict(local_factor(known, line) for line in manuscript.block(section, "c1-factors").splitlines())
    sums = manuscript.block(section, "c1-sum")
    terms = []
    for operation in re.split(r"[;\n]", sums):
        if not operation.strip():
            continue
        weight, product = operation.split()
        assert int(weight) > 0
        terms.append((weight, product.split("*")))
    tokens = sorted({token for _, product in terms for token in product})
    indices = {token: index for index, token in enumerate(tokens)}
    lines = [" ".join([weight, *(str(i) for i in sorted(indices[token] for token in product))])
             for weight, product in terms]
    (DATA / f"{name}.txt").write_text("\n".join(lines) + "\n")
    out = [
        f"def factors{name} : List Factor := [",
        ",\n".join(f"  {factor(token, local)}" for token in tokens) + "]",
        "",
        f"private def terms{name} : List (ℤ × List ℕ) :=",
        f'  term_rows% "../../../Data/Pentagon/{name}.txt"',
        "",
        f"theorem row{name}_false {{z : ℕ → ℝ}} (hz : Box z)",
        f"    (h : ∀ f ∈ factors{name}, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by",
        f"  apply TableCertificate.row_false (factors{name}.map Factor.expr) terms{name} (by decide +kernel)",
        "    (unitCoordinates z) (unitCoordinates_mem hz)",
        "  intro e he",
        "  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he",
        "  exact h f hf",
    ]
    return "\n".join(out), len(terms)


def render_step(line):
    kind, *args = line.split()
    if kind == "imp":
        t, sign, name = args
        return f".implication {tuple_of(t)} {truth(int(sign))} .{name}"
    if kind == "mesh":
        word, sign = args
        return f".mesh {tuple_of(word)} {truth(int(sign))}"
    assert kind == "via", line
    x, hull, chord, sign = args
    a, b = labels(chord)
    return f".via ⟨{labels(x)[0]},{tuple_of(hull)},{a},{b},{truth(int(sign))}⟩"


def geometric_closure(line):
    kind, *args = line.split()
    if kind == "cluster":
        hull, center, sector, inner = args
        return f".clustered {tuple_of(hull)} {labels(center)[0]} {tuple_of(sector)} {tuple_of(inner)}"
    if kind == "four":
        hull, inner = args
        return f".four {tuple_of(hull)} {tuple_of(inner)}"
    assert kind == "cap", line
    hull, inner = args
    return f".cap {tuple_of(hull)} {tuple_of(inner)}"


def render_case_data(source, sections, orientations):
    indexes = {name: index for index, name in enumerate(sections)}
    nodes = {}
    for line in manuscript.block(source, "c1-tree").splitlines():
        name, t, minus, plus = line.split()
        nodes[name] = (t, minus, plus)

    def tree(name, indent):
        if name not in nodes:
            return f".closed {indexes[name]}"
        triangle, minus, plus = nodes[name]
        return (f".node ⟨{tuple_of(triangle)}, by decide⟩ [\n"
                f"{indent}  {tree(minus, indent + '  ')},\n"
                f"{indent}  {tree(plus, indent + '  ')}]")

    header = """module

public import Heilbronn.Ten.OneCorner.Pentagon.CaseTypes
public import Heilbronn.Ten.OneCorner.Pentagon.Tables

/-! The literal orientation tree, step lists and terminal cases of the pentagon proof. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.Pentagon

open Cover SignTrace
"""
    chunks = [header]
    roots = ",\n".join("  " + tree(f"R{i}", "  ") for i in range(1, 10))
    chunks.append(f"def rootTree : Fin 9 → Cover.Tree Split := ![\n{roots}]")

    initial = manuscript.block(source, "c1-global-signs").split()
    base = [f"  Bracket.fact {tuple_of(token[1:])} {truth(1 if token[0] == '+' else -1)}"
            for token in initial]
    chunks.append("def printedBaseSigns : List SFact := [\n" + ",\n".join(base) + "]")
    mesh_labels = "OHCYZX"
    pattern = []
    for word, sign in manuscript.MESH_BASIC.items():
        relative = ",".join(str(mesh_labels.index(label)) for label in word)
        pattern.append(f"  (({relative}),{truth(sign)})")
    assert len(pattern) == 20
    chunks.append("def meshPattern : List (Bracket × Bool) := [\n" + ",\n".join(pattern) + "]")

    paths = []
    for name, assignment in orientations.items():
        signs = [truth(sign) for _, sign in assignment[:4]] + ["false"]
        path = [f"Bracket.fact {t} {sg}" for t, sg in zip(
            ["(0,8,9)","(2,8,9)","(3,8,9)","(4,8,9)","(1,8,9)"], signs)]
        path.extend(f"Bracket.fact {tuple_of(t)} {truth(sg)}" for t, sg in assignment[4:])
        paths.append(f"  | {indexes[name]} => some [{','.join(path)}] -- {name}")
    chunks.append("def pathFacts : ℕ → Option (List SFact)\n" +
                  "\n".join(sorted(paths, key=lambda s: int(s.split()[1]))) + "\n  | _ => none")

    trace = []
    closure = []
    factors = []
    for name, section in sections.items():
        steps = [render_step(line) for line in manuscript.block(section, "c1-geometry").splitlines()
                 if line.strip()]
        trace.append(f"  | {indexes[name]} => [ -- {name}\n    " + ",\n    ".join(steps) + "]")
        if "c1-exclude" in section:
            end = geometric_closure(manuscript.block(section, "c1-exclude"))
            closure.append(f"  | {indexes[name]} => some ({end}) -- {name}")
        else:
            factors.append(f"  | {indexes[name]} => some factors{name}")
    chunks.append("def trace : ℕ → List Derivation\n" + "\n".join(trace) + "\n  | _ => []")
    chunks.append("def geometricClosure : ℕ → Option GeometricClosure\n" + "\n".join(closure) + "\n  | _ => none")
    chunks.append("def polynomialFactors : ℕ → Option (List Factor)\n" + "\n".join(factors) + "\n  | _ => none")

    sound = ["theorem polynomial_false {z : ℕ → ℝ} (hz : Box z) {leaf : ℕ} {fs : List Factor}",
             "    (he : polynomialFactors leaf = some fs) (hn : ∀ f ∈ fs, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by",
             "  rcases leaf with " + " | ".join(["_"] * 42 + ["leaf"]),
             "  all_goals simp only [polynomialFactors, Option.some.injEq, reduceCtorEq] at he",
             "  all_goals subst fs"]
    for name, section in sections.items():
        if "c1-exclude" not in section:
            sound.append(f"  · exact row{name}_false hz hn")
    chunks.append("\n".join(sound))
    chunks.append("end Heilbronn.Ten.OneCorner.Pentagon")
    (PENTAGON / "CaseData.lean").write_text("\n\n".join(chunks) + "\n")


def main():
    source = SOURCE.read_text()
    sections = dict(re.findall(r"### Leaf (R[1-9][mp]*)\n(.*?)(?=\n### Leaf |\n## 7\.)", source, re.S))
    orientations = dict(paths(source))
    assert len(sections) == 42 and sections.keys() == orientations.keys()
    total_terms = total_polynomials = 0
    partitions = {f"R{i}": [] for i in range(1, 10)}
    DATA.mkdir(parents=True, exist_ok=True)
    (PENTAGON / "Tables").mkdir(parents=True, exist_ok=True)
    for name, section in sections.items():
        if "```c1-exclude\n" in section:
            continue
        row, count = render_row(name, section, orientations[name])
        partitions[name[:2]].append(row)
        total_polynomials += 1
        total_terms += count
    assert (total_polynomials, total_terms) == (34, 3317)

    header = """module

public import Heilbronn.Ten.OneCorner.Pentagon.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed polynomial rows for one root of the pentagon catalogue. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.Pentagon

set_option maxRecDepth 8192
set_option maxHeartbeats 0
"""
    for name, rows in partitions.items():
        (PENTAGON / "Tables" / f"{name}.lean").write_text(
            header + "\n" + "\n\n".join(rows) + "\n\nend Heilbronn.Ten.OneCorner.Pentagon\n"
        )
    imports = "\n".join(f"public import Heilbronn.Ten.OneCorner.Pentagon.Tables.{name}" for name in partitions)
    (PENTAGON / "Tables.lean").write_text(f"module\n\n{imports}\n")
    render_case_data(source, sections, orientations)


if __name__ == "__main__":
    main()
