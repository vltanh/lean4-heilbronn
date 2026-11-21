#!/usr/bin/env python3
"""Transcribe the determinant contexts in the two BRTT proof catalogues."""

import argparse
import json
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[1]
BASE = "Heilbronn.Ten.SixBoundary.LowerRightTopPair"
DEST = ROOT / Path(BASE.replace(".", "/")) / "Tables"
LABELS = "ABCEFHPQRS"


def read_catalogue(positive):
    # The reader parses the literal Markdown. The generated Lean code checks the deductions.
    js = r"""
const { readFileSync } = require('fs');
const path = require('path');
const { createN6RemainingBRTTReader } = require('./n10/hand/N6_BTTT_REMAINING_BRTT_REPLAY.js');
const word = process.argv[1];
const kind = word === '+' ? 'CONVEX' : 'TRIANGULAR';
const api = createN6RemainingBRTTReader(word);
const dir = `n10/hand/N6_BTTT_REMAINING_BRTT_${kind}_TABLES`;
const index = readFileSync(path.join(dir, 'INDEX.md'), 'utf8');
const tables = {};
for (const { file } of api.printedFiles(index))
  tables[file] = readFileSync(path.join(dir, file), 'utf8');
process.stdout.write(JSON.stringify(api.parsePrinted(index, tables)));
"""
    return json.loads(subprocess.check_output(["node", "-e", js, "+" if positive else "-"], cwd=ROOT))


def indices(word):
    return ",".join(str(LABELS.index(ch)) for ch in word)


def bracket(word):
    return f"({indices(word)})"


def fact(word, positive):
    return f"Bracket.fact {bracket(word)} {str(positive).lower()}"


def lean_list(rows):
    return "[" + ",\n    ".join(rows) + "]"


def known_sign(known, word):
    ids = [LABELS.index(ch) for ch in word]
    parity = sum(a > b for j, a in enumerate(ids) for b in ids[j + 1:])
    ordered = "".join(LABELS[i] for i in sorted(ids))
    return known.get(ordered, 0) * (-1)**parity


def via_proof(entry, known, prev, out, k):
    _, container, p, line = entry["why"]
    if known_sign(known, container) < 0:
        container = container[0] + container[2] + container[1]
    if any(known_sign(known, line + a) < 0 for a in container if a not in line):
        line = line[::-1]
    i, j = map(LABELS.index, line)
    a, b, c = map(LABELS.index, container)
    p = LABELS.index(p)
    zeros = {i: "sarea_self₁₃", j: "sarea_self₂₃"}
    premises = []
    for v in (a, b, c):
        if v in zeros:
            premises.append(f"(by rw [{zeros[v]}])")
        else:
            premises.append(f"(show 0 < sarea (W {i}) (W {j}) (W {v}) from\n"
                            f"        Bracket.read_sound {prev} (b := ({i},{j},{v})) (sg := true) (by decide +kernel)).le")
    return f"""  have hin{k} : InTriangle (W {p}) (W {a}) (W {b}) (W {c}) :=
    ⟨Bracket.read_sound {prev} (b := ({a},{b},{p})) (sg := true) (by decide +kernel),
      Bracket.read_sound {prev} (b := ({b},{c},{p})) (sg := true) (by decide +kernel),
      Bracket.read_sound {prev} (b := ({c},{a},{p})) (sg := true) (by decide +kernel)⟩
  have hv{k} : 0 ≤ sarea (W {i}) (W {j}) (W {p}) :=
    QuadrilateralThree.chord_nonneg hin{k}
      {premises[0]} {premises[1]} {premises[2]}
  have hn{k} := S.domain.nonzero (a := {i}) (b := {j}) (c := {p})
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have {out} := List.forall_mem_cons.mpr
    ⟨Bracket.fact_intro ({i},{j},{p}) true (lt_of_le_of_ne hv{k} hn{k}.symm), {prev}⟩
"""


def write_context(positive, number, ctxt):
    folder = "Convex" if positive else "Triangular"
    module = f"{BASE}.Tables.{folder}.Context{number}"
    orient = str(positive).lower()
    branches = [fact(w[:3], w[3] == "+") for w in ctxt["given"]]
    decls = [f"def given : List SFact := {lean_list(branches)}\n",
             f"def signs0 : List SFact := startingSigns {orient}\n"]
    proofs = [f"  have holds0 : AllHold (SFact.Holds W) signs0 := S.startingSigns_hold {orient} ht\n"]
    trace = ctxt["trace"]
    index = 0
    step = 0
    while index < len(trace):
        row = trace[index]
        tag = row["why"][0]
        old, new = f"signs{step}", f"signs{step+1}"
        prev, out = f"holds{step}", f"holds{step+1}"
        if tag == "plu":
            checks = []
            recent = []
            while index < len(trace) and trace[index]["why"][0] == "plu" and len(checks) < 8:
                row = trace[index]
                sign = fact(row["word"], row["sign"] == 1)
                checks.append(f"(⟨{indices(row['why'][1])}⟩, {sign})")
                recent.append(sign)
                index += 1
            decls.append(f"def trace{step} : List (Plucker × SFact) := {lean_list(checks)}\n")
            decls.append(f"def {new} : List SFact := {lean_list(recent[::-1])} ++ {old}\n")
            proofs.append(f"""  have {out} : AllHold (SFact.Holds W) {new} :=
    applyTrace_sound {prev} (steps := trace{step}) (by decide +kernel)
""")
        else:
            sign = fact(row["word"], row["sign"] == 1)
            decls.append(f"def {new} : List SFact := ({sign}) :: {old}\n")
            if tag == "branch":
                proofs.append(f"""  have {out} : AllHold (SFact.Holds W) {new} :=
    List.forall_mem_cons.mpr ⟨hgiven _ (by decide +kernel), {prev}⟩
""")
            elif tag == "via":
                proofs.append(via_proof(row, ctxt["known"], prev, out, step))
            else:
                raise ValueError(f"Unknown trace instruction {tag}")
            index += 1
        step += 1
    dest = DEST / folder / f"Context{number}.lean"
    dest.parent.mkdir(parents=True, exist_ok=True)
    text = f"""module

public import {BASE}.InitialSigns

/-! Determinant context {number} for the {folder.lower()} BRTT catalogue. -/

@[expose] public section

noncomputable section
namespace {module}

open Cover SignTrace
open LowerUpperPairSide (pointAt)

set_option maxRecDepth 4096
set_option maxHeartbeats 0

variable {{a h b c e f : ℝ}} {{X : Fin 4 → Point}}
local notation "W" => pointAt a h b c e f X

{chr(10).join(decls)}
def facts : List SFact := signs{step}

theorem facts_hold (S : Setting a h b c e f X)
    (ht : OrientHolds {orient} (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) given) : AllHold (SFact.Holds W) facts := by
{''.join(proofs)}  exact holds{step}

end {module}
"""
    if not dest.exists() or dest.read_text() != text:
        dest.write_text(text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=["triangular", "convex"])
    parser.add_argument("ids", nargs="*", type=int)
    args = parser.parse_args()
    positive = args.kind == "convex"
    contexts = read_catalogue(positive)["contexts"]
    for number in (args.ids or range(len(contexts))):
        write_context(positive, number, contexts[number])
