#!/usr/bin/env python3
"""Transcribe the fixed BIRR orientation and scalar-area tables into Lean."""

from fractions import Fraction
import json
import re
import subprocess

import port_n10_iirr_tables as tables
from port_n10_two_lower_side import ROOT, bracket, fact, flag, write


TABLE_NS = "Heilbronn.Ten.SixBoundary.LowerUpperSidePair"
IIRR_NS = "Heilbronn.Ten.SixBoundary.UpperPairSidePair"
GEOMETRY = ROOT / "n10/hand/N6_BIRR_GEOMETRY.md"
OUTPUT = ROOT / "Heilbronn/Ten/SixBoundary/LowerUpperSidePair"

READ = """
const fs = require('fs');
require('./n10/hand/check_n6_birr.js');
const geometry = fs.readFileSync('n10/hand/N6_BIRR_GEOMETRY.md', 'utf8');
const areas = fs.readFileSync('n10/hand/N6_BIRR_AREA_CHAINS.md', 'utf8');
const packet = BIRR_READ_TABLES.parse(geometry, areas);
const audit = BIRR_CHECK.check(packet);
if (!audit.complete || audit.splits !== 60 || audit.geometry !== 23 || audit.area !== 38)
  throw Error('incomplete fixed BIRR tree');
for (const node of Object.values(packet.nodes))
  if (node.kind !== 'split') node.signs = BIRR_CHECK.geometry(node);
console.log(JSON.stringify(packet));
"""


def starting_signs(base):
    proofs = {}
    projections = ("1", "2.1", "2.2.1", "2.2.2.1", "2.2.2.2.1", "2.2.2.2.2")
    for label in "PQRS":
        for edge, projection in zip(("AB", "AC", "AH", "BC", "BH", "CH"), projections):
            proofs[edge + label] = f"hb{label.lower()}.{projection}"
    proofs.update({
        "CEP": "hop.1", "EFP": "hop.2.1", "EHP": "hop.2.2.1", "FHP": "hop.2.2.2",
        "CEQ": "p.upper.2.1", "EFQ": "p.upper.2.2.1", "FHQ": "p.upper.2.2.2",
        "EHQ": "p.upper_in_HCE.2.2", "BEP": "p.BE_positive 0", "BEQ": "p.BE_positive 1",
    })
    for label in "RS":
        alias = label.lower()
        for edge, projection in zip(("AE", "AF", "BE", "BF"), ("1", "2.1", "2.2.1", "2.2.2")):
            proofs[edge + label] = f"hd{alias}.{projection}"
        proofs.update({edge + label: f"h{edge.lower()}{alias}" for edge in ("EF", "EH", "FH", "CF")})
    proofs.update({
        "CER": "p.outerR", "CES": "p.rightS", "HPQ": "hpq.1", "CPQ": "hpq.2",
        "ERS": "hers", "CRS": "p.innerS.2.1", "BRS": "p.innerSupport.2.1",
    })
    entries = list(base.items())[20:]
    assert len(entries) == 57 and set(proofs) == set(dict(entries))
    signs = ",\n    ".join(fact(word, sign > 0) for word, sign in entries)
    evidence = ",\n      ".join(
        f"Bracket.fact_intro {bracket(word)} {flag(sign > 0)} ({proofs[word]})"
        for word, sign in entries
    )
    return f"""module

public import {TABLE_NS}.Geometry

/-! The initial signs from the fixed BIRR domain. -/

@[expose] public section

noncomputable section
namespace {TABLE_NS}

open Cover SignTrace
open TwoLowerSide (vertices anchorSigns anchorSigns_hold)

def freeSigns : List SFact :=
  [{signs}]

def startingSigns : List SFact := anchorSigns ++ freeSigns

variable {{a h b c e f : ℝ}} {{X : Fin 4 → Point}}
local notation "W" => vertices a h b c e f X

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem startingSigns_hold (p : Setting a h b c e f X) : AllHold (SFact.Holds W) startingSigns := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact anchorSigns_hold p.anchors _ ht
  have hbp := p.lower_bottom_signs
  have hbq := p.bottom_signs_above 1 p.upper.1
  have hop := p.lower_outer_signs
  have hpq := lower_upper_cross_signs p.anchors (p.free_open 0) (p.free_open 1) p.lower p.upper.1
  obtain ⟨_,_,hefr,hfhr,hehr,hcfr,hhcr⟩ := SidePairCases.right_signs p.anchors (p.square 2) p.outerR
  obtain ⟨_,_,hefs,hfhs,hehs,hcfs,hhcs⟩ := SidePairCases.right_signs p.anchors (p.square 3) p.rightS
  have hbr := p.bottom_signs_above 2 hhcr
  have hbs := p.bottom_signs_above 3 hhcs
  have hehr : 0 < sarea (1,e) (0,h) (X 2) := by rw [sarea_swap₁₂]; exact neg_pos.mpr hehr
  have hehs : 0 < sarea (1,e) (0,h) (X 3) := by rw [sarea_swap₁₂]; exact neg_pos.mpr hehs
  have hdr := UpperSidePairTop.right_diagonal_signs p.anchors (p.square 2) p.outerR
  have hds := UpperSidePairTop.right_diagonal_signs p.anchors (p.square 3) p.rightS
  have hers : sarea (1,e) (X 2) (X 3) < 0 := by
    rw [sarea_swap₁₂]
    exact neg_lt_zero.mpr p.innerS.2.2
  have hh : AllHold (SFact.Holds W) freeSigns := by
    simp only [AllHold,freeSigns,List.forall_mem_cons]
    exact ⟨{evidence},List.forall_mem_nil _⟩
  exact hh t ht

end {TABLE_NS}
"""


def cap_catalogue():
    section = GEOMETRY.read_text().split("## Cap catalogue", 1)[1].split("## Nonnegative", 1)[0]
    entries = re.findall(r"^\| (C\d+) \| ([ABCEFHPQRS]{3}) \| (-?1) \| ([0-9/]+) \| (\w+) \|", section, re.M)
    assert len(entries) == 68
    caps = {(word, int(sign), Fraction(value)): (name, method) for name, word, sign, value, method in entries}
    # The barycentric refinement uses the geometric bound 11s/3 on ECR.
    caps[("CER", -1, Fraction(341, 1000))] = ("C000", "side_outer")
    return caps


def endpoint_chain(proof):
    """Keep the printed predecessors of the two incompatible final bounds."""
    updates = {entry["id"]: entry for entry in proof["updates"]}
    needed = set()
    active = [proof["end"][side] for side in ("lower", "upper")]
    while active:
        ident = active.pop()
        if ident not in needed:
            needed.add(ident)
            if ident in updates:
                active.extend(updates[ident]["sources"])
    return dict(proof, initial={ident: row for ident, row in proof["initial"].items() if ident in needed},
                updates=[row for ident, row in updates.items() if ident in needed])


def source(code):
    return (code.replace("Placement", "Setting").replace("p.domain", "p.originalDomain")
            .replace("IIRR domain", "BIRR domain").replace("two-upper side-pair", "lower-upper side-pair")
            .replace(f"import {TABLE_NS}.Costs", f"import {TABLE_NS}.Signs"))


def right_comparison(idx, item):
    kind, point, edge = item["witness"]
    assert kind == "right_compare" and point == "R" and edge in ("EF", "EH")
    projection = 1 if edge == "EF" else 2
    return (f"""def terms{idx} : SignedPoly := [(1,[{bracket(edge + point)}]), (1,[{bracket('CER')}])]

def clause{idx} : Clause := [(terms{idx}.index facts).getD []]

theorem clause{idx}_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : clause{idx}.Holds (areaVars W) := by
  apply signed_clause hs terms{idx} _ (by decide +kernel)
  simpa [terms{idx},SignedPoly.evaluate,Bracket.eval,TwoLowerSide.vertices,sixConfig,nConfig]
    using p.right_comparison.{projection}
""", f"clause{idx}_holds p hs")


def main():
    data = json.loads(subprocess.check_output(["node", "-e", READ], cwd=ROOT))
    tables.NAMESPACE = TABLE_NS
    write(OUTPUT / "Signs.lean", starting_signs(data["base"]))
    caps = cap_catalogue()
    write(OUTPUT / "Caps.lean", source(tables.cap_module(caps)))
    (OUTPUT / "Rows").mkdir(exist_ok=True)
    (OUTPUT / "Areas").mkdir(exist_ok=True)
    for name, node in data["nodes"].items():
        kind = node["kind"]
        if kind == "split":
            continue
        geometry, known = tables.geometry(caps, data["base"], node)
        if kind == "geometry":
            geometry += "\n" + tables.geometric_terminal(caps, node, known)
        row = name.capitalize()
        orientation = tables.header(f"Orientation row `{name}` of the six-contact BIRR proof.",
                                    [TABLE_NS + ".Caps"])
        orientation += "open UpperPairSidePair (same_plucker_sign_false)\n"
        write(OUTPUT / "Rows" / (row + ".lean"), source(
            orientation + f"\nnamespace {name}\n\n" + geometry + f"\nend {name}\n" + tables.finish()))
        if kind == "area":
            scalar = tables.header(f"Scalar-area row `{name}` of the six-contact BIRR proof.",
                                   [TABLE_NS + ".Rows." + row])
            scalar += """open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars Relation SignedPoly)
open UpperPairSidePair (cost_seed cap_seed zero_seed equation_clause quad_cost_clause signed_clause)
open UpperPairSidePair.ScalarTrace
"""
            chain = dict(node, proof=endpoint_chain(node["proof"]))
            body = tables.scalar(caps, chain, known, extra_clause=right_comparison)
            scalar += f"\nnamespace {name}\n\n" + body + f"\nend {name}\n"
            write(OUTPUT / "Areas" / (row + ".lean"), source(scalar + tables.finish()))
    write(OUTPUT / "Assembly.lean", source(tables.assembly(data["nodes"])))


if __name__ == "__main__":
    main()
