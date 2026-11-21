#!/usr/bin/env python3
"""Transcribe the initial signed determinant table of the six-contact IIRR proof."""

import json
import re
from port_n10_two_lower_side import ROOT, fact, flag, bracket, write

SOURCE = ROOT / "n10/hand/N6_IIRR_GEOMETRY.md"
OUTPUT = ROOT / "Heilbronn/Ten/SixBoundary/UpperPairSidePair"


def signs():
    base = json.loads(re.search(r"^\| base \| (.*) \|$",SOURCE.read_text(),re.M)[1])
    assert len(base) == 76
    return base


def main():
    entries = list(signs().items())[20:]
    proofs = {}
    for label,alias in zip("PQRS","pqrs"):
        for edge,projection in zip(("AB","AC","AH","BC","BH","CH"),
                                   ("1","2.1","2.2.1","2.2.2.1","2.2.2.2.1","2.2.2.2.2")):
            proofs[edge+label] = f"hb{alias}.{projection}"
    for label,upper,index in zip("PQ",("upperP","upperQ"),range(2)):
        proofs |= {"EF"+label: f"p.{upper}.2.2.1",
                   "FH"+label: f"p.{upper}.2.2.2",
                   "CE"+label: f"p.{upper}.2.1",
                   "EH"+label: f"(p.upper_in_HCE {index} p.{upper}).2.2",
                   "BE"+label: f"p.upper_BE_pos {index} p.{upper}"}
    for label,alias in zip("RS","rs"):
        for edge,projection in zip(("AE","AF","BE","BF"),("1","2.1","2.2.1","2.2.2")):
            proofs[edge+label] = f"hd{alias}.{projection}"
        proofs |= {edge+label: f"h{edge.lower()}{alias}" for edge in ("EF","EH","FH","CF")}
    proofs.update({"CER":"p.outerR","CES":"p.rightS","HPQ":"p.upper_order","ERS":"hers",
                   "CRS":"p.innerS.2.1","BRS":"p.bottom_pair_sign"})
    assert set(proofs) == {word for word,_ in entries}
    listed = ",\n    ".join(fact(word,sg>0) for word,sg in entries)
    lines = ",\n      ".join(
        f"Bracket.fact_intro {bracket(word)} {flag(sg>0)} ({proofs[word]})"
        for word,sg in entries)
    source = """module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Geometry
import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Geometry

/-! The complete initial sign table from the fixed IIRR domain. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperPairSidePair

open Cover SignTrace
open TwoLowerSide (vertices anchorSigns anchorSigns_hold)

def freeSigns : List SFact :=
  [@TABLE@]

def startingSigns : List SFact := anchorSigns ++ freeSigns

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => vertices a h b c e f X

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem startingSigns_hold (p : Placement a h b c e f X) :
    AllHold (SFact.Holds W) startingSigns := by
  intro fact hf
  rcases List.mem_append.mp hf with ha | hf
  · exact anchorSigns_hold p.anchors _ ha
  have hbp := p.bottom_signs 0
  have hbq := p.bottom_signs 1
  have hbr := p.bottom_signs 2
  have hbs := p.bottom_signs 3
  obtain ⟨_,_,hefr,hfhr,hehr,hcfr,_⟩ := SidePairCases.right_signs p.anchors (p.square 2) p.outerR
  obtain ⟨_,_,hefs,hfhs,hehs,hcfs,_⟩ := SidePairCases.right_signs p.anchors (p.square 3) p.rightS
  have hehr : 0 < sarea (1,e) (0,h) (X 2) := by rw [sarea_swap₁₂]; exact neg_pos.mpr hehr
  have hehs : 0 < sarea (1,e) (0,h) (X 3) := by rw [sarea_swap₁₂]; exact neg_pos.mpr hehs
  have hdr := UpperSidePairTop.right_diagonal_signs p.anchors (p.square 2) p.outerR
  have hds := UpperSidePairTop.right_diagonal_signs p.anchors (p.square 3) p.rightS
  have hers : sarea (1,e) (X 2) (X 3) < 0 := by
    rw [sarea_swap₁₂]
    exact neg_lt_zero.mpr p.innerS.2.2
  have hh : AllHold (SFact.Holds W) freeSigns := by
    simp only [AllHold,freeSigns,List.forall_mem_cons]
    exact ⟨@PROOFS@,List.forall_mem_nil _⟩
  exact hh fact hf

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
"""
    write(OUTPUT/"Signs.lean",source.replace("@TABLE@",listed).replace("@PROOFS@",lines))


if __name__ == "__main__":
    main()
