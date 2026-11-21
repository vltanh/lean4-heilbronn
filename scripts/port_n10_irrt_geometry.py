#!/usr/bin/env python3
"""Check the initial signed determinant table of the six-contact IRRT proof."""

import re

import port_n10_two_lower_side as shared

TABLES = shared.ROOT / "n10/hand/n6_irrt_tables"
OUTPUT = shared.OUTPUT.with_name("UpperSidePairTop")


def initial_signs():
    source = (TABLES / "INDEX.md").read_text()
    block = source.split("## Initial actual signs\n")[1].split("## Exhaustive case tree\n")[0]
    entries = re.findall(r"^\| ([ABCEFHPQRS]{3}) \| ([+-]) \|$", block, re.M)
    assert len(entries) == 81 and len({word for word,_ in entries}) == 81
    return entries


def main():
    entries = initial_signs()[20:]
    proofs = {}
    for label,alias in zip("PQRS","pqrs"):
        for edge,projection in zip(("AB","AC","AH","BC","BH","CH"),
                                   ("1","2.1","2.2.1","2.2.2.1","2.2.2.2.1","2.2.2.2.2")):
            proofs[edge+label] = f"hb{alias}.{projection}"
    proofs.update({
        "EFP": "p.upperP.2.2.1", "EHP": "p.upper_in_HCE.2.2", "FHP": "p.upperP.2.2.2",
        "EFQ": "p.topQ", "EHQ": "hehq", "FHQ": "hfhq",
        "CEQ": "hceq", "CFQ": "hcfq",
        "CEP": "p.upperP.2.1", "BEP": "p.upper_BEP_pos",
        "CER": "p.outerR", "CES": "p.rightS",
        "ERS": "hers", "CRS": "p.innerS.2.1", "BRS": "p.bottom_pair_sign",
        "EQR": "p.top_side_sign 2 (by decide) p.outerR",
        "EQS": "p.top_side_sign 3 (by decide) p.rightS",
    })
    for label,alias in zip("QRS","qrs"):
        for edge,projection in zip(("AE","AF","BE","BF"),("1","2.1","2.2.1","2.2.2")):
            proofs[edge+label] = f"hdiag{alias}.{projection}"
    for label,alias in zip("RS","rs"):
        proofs |= {edge+label: f"h{edge.lower()}{alias}" for edge in ("EF","EH","FH","CF")}
    assert set(proofs) == {word for word,_ in entries}
    listed = ",\n    ".join(shared.fact(word,sg == "+") for word,sg in entries)
    lines = ",\n      ".join(
        f"Bracket.fact_intro {shared.bracket(word)} {shared.flag(sg == '+')} ({proofs[word]})"
        for word,sg in entries
    )
    source = """module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Geometry

/-! The complete initial sign table from the fixed IRRT index. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop

open Cover SignTrace
open TwoLowerSide (vertices anchorSigns anchorSigns_hold)

def freeSigns : List SFact :=
  [@TABLE@]

def startingSigns : List SFact := anchorSigns ++ freeSigns

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => vertices a h b c e f X

theorem Placement.noncollinear (p : Placement a h b c e f X)
    (i j k : ℕ) (hi : i < 10) (hj : j < 10) (hk : k < 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Bracket.eval W (i,j,k) ≠ 0 := by
  simp only [Bracket.eval,vertices,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk]
  exact p.area_ne ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ (fun h => hij (congrArg Fin.val h))
    (fun h => hjk (congrArg Fin.val h)) (fun h => hik (congrArg Fin.val h))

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
  obtain ⟨_,_,hceq,hfhq,hhq,hcfq,_⟩ := SidePairCases.top_signs p.anchors (p.square 1) p.topQ
  obtain ⟨_,_,hefr,hfhr,hhr,hcfr,_⟩ := SidePairCases.right_signs p.anchors (p.square 2) p.outerR
  obtain ⟨_,_,hefs,hfhs,hhs,hcfs,_⟩ := SidePairCases.right_signs p.anchors (p.square 3) p.rightS
  have hdiagq := p.top_diagonal_signs
  have hdiagr := right_diagonal_signs p.anchors (p.square 2) p.outerR
  have hdiags := right_diagonal_signs p.anchors (p.square 3) p.rightS
  have hehq : sarea (1,e) (0,h) (X 1) < 0 := by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr hhq
  have hehr : 0 < sarea (1,e) (0,h) (X 2) := by rw [sarea_swap₁₂]; exact neg_pos.mpr hhr
  have hehs : 0 < sarea (1,e) (0,h) (X 3) := by rw [sarea_swap₁₂]; exact neg_pos.mpr hhs
  have hers : sarea (1,e) (X 2) (X 3) < 0 := by
    rw [sarea_swap₁₂]
    exact neg_lt_zero.mpr p.innerS.2.2
  simp only [freeSigns,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with @CASES@
  exacts [@PROOFS@]

end Heilbronn.Ten.SixBoundary.UpperSidePairTop
"""
    source = source.replace("@TABLE@",listed).replace("@CASES@"," | ".join(["rfl"]*len(entries))).replace("@PROOFS@",lines)
    shared.write(OUTPUT/"Signs.lean",source)


if __name__ == "__main__":
    main()
