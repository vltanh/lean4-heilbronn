module

public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialSigns
public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.Rows

/-! Starting the three verified sign traces from the actual placement. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.SidePairOppositeCentral

open Cover SignTrace

set_option maxRecDepth 4096

section
variable {x : ℕ → ℝ}

local notation "O" => cloud x 0
local notation "H" => cloud x 1
local notation "C" => cloud x 2
local notation "D" => cloud x 3
local notation "F" => cloud x 4
local notation "Y" => cloud x 5
local notation "Z" => cloud x 6
local notation "P" => cloud x 7
local notation "Q" => cloud x 8
local notation "R" => cloud x 9


theorem initialC0_holds (p : Placement false x) (hx : Box false x)
    (hAngular : 0 < sarea O Y Z) :
    AllHold (SFact.Holds (physicalPoint x)) initialC0 := by
  have anchors := anchorSigns p.anchors
  have rsP := rightSigns p.anchors (p.inSquare 7) p.pCell
  have rsQ := rightSigns p.anchors (p.inSquare 8) p.qCell
  have lsR := leftSigns p.anchors (p.inSquare 9) p.rCell
  have po := p.cap_pair_signs (by decide) p.pCell
  have qo := p.cap_pair_signs (by decide) p.qCell
  have mhY := anchor_hull p.anchors (Or.inr p.yCell)
  have mhZ := anchor_hull p.anchors (Or.inr p.zCell)
  have odY := p.above_od hx (i := 5) (by decide)
  have odZ := p.above_od hx (i := 6) (by decide)
  have dpq : sarea D P Q < 0 := by rw [sarea_swap₁₂]; exact neg_neg_of_pos p.qInDCP.2.2

  have negativeHFY : sarea H F Y < 0 := by
    rw [sarea_swap₁₂]; exact neg_neg_of_pos p.yCell.2.2.2
  have negativeHFZ : sarea H F Z < 0 := by
    rw [sarea_swap₁₂]; exact neg_neg_of_pos p.zCell.2.2.2
  simp only [initialC0, AllHold, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  exact ⟨
    Bracket.fact_intro (0, 1, 2) false (anchors.ohc),
    Bracket.fact_intro (0, 1, 3) false (anchors.ohd),
    Bracket.fact_intro (0, 1, 4) false (anchors.ohf),
    Bracket.fact_intro (0, 2, 3) true (anchors.ocd),
    Bracket.fact_intro (0, 2, 4) true (anchors.ocf),
    Bracket.fact_intro (0, 3, 4) true (anchors.odf),
    Bracket.fact_intro (1, 2, 3) true (anchors.hcd),
    Bracket.fact_intro (1, 2, 4) true (anchors.hcf),
    Bracket.fact_intro (1, 3, 4) true (anchors.hdf),
    Bracket.fact_intro (2, 3, 4) true (anchors.cdf),
    Bracket.fact_intro (0, 7, 8) true (p.qInDOP.2.1),
    Bracket.fact_intro (0, 7, 9) true (po.1),
    Bracket.fact_intro (0, 8, 9) true (qo.1),
    Bracket.fact_intro (2, 7, 8) true (p.qInDCP.2.1),
    Bracket.fact_intro (3, 7, 8) false (dpq),
    Bracket.fact_intro (3, 7, 9) false (po.2.2.2.1),
    Bracket.fact_intro (3, 8, 9) false (qo.2.2.2.1),
    Bracket.fact_intro (4, 7, 9) false (po.2.2.2.2),
    Bracket.fact_intro (4, 8, 9) false (qo.2.2.2.2),
    Bracket.fact_intro (0, 3, 5) true (odY),
    Bracket.fact_intro (0, 3, 6) true (odZ),
    Bracket.fact_intro (0, 5, 9) true (p.below_or hx (by decide) mhY),
    Bracket.fact_intro (0, 6, 9) true (p.below_or hx (by decide) mhZ),
    Bracket.fact_intro (0, 1, 5) false ((p.ohoc (i := 5) (by decide)).1),
    Bracket.fact_intro (0, 2, 5) true ((p.ohoc (i := 5) (by decide)).2),
    Bracket.fact_intro (1, 2, 5) true (p.yCell.1),
    Bracket.fact_intro (1, 4, 5) false (negativeHFY),
    Bracket.fact_intro (2, 3, 5) true (p.yCell.2.1),
    Bracket.fact_intro (3, 4, 5) true (p.yCell.2.2.1),
    Bracket.fact_intro (0, 1, 6) false ((p.ohoc (i := 6) (by decide)).1),
    Bracket.fact_intro (0, 2, 6) true ((p.ohoc (i := 6) (by decide)).2),
    Bracket.fact_intro (1, 2, 6) true (p.zCell.1),
    Bracket.fact_intro (1, 4, 6) false (negativeHFZ),
    Bracket.fact_intro (2, 3, 6) true (p.zCell.2.1),
    Bracket.fact_intro (3, 4, 6) true (p.zCell.2.2.1),
    Bracket.fact_intro (0, 1, 7) false ((p.ohoc (i := 7) (by decide)).1),
    Bracket.fact_intro (0, 2, 7) true ((p.ohoc (i := 7) (by decide)).2),
    Bracket.fact_intro (1, 2, 7) true (rsP.hc),
    Bracket.fact_intro (1, 4, 7) false (rsP.hf),
    Bracket.fact_intro (2, 3, 7) false (rsP.cd),
    Bracket.fact_intro (3, 4, 7) true (rsP.df),
    Bracket.fact_intro (0, 3, 7) false (rsP.od),
    Bracket.fact_intro (0, 4, 7) false (rsP.of_),
    Bracket.fact_intro (1, 3, 7) false (rsP.hd),
    Bracket.fact_intro (2, 4, 7) false (rsP.cf),
    Bracket.fact_intro (0, 1, 8) false ((p.ohoc (i := 8) (by decide)).1),
    Bracket.fact_intro (0, 2, 8) true ((p.ohoc (i := 8) (by decide)).2),
    Bracket.fact_intro (1, 2, 8) true (rsQ.hc),
    Bracket.fact_intro (1, 4, 8) false (rsQ.hf),
    Bracket.fact_intro (2, 3, 8) false (rsQ.cd),
    Bracket.fact_intro (3, 4, 8) true (rsQ.df),
    Bracket.fact_intro (0, 3, 8) false (rsQ.od),
    Bracket.fact_intro (0, 4, 8) false (rsQ.of_),
    Bracket.fact_intro (1, 3, 8) false (rsQ.hd),
    Bracket.fact_intro (2, 4, 8) false (rsQ.cf),
    Bracket.fact_intro (0, 1, 9) false ((p.ohoc (i := 9) (by decide)).1),
    Bracket.fact_intro (0, 2, 9) true ((p.ohoc (i := 9) (by decide)).2),
    Bracket.fact_intro (1, 2, 9) true (lsR.hc),
    Bracket.fact_intro (1, 4, 9) true (lsR.hf),
    Bracket.fact_intro (2, 3, 9) true (lsR.cd),
    Bracket.fact_intro (3, 4, 9) true (lsR.df),
    Bracket.fact_intro (0, 3, 9) true (lsR.od),
    Bracket.fact_intro (0, 4, 9) true (lsR.of_),
    Bracket.fact_intro (1, 3, 9) true (lsR.hd),
    Bracket.fact_intro (2, 4, 9) true (lsR.cf),
    Bracket.fact_intro (2, 5, 7) false (p.cv_right_sign (i := 5) (j := 7) (by decide) (by decide) (by decide) p.pCell mhY),
    Bracket.fact_intro (3, 5, 7) true (p.dv_right_sign (i := 5) (j := 7) (by decide) (by decide) (by decide) odY p.pCell),
    Bracket.fact_intro (2, 5, 8) false (p.cv_right_sign (i := 5) (j := 8) (by decide) (by decide) (by decide) p.qCell mhY),
    Bracket.fact_intro (3, 5, 8) true (p.dv_right_sign (i := 5) (j := 8) (by decide) (by decide) (by decide) odY p.qCell),
    Bracket.fact_intro (1, 5, 9) true (p.hvr_sign (i := 5) (by decide) mhY),
    Bracket.fact_intro (2, 6, 7) false (p.cv_right_sign (i := 6) (j := 7) (by decide) (by decide) (by decide) p.pCell mhZ),
    Bracket.fact_intro (3, 6, 7) true (p.dv_right_sign (i := 6) (j := 7) (by decide) (by decide) (by decide) odZ p.pCell),
    Bracket.fact_intro (2, 6, 8) false (p.cv_right_sign (i := 6) (j := 8) (by decide) (by decide) (by decide) p.qCell mhZ),
    Bracket.fact_intro (3, 6, 8) true (p.dv_right_sign (i := 6) (j := 8) (by decide) (by decide) (by decide) odZ p.qCell),
    Bracket.fact_intro (1, 6, 9) true (p.hvr_sign (i := 6) (by decide) mhZ),
    Bracket.fact_intro (0, 5, 6) true (hAngular),
    Bracket.fact_intro (0, 4, 5) false (p.below_of_y hx hAngular)⟩

theorem initialC1_holds (p : Placement true x) (hx : Box true x)
    (sg : Bool) (hAngular : OrientHolds sg (sarea H P Q)) :
    AllHold (SFact.Holds (physicalPoint x)) (initialC1 sg) := by
  have anchors := anchorSigns p.anchors
  have rsP := rightSigns p.anchors (p.inSquare 7) p.pCell
  have rsQ := rightSigns p.anchors (p.inSquare 8) p.qCell
  have lsR := leftSigns p.anchors (p.inSquare 9) p.rCell
  have po := p.cap_pair_signs (by decide) p.pCell
  have qo := p.cap_pair_signs (by decide) p.qCell
  have mhY := anchor_hull p.anchors (Or.inl p.yCell)
  have mhZ := anchor_hull p.anchors (Or.inr p.zCell)
  have odY := p.above_od hx (i := 5) (by decide)
  have odZ := p.above_od hx (i := 6) (by decide)
  have dpq : sarea D P Q < 0 := by rw [sarea_swap₁₂]; exact neg_neg_of_pos p.qInDCP.2.2

  have negativeHFZ : sarea H F Z < 0 := by
    rw [sarea_swap₁₂]; exact neg_neg_of_pos p.zCell.2.2.2
  have lowerSigns := lower_extra_signs p.anchors p.yCell
  simp only [initialC1, AllHold, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  exact ⟨
    Bracket.fact_intro (0, 1, 2) false (anchors.ohc),
    Bracket.fact_intro (0, 1, 3) false (anchors.ohd),
    Bracket.fact_intro (0, 1, 4) false (anchors.ohf),
    Bracket.fact_intro (0, 2, 3) true (anchors.ocd),
    Bracket.fact_intro (0, 2, 4) true (anchors.ocf),
    Bracket.fact_intro (0, 3, 4) true (anchors.odf),
    Bracket.fact_intro (1, 2, 3) true (anchors.hcd),
    Bracket.fact_intro (1, 2, 4) true (anchors.hcf),
    Bracket.fact_intro (1, 3, 4) true (anchors.hdf),
    Bracket.fact_intro (2, 3, 4) true (anchors.cdf),
    Bracket.fact_intro (0, 7, 8) true (p.qInDOP.2.1),
    Bracket.fact_intro (0, 7, 9) true (po.1),
    Bracket.fact_intro (0, 8, 9) true (qo.1),
    Bracket.fact_intro (2, 7, 8) true (p.qInDCP.2.1),
    Bracket.fact_intro (3, 7, 8) false (dpq),
    Bracket.fact_intro (3, 7, 9) false (po.2.2.2.1),
    Bracket.fact_intro (3, 8, 9) false (qo.2.2.2.1),
    Bracket.fact_intro (4, 7, 9) false (po.2.2.2.2),
    Bracket.fact_intro (4, 8, 9) false (qo.2.2.2.2),
    Bracket.fact_intro (0, 3, 5) true (odY),
    Bracket.fact_intro (0, 3, 6) true (odZ),
    Bracket.fact_intro (0, 5, 9) true (p.below_or hx (by decide) mhY),
    Bracket.fact_intro (0, 6, 9) true (p.below_or hx (by decide) mhZ),
    Bracket.fact_intro (0, 1, 5) false ((p.ohoc (i := 5) (by decide)).1),
    Bracket.fact_intro (0, 2, 5) true ((p.ohoc (i := 5) (by decide)).2),
    Bracket.fact_intro (1, 2, 5) false (lowerSigns.1),
    Bracket.fact_intro (1, 3, 5) false (lowerSigns.2.2.2.2.1),
    Bracket.fact_intro (1, 4, 5) false (lowerSigns.2.1),
    Bracket.fact_intro (2, 3, 5) true (lowerSigns.2.2.1),
    Bracket.fact_intro (2, 4, 5) true (lowerSigns.2.2.2.2.2),
    Bracket.fact_intro (3, 4, 5) true (lowerSigns.2.2.2.1),
    Bracket.fact_intro (0, 1, 6) false ((p.ohoc (i := 6) (by decide)).1),
    Bracket.fact_intro (0, 2, 6) true ((p.ohoc (i := 6) (by decide)).2),
    Bracket.fact_intro (1, 2, 6) true (p.zCell.1),
    Bracket.fact_intro (1, 4, 6) false (negativeHFZ),
    Bracket.fact_intro (2, 3, 6) true (p.zCell.2.1),
    Bracket.fact_intro (3, 4, 6) true (p.zCell.2.2.1),
    Bracket.fact_intro (0, 1, 7) false ((p.ohoc (i := 7) (by decide)).1),
    Bracket.fact_intro (0, 2, 7) true ((p.ohoc (i := 7) (by decide)).2),
    Bracket.fact_intro (1, 2, 7) true (rsP.hc),
    Bracket.fact_intro (1, 4, 7) false (rsP.hf),
    Bracket.fact_intro (2, 3, 7) false (rsP.cd),
    Bracket.fact_intro (3, 4, 7) true (rsP.df),
    Bracket.fact_intro (0, 3, 7) false (rsP.od),
    Bracket.fact_intro (0, 4, 7) false (rsP.of_),
    Bracket.fact_intro (1, 3, 7) false (rsP.hd),
    Bracket.fact_intro (2, 4, 7) false (rsP.cf),
    Bracket.fact_intro (0, 1, 8) false ((p.ohoc (i := 8) (by decide)).1),
    Bracket.fact_intro (0, 2, 8) true ((p.ohoc (i := 8) (by decide)).2),
    Bracket.fact_intro (1, 2, 8) true (rsQ.hc),
    Bracket.fact_intro (1, 4, 8) false (rsQ.hf),
    Bracket.fact_intro (2, 3, 8) false (rsQ.cd),
    Bracket.fact_intro (3, 4, 8) true (rsQ.df),
    Bracket.fact_intro (0, 3, 8) false (rsQ.od),
    Bracket.fact_intro (0, 4, 8) false (rsQ.of_),
    Bracket.fact_intro (1, 3, 8) false (rsQ.hd),
    Bracket.fact_intro (2, 4, 8) false (rsQ.cf),
    Bracket.fact_intro (0, 1, 9) false ((p.ohoc (i := 9) (by decide)).1),
    Bracket.fact_intro (0, 2, 9) true ((p.ohoc (i := 9) (by decide)).2),
    Bracket.fact_intro (1, 2, 9) true (lsR.hc),
    Bracket.fact_intro (1, 4, 9) true (lsR.hf),
    Bracket.fact_intro (2, 3, 9) true (lsR.cd),
    Bracket.fact_intro (3, 4, 9) true (lsR.df),
    Bracket.fact_intro (0, 3, 9) true (lsR.od),
    Bracket.fact_intro (0, 4, 9) true (lsR.of_),
    Bracket.fact_intro (1, 3, 9) true (lsR.hd),
    Bracket.fact_intro (2, 4, 9) true (lsR.cf),
    Bracket.fact_intro (2, 5, 7) false (p.cv_right_sign (i := 5) (j := 7) (by decide) (by decide) (by decide) p.pCell mhY),
    Bracket.fact_intro (3, 5, 7) true (p.dv_right_sign (i := 5) (j := 7) (by decide) (by decide) (by decide) odY p.pCell),
    Bracket.fact_intro (2, 5, 8) false (p.cv_right_sign (i := 5) (j := 8) (by decide) (by decide) (by decide) p.qCell mhY),
    Bracket.fact_intro (3, 5, 8) true (p.dv_right_sign (i := 5) (j := 8) (by decide) (by decide) (by decide) odY p.qCell),
    Bracket.fact_intro (1, 5, 9) true (p.hvr_sign (i := 5) (by decide) mhY),
    Bracket.fact_intro (2, 6, 7) false (p.cv_right_sign (i := 6) (j := 7) (by decide) (by decide) (by decide) p.pCell mhZ),
    Bracket.fact_intro (3, 6, 7) true (p.dv_right_sign (i := 6) (j := 7) (by decide) (by decide) (by decide) odZ p.pCell),
    Bracket.fact_intro (2, 6, 8) false (p.cv_right_sign (i := 6) (j := 8) (by decide) (by decide) (by decide) p.qCell mhZ),
    Bracket.fact_intro (3, 6, 8) true (p.dv_right_sign (i := 6) (j := 8) (by decide) (by decide) (by decide) odZ p.qCell),
    Bracket.fact_intro (1, 6, 9) true (p.hvr_sign (i := 6) (by decide) mhZ),
    Bracket.fact_intro (1, 5, 6) true ((p.lower_separation hx p.zCell.1).1),
    Bracket.fact_intro (2, 5, 6) false ((p.lower_separation hx p.zCell.1).2),
    Bracket.fact_intro (1, 5, 7) true ((p.lower_separation hx rsP.hc).1),
    Bracket.fact_intro (1, 5, 8) true ((p.lower_separation hx rsQ.hc).1),
    Bracket.fact_intro (2, 5, 9) false ((p.lower_separation hx lsR.hc).2),
    Bracket.fact_intro (5, 7, 9) true (p.lower_cross_sign (i := 7) (by decide) p.pCell),
    Bracket.fact_intro (5, 8, 9) true (p.lower_cross_sign (i := 8) (by decide) p.qCell),
    Bracket.fact_intro (1, 7, 8) sg hAngular⟩

/-- Case 0 in the order of increasing angle from the corner. -/
theorem ordered_central_excluded (p : Placement false x) (hAngular : 0 < sarea O Y Z) : False :=
  C0_impossible p (initialC0_holds p p.box_and_affine.1 hAngular)

/-- Case 1 with its two possible signs of `HPQ`. -/
theorem lower_central_excluded (p : Placement true x) : False := by
  have hx := p.box_and_affine.1
  rcases lt_or_gt_of_ne (p.nonzero (a := 1) (b := 7) (c := 8) (by decide) (by decide) (by decide)) with h | h
  · exact C1m_impossible p (initialC1_holds p hx false h)
  · exact C1p_impossible p (initialC1_holds p hx true h)

end

end Heilbronn.Ten.OneCorner.SidePairOppositeCentral
