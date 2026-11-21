module

public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.CapBounds
public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.Separation
import Heilbronn.Ten.OneCorner.TopPair.Geometry

/-! The two points in the same top cap have a separating line. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open Normalization TwoLowerSide
open OneCorner.ThreeLowerTwoTop (AnchorBox CapClearance sideA sideU cap_pair_separates)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "s" => (93/1000 : ℝ)
local notation "V" => sixConfig a h b c e f X

/-- The same scalar cap-pair separation used for the one-corner family
applies to two exterior top points above the six-contact diagonal. -/
theorem Placement.separates (p : Placement a h b c e f X .topTop) :
    sarea (1,e) (X 2) (X 3) * sarea (f,1) (X 2) (X 3) < 0 := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := p.lower.anchors
  have he := ha.trans_le hae
  have hf := hb.trans_le hbf
  obtain ⟨_,_,_,_,_,_,_,_,_,hAFH,hBCE,_,_,_,_,_,_,_,_,_⟩ :=
    Nine.SixBoundaryHull.anchor_triples p.lower.anchors
  have hhf : s ≤ h*f := by
    have ht := p.lower.area_ge 0 5 1 (by decide) (by decide) (by decide) hAFH
    change s ≤ sarea (0,a) (f,1) (0,h) at ht
    unfold sarea at ht
    nlinarith only [ht,mul_nonneg ha.le hf.le]
  have hce : s ≤ c*e := by
    have ht := p.lower.area_ge 2 3 4 (by decide) (by decide) (by decide) hBCE
    change s ≤ sarea (b,0) (c,0) (1,e) at ht
    unfold sarea at ht
    nlinarith only [ht,mul_nonneg hb.le he.le]
  have hfloor := lower_pair_area p.lower.anchors p.lower.clearance
    (by decide) p.lower.lowerP p.lower.lowerQ
  have hb : AnchorBox h c e f :=
    ⟨he,hf,heh,hfc,hh.le,hc.le,by linarith only [hfloor],hhf,hce⟩
  have hA : 0 < sideA c e f := add_pos_of_pos_of_nonneg (sub_pos.mpr hc)
    (mul_nonneg he.le (sub_nonneg.mpr hfc))
  have hU : 0 < sideU h e f := add_pos_of_pos_of_nonneg (sub_pos.mpr hh)
    (mul_nonneg hf.le (sub_nonneg.mpr heh))
  have make (i : Fin 4) (hi : Cap.top.Outside h c e f (X i)) :
      CapClearance h c e f (X i) := by
    obtain ⟨_,_,hc',hf',_,_,_⟩ := SidePairCases.top_signs p.lower.anchors (p.lower.square i) hi
    have hHF := anchor_free_area_ge p.lower.clearance 1 5 (by decide) (by decide) (by decide) i
    have hCE := anchor_free_area_ge p.lower.clearance 3 4 (by decide) (by decide) (by decide) i
    have hEF := anchor_free_area_ge p.lower.clearance 4 5 (by decide) (by decide) (by decide) i
    change s ≤ |sarea (0,h) (f,1) (X i)| at hHF
    change s ≤ |sarea (c,0) (1,e) (X i)| at hCE
    change s ≤ |sarea (1,e) (f,1) (X i)| at hEF
    rw [abs_of_pos hc'] at hCE
    rw [abs_of_neg hi] at hEF
    rw [sarea_swap₁₂,abs_neg,abs_of_pos hf'] at hHF
    refine ⟨?_,hCE,hEF⟩
    rw [sarea_swap₁₂,neg_neg]
    exact hHF
  exact cap_pair_separates hb hA hU (make 2 p.capR) (make 3 p.capS)
    (p.lower.area_abs 4 8 9 (by decide) (by decide) (by decide))
    (p.lower.area_abs 5 8 9 (by decide) (by decide) (by decide))

theorem Placement.top_pair_area (p : Placement a h b c e f X .topTop) :
    3*s ≤ (1-e)*(1-f) := by
  obtain ⟨ha,_,hh,hb,_,hc,hae,heh,hbf,hfc⟩ := p.lower.anchors
  have ha' : C1Anchors h c e f := ⟨ha.trans_le hae,heh,hh,hb.trans_le hbf,hfc,hc⟩
  have hmin : 93/2000 ≤ minTriangleArea ![(1,e),(f,1),X 2,X 3] :=
    min_sub p.lower.clearance _ ![4,5,8,9] (by decide) (by decide)
      (fun i => by fin_cases i <;> rfl)
  exact (OneCorner.TopPair.top_pair_geometry ha' (p.lower.square 2) (p.lower.square 3)
    p.capR p.capS hmin).1

/-- Order the two top labels by the orientation at the left contact H. -/
theorem Placement.orient_top (p : Placement a h b c e f X .topTop) :
    ∃ Y : Fin 4 → Point, Placement a h b c e f Y .topTop ∧
      Y 0 = X 0 ∧ Y 1 = X 1 ∧ sarea (0,h) (Y 2) (Y 3) < 0 := by
  rcases lt_or_gt_of_ne (p.lower.area_ne 1 8 9 (by decide) (by decide) (by decide)) with hn | hp
  · exact ⟨X,p,rfl,rfl,hn⟩
  · refine ⟨_,p.swapUpper,rfl,rfl,?_⟩
    change sarea (0,h) (X 3) (X 2) < 0
    rw [sarea_swap₂₃]
    exact neg_lt_zero.mpr hp

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
