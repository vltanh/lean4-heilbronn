module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportLine

/-! The capacity bounds of the left quadrilateral and the upper triangle. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cover SignTrace Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)

variable {F : Frame} {S : RightSupport F} {N : Normal S} {cell : Cell}

def supportQuadArea (F : Frame) : ℝ := sarea F.D F.E F.B + sarea F.D F.B F.H

theorem support_quad_cap (H : CellPlacement N cell) :
    supportQuadArea F ≤ cell.contactCap + cell.bkBound := by
  have h := (contact_bounds H).contact
  have bk := contact_product_bound H
  have lb := mul_nonneg F.left_pos.le F.bottom_pos.le
  unfold supportQuadArea
  rw [de_area,F.db_area]
  change (1-F.l)*F.b+(F.H.1-F.b*(1-F.H.2)) ≤ _
  linarith only [h,bk,lb]

theorem upper_triangle_cap (H : CellPlacement N .lower) : sarea F.D F.G F.C < (933/125)*σ := by
  have p := (contact_gaps H).2.1
  have h := (contact_bounds H).contact
  have b := (contact_bounds H).bottom
  have xy := support_xy N
  have v := mul_le_mul_of_nonneg_right (show F.H.1-F.b ≤ (806/1000 : ℝ) by
    norm_num [Cell.contactCap,Cell.contactRoughCap,Cell.hgcCost] at h
    norm_num [Cell.bFloor] at b
    linarith only [h,b]) (sub_nonneg.mpr xy.2.le)
  have w := mul_nonneg (show 0 ≤ F.H.2 from (F.right_mem 0).2.2.1) (by norm_num : (0:ℝ) ≤ 806/1000)
  norm_num [Cell.bhgCost] at p
  rw [sarea_cycle F.C F.D F.G,F.top_area]
  linarith only [p,v,w]

inductive Capacity
  | leftTwo (u v : ℕ)
  | leftThree (u v w : ℕ)
  | upperTwo (u v : ℕ)

def Capacity.check (cell : Cell) (tb : List SFact) : Capacity → Bool
  | .leftTwo u v => decide (cell = .upper) && quadMetricReady tb (0,1,2,3) (.two u v)
  | .leftThree u v w => decide (cell ≠ .upper) && quadMetricReady tb (0,1,2,3) (.three u v w)
  | .upperTwo u v => decide (cell = .lower) && triangleMetricReady tb (0,4,5) true (.two u v)

theorem capacity_sound (H : CellPlacement N cell) {tb : List SFact} {leaf : Capacity}
    (ht : AllHold (SFact.Holds F.cloud) tb) (hc : leaf.check cell tb = true) : False := by
  have bound := support_quad_cap H
  cases leaf
  · simp only [Capacity.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    have h := quadMetricReady_sound F ht hc.2
    norm_num [InteriorLabels.quadCost] at h
    change (93/125 : ℝ) ≤ supportQuadArea F at h
    obtain rfl := hc.1
    norm_num [Cell.contactCap,Cell.contactRoughCap,Cell.bkBound,Cell.heightFactor,Cell.hgcCost,Cell.omegaFloor] at bound
    linarith only [bound,h]
  · simp only [Capacity.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    have h := quadMetricReady_sound F ht hc.2
    norm_num [InteriorLabels.quadCost] at h
    change (93 / 91 : ℝ) ≤ supportQuadArea F at h
    cases cell
    · norm_num [Cell.contactCap,Cell.contactRoughCap,Cell.bkBound,Cell.heightFactor,Cell.hgcCost,Cell.omegaFloor] at bound
      linarith only [bound,h]
    · norm_num [Cell.contactCap,Cell.contactRoughCap,Cell.bkBound,Cell.heightFactor,Cell.hgcCost,Cell.omegaFloor] at bound
      linarith only [bound,h]
    · exact hc.1 rfl
  · simp only [Capacity.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain rfl := hc.1
    have h := triangleMetricReady_sound F ht hc.2
    norm_num [InteriorLabels.triangleCost,sgArea,Bracket.eval] at h
    have ub := upper_triangle_cap H
    norm_num at ub
    exact ub.not_ge h

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
