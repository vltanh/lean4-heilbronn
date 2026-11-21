module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.Projection

/-! Doubled area ceilings for the eight consecutive four-vertex caps. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps

open EightBoundary
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.QuadrilateralHull (quadArea)

private theorem turn_bounds {a b c d e f g h : ℝ} (B : BoundaryBounds a b c d e f g h) :
    BoundaryBounds (1-c) d e (1-f) (1-g) h a (1-b) := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hg,hgf,hf⟩ := B.anchors
  have T := B.ears
  apply boundaryBounds_of_ears
  · refine ⟨?_,?_,?_,hd,hde,he,?_,?_,?_,ha,hah,hh⟩ <;> linarith only [ha,hb,hbc,hc,hg,hgf,hf]
  · constructor <;>
      linarith only [show boundaryThreshold ≤ d*(c-b) from T.t3,
        show boundaryThreshold ≤ (1-c)*(e-d) from T.t4,
        show boundaryThreshold ≤ (1-f)*(e-d) from T.t5,
        show boundaryThreshold ≤ (1-e)*(f-g) from T.t6,
        show boundaryThreshold ≤ (1-h)*(f-g) from T.t7,
        show boundaryThreshold ≤ g*(h-a) from T.t8,
        show boundaryThreshold ≤ b*(h-a) from T.t1,
        show boundaryThreshold ≤ a*(c-b) from T.t2]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "R" => X 2
local notation "S" => X 3
local notation "V" => octagonXY a h b c e f R S

theorem Placement.cap_area (p : Placement a h b c e f X) (i : Fin 8) :
    2*quadArea (V i) (V (i+1)) (V (i+2)) (V (i+3)) < 787/1000 := by
  have B := p.projected_bounds
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := p.anchors
  obtain ⟨hr,hw,hwe⟩ := p.right_orders
  obtain ⟨hj,hjf,hk⟩ := p.left_orders
  have hR := (p.square 2).2.1
  have hS := (p.square 3).2.2.2
  have he := ha.trans_le hae
  have hf := hb.trans_le hbf
  have hb₀ := (B.offsets b (by simp [cornerOffsets])).1
  have ha₀ := (B.offsets a (by simp [cornerOffsets])).1
  have hce := (B.offsets (1-c) (by simp [cornerOffsets])).1
  have hhe := (B.offsets (1-h) (by simp [cornerOffsets])).1
  have he₀ := (B.offsets (1-e) (by simp [cornerOffsets])).1
  have hf₀ := (B.offsets (1-f) (by simp [cornerOffsets])).1
  have hw₀ := (B.offsets R.2 (by simp [cornerOffsets])).1
  have hj₀ := (B.offsets S.1 (by simp [cornerOffsets])).1
  have prod {x y : ℝ} (hx : x ≤ 22/25) (hy : y ≤ 22/25) (hy₀ : 0 ≤ y) :
      x*y ≤ 484/625 := by
    have h₀ := mul_le_mul hx hy hy₀ (by norm_num : (0:ℝ) ≤ 22/25)
    linarith only [h₀]
  have C₀ := same_side_cap_area_lt (turn_bounds B)
  have C₂ := same_side_cap_area_lt (turn_bounds (turn_bounds B))
  have C₄ := same_side_cap_area_lt (turn_bounds (turn_bounds (turn_bounds B)))
  have C₆ := same_side_cap_area_lt B
  unfold quadArea sarea boundaryThreshold at C₀ C₂ C₄ C₆
  fin_cases i
  all_goals norm_num [octagonXY,Nine.SixBoundary.ptA,Nine.SixBoundary.ptB,Nine.SixBoundary.ptC,
    Nine.SixBoundary.ptD,Nine.SixBoundary.ptF,Nine.SixBoundary.ptH,quadArea,sarea]
  · nlinarith only [C₀,mul_nonneg ha.le (sub_nonneg.mpr hR)]
  · have h := prod (x := 1-b) (y := e) (by linarith only [hb₀]) (by linarith only [he₀]) he.le
    nlinarith only [h,mul_nonneg he.le (sub_nonneg.mpr hR),
      mul_nonneg (sub_nonneg.mpr hc.le) hw.le]
  · nlinarith only [C₂,mul_nonneg he.le (sub_nonneg.mpr hR)]
  · have h := prod (x := 1-R.2) (y := 1-S.1) (by linarith only [hw₀]) (by linarith only [hj₀])
      (sub_nonneg.mpr (p.square 3).2.1)
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr (hfc.trans hr.le)) (sub_nonneg.mpr (heh.trans hk.le))]
  · nlinarith only [C₄,mul_nonneg hf.le (sub_nonneg.mpr hS)]
  · have h := prod (x := 1-a) (y := f) (by linarith only [ha₀]) (by linarith only [hf₀]) hf.le
    nlinarith only [h,mul_nonneg hf.le (sub_nonneg.mpr hS),
      mul_nonneg (sub_nonneg.mpr hh.le) hj.le]
  · nlinarith only [C₆,mul_nonneg hb.le (sub_nonneg.mpr hS)]
  · have h := prod (x := h) (y := c) (by linarith only [hhe]) (by linarith only [hce]) (hb.trans hbc).le
    nlinarith only [h,mul_nonneg ha.le hb.le]

end Heilbronn.Ten.SixBoundary.OppositeCaps
