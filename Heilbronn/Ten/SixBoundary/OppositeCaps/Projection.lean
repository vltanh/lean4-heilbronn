module

public import Heilbronn.Ten.SixBoundary.SidePairCases.CapBounds
public import Heilbronn.Ten.EightBoundary.TriangleCaps
public import Heilbronn.Ten.EightBoundary.LineCaps
public import Heilbronn.Nine.SixBoundary.TwoSideUpper

/-! The projected boundary octagon for the two occupied side caps. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps

open EightBoundary
open Nine.SixBoundaryTwoSideUpper (Oct octagonXY)
open Nine.SixBoundary (InPolygon)
open Nine.QuadrilateralHull (quadArea)

structure Placement (a h b c e f : ℝ) (X : Fin 4 → Point) : Prop where
  anchors : NAnchors a h b c e f
  square : ∀ i, X i ∈ unitSquare
  clearance : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X)
  rightR : sarea (c,0) (1,e) (X 2) < 0
  leftS : sarea (f,1) (0,h) (X 3) < 0

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "R" => X 2
local notation "S" => X 3
local notation "s" => (93/1000 : ℝ)
local notation "V" => sixConfig a h b c e f X

theorem Placement.right_orders (p : Placement a h b c e f X) :
    c < R.1 ∧ 0 < R.2 ∧ R.2 < e := by
  have ha := (free_coordinates_ge_closed p.anchors p.clearance 2 (p.square 2)).2
  obtain ⟨hr,hw,_,_,_,_,_⟩ := SidePairCases.right_signs p.anchors (p.square 2) p.rightR
  exact ⟨hr,(by norm_num : (0:ℝ) < 930/8963).trans_le ha,hw⟩

theorem Placement.left_orders (p : Placement a h b c e f X) :
    0 < S.1 ∧ S.1 < f ∧ h < S.2 := by
  have ha := (free_coordinates_ge_closed p.anchors p.clearance 3 (p.square 3)).1
  obtain ⟨hj,hk,_,_,_,_,_⟩ := SidePairCases.left_signs p.anchors (p.square 3) p.leftS
  exact ⟨(by norm_num : (0:ℝ) < 930/8963).trans_le ha,hj,hk⟩

/-- The actual octagon uses exactly the same cyclic convexity as the
two-side placement in the nine-point proof. -/
theorem Placement.octagon (p : Placement a h b c e f X) :
    Oct a h b c e f R.1 R.2 S.1 S.2 := by
  obtain ⟨hr,hw,hwe⟩ := p.right_orders
  obtain ⟨hj,hjf,hk⟩ := p.left_orders
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := p.anchors
  refine ⟨ha,sub_pos.mpr hah,sub_pos.mpr hh,hb,sub_pos.mpr hbc,sub_pos.mpr hc,
    sub_nonneg.mpr hae,sub_nonneg.mpr heh,sub_nonneg.mpr hbf,sub_nonneg.mpr hfc,
    sub_pos.mpr hr,sub_nonneg.mpr (p.square 2).2.1,hw,sub_pos.mpr hwe,
    hj,sub_pos.mpr hjf,sub_pos.mpr hk,sub_nonneg.mpr (p.square 3).2.2.2,?_,?_⟩
  · have hR := p.rightR
    unfold sarea at hR
    nlinarith only [hR]
  · have hS := p.leftS
    unfold sarea at hS
    nlinarith only [hS]

theorem Placement.convex (p : Placement a h b c e f X) :
    IsConvexPolygon (octagonXY a h b c e f R S) := by
  simpa only [Prod.eta] using p.octagon.convex

theorem Placement.upper_in_octagon (p : Placement a h b c e f X) (i : Fin 4)
    (hi : InCell a h b c e f (X i) .upper) : InPolygon (octagonXY a h b c e f R S) (X i) := by
  simpa only [Prod.eta] using p.octagon.inPolygon hi

/-- Projecting the side points to their adjacent square sides preserves all
eight consecutive ear clearances. -/
theorem Placement.projected_budgets (p : Placement a h b c e f X) :
    EightAnchors a b c R.2 e f S.1 h ∧ EarBudgets a b c R.2 e f S.1 h := by
  obtain ⟨hr,hw,hwe⟩ := p.right_orders
  obtain ⟨hj,hjf,hk⟩ := p.left_orders
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := p.anchors
  have he := ha.trans_le hae
  have hf := hb.trans_le hbf
  obtain ⟨hAB,hAH⟩ := lower_ear_bounds p.anchors p.clearance
  have hspanR := (free_span_clearance_closed p.anchors p.clearance 2 (p.square 2)).2
  have hspanS := (free_span_clearance_closed p.anchors p.clearance 3 (p.square 3)).1
  have hCE := anchor_free_area_ge p.clearance 3 4 (by decide) (by decide) (by decide) 2
  have hFH := anchor_free_area_ge p.clearance 5 1 (by decide) (by decide) (by decide) 3
  change s ≤ |sarea (c,0) (1,e) R| at hCE
  change s ≤ |sarea (f,1) (0,h) S| at hFH
  rw [abs_of_neg p.rightR] at hCE
  rw [abs_of_neg p.leftS] at hFH
  unfold sarea at hCE hFH
  have h₄ : s ≤ (1-c)*(e-R.2) := by
    nlinarith only [hCE,mul_nonneg he.le (sub_nonneg.mpr (p.square 2).2.1)]
  have h₇ : s ≤ (1-h)*(f-S.1) := by
    nlinarith only [hFH,mul_nonneg hf.le (sub_nonneg.mpr (p.square 3).2.2.2)]
  refine ⟨⟨ha,hah,hh,hb,hbc,hc,hw,hwe,heh.trans_lt hh,hj,hjf,hfc.trans_lt hc⟩,
    ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals change s ≤ _
  · exact hAH
  · exact hAB
  · simpa only [mul_comm] using hspanR
  · exact h₄
  · exact h₄.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hfc 1) (sub_pos.mpr hwe).le)
  · exact h₇.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left heh 1) (sub_pos.mpr hjf).le)
  · exact h₇
  · simpa only [mul_comm] using hspanS

theorem Placement.projected_bounds (p : Placement a h b c e f X) :
    BoundaryBounds a b c R.2 e f S.1 h :=
  boundaryBounds_of_ears p.projected_budgets.1 p.projected_budgets.2

/-- Moving the side points to their projections only increases these long triangle areas. -/
theorem Placement.long_triangle_caps (p : Placement a h b c e f X) :
    sarea (0,a) (1,e) (f,1) < 69/100 ∧ sarea (b,0) (1,e) (f,1) < 69/100 ∧
      sarea (0,a) (b,0) (1,e) < 69/100 ∧ sarea (0,a) (b,0) (f,1) < 69/100 ∧
      sarea (c,0) R S < 69/100 ∧ sarea (c,0) S (0,h) < 69/100 ∧
      sarea (c,0) R (0,h) < 69/100 ∧ sarea R S (0,h) < 69/100 := by
  have T := p.projected_budgets.2
  have ha := sarea_AEF_lt_of_six_ears p.projected_budgets.1 T.t1 T.t2 T.t3 T.t4 T.t7 T.t8
  obtain ⟨hc,hR,habe,hbef,hS,hRS,habf⟩ :=
    sarea_symmetry_caps_of_ears p.projected_budgets.1 p.projected_budgets.2
  obtain ⟨hr,hw,hwe⟩ := p.right_orders
  obtain ⟨hj,hjf,hk⟩ := p.left_orders
  obtain ⟨haa,hah,hh,hb,hbc,hc₁,_,_,_,_⟩ := p.anchors
  refine ⟨ha,hbef,habe,habf,?_,?_,?_,?_⟩
  all_goals unfold sarea at *
  · nlinarith only [hRS,mul_nonneg (p.square 3).2.2.1 (sub_nonneg.mpr (p.square 2).2.1),
      mul_nonneg (sub_pos.mpr hc₁).le (sub_nonneg.mpr (p.square 3).2.2.2)]
  · nlinarith only [hS,mul_nonneg (hb.trans hbc).le (sub_nonneg.mpr (p.square 3).2.2.2)]
  · nlinarith only [hc,mul_nonneg (haa.trans hah).le (sub_nonneg.mpr (p.square 2).2.1)]
  · nlinarith only [hR,mul_nonneg (sub_pos.mpr hk).le (sub_nonneg.mpr (p.square 2).2.1),
      (p.square 3).2.2.2]

end Heilbronn.Ten.SixBoundary.OppositeCaps
