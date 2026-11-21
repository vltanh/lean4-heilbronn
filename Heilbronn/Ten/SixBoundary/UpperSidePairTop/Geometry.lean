module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Box
import Heilbronn.Ten.Hulls.EndpointCapacity

/-! Strict initial determinant signs for the upper point and exterior caps. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop

open TwoLowerCaps (Cap)
local notation "s" => (93/1000 : ℝ)
local notation "α" => (1037/10000 : ℝ)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}

theorem Placement.above_diagonal (p : Placement a h b c e f X) (i : Fin 4) :
    0 < sarea (0,h) (c,0) (X i) := by
  fin_cases i
  · exact p.upperP.1
  · exact p.topQ.above p.anchors (p.square 1)
  · exact p.outerR.above p.anchors (p.square 2)
  · exact p.rightS.above p.anchors (p.square 3)

theorem Placement.bottom_signs (p : Placement a h b c e f X) (i : Fin 4) :
    0 < sarea (0,a) (b,0) (X i) ∧ 0 < sarea (0,a) (c,0) (X i) ∧
    sarea (0,a) (0,h) (X i) < 0 ∧ 0 < sarea (b,0) (c,0) (X i) ∧
    sarea (b,0) (0,h) (X i) < 0 ∧ sarea (c,0) (0,h) (X i) < 0 := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,_,_,_,_⟩ := p.anchors
  obtain ⟨hx,hy⟩ := free_span_clearance_closed p.anchors p.clearance i (p.square i)
  have hp := p.above_diagonal i
  have hAB := anchor_free_area_ge p.clearance 0 2 (by decide) (by decide) (by decide) i
  have hx₀ : 0 < (X i).1 := (by norm_num : (0:ℝ)<15159/133000).trans_le (p.abscissa_floor i)
  have hy₀ : 0 < (X i).2 := (by norm_num : (0:ℝ)<30/163).trans_le (p.ordinate_floor i)
  have hh₀ := ha.trans hah
  have hc₀ := hb.trans hbc
  refine ⟨SevenBoundary.lowerCorner_pos ha (hah.trans hh) hb (hbc.trans hc)
    (p.square i).1 (p.square i).2.2.1 (by linarith only [hh]) (by linarith only [hc]) hx hy hAB,
    ?_,?_,?_,?_,?_⟩
  all_goals unfold sarea at hp ⊢
  · rcases le_total (X i).1 c with hx' | hx'
    · nlinarith only [hp,mul_nonneg (sub_pos.mpr hah).le (sub_nonneg.mpr hx')]
    · nlinarith only [mul_pos hc₀ hy₀,mul_nonneg ha.le (sub_nonneg.mpr hx')]
  · nlinarith only [mul_pos (sub_pos.mpr hah) hx₀]
  · nlinarith only [hy]
  · rcases le_total (X i).2 h with hy' | hy'
    · nlinarith only [hp,mul_nonneg (sub_pos.mpr hbc).le (sub_nonneg.mpr hy')]
    · nlinarith only [mul_pos hh₀ hx₀,mul_nonneg hb.le (sub_nonneg.mpr hy')]
  · linarith only [hp]

theorem upper_line_negatives {Y : Point} (hA : NAnchors a h b c e f)
    (hY : Y ∈ unitSquare) (hF : f < Y.1) :
    sarea (0,a) (f,1) Y < 0 ∧ sarea (b,0) (f,1) Y < 0 := by
  obtain ⟨ha,hah,hh,hb,_,_,_,_,hbf,_⟩ := hA
  unfold sarea
  exact ⟨by nlinarith only [mul_pos (sub_pos.mpr (hah.trans hh)) (sub_pos.mpr hF),
      mul_nonneg (hb.trans_le hbf).le (sub_nonneg.mpr hY.2.2.2)],
    by nlinarith only [hF,mul_nonneg (sub_nonneg.mpr hbf) (sub_nonneg.mpr hY.2.2.2)]⟩

theorem right_diagonal_signs {Y : Point} (hA : NAnchors a h b c e f) (hY : Y ∈ unitSquare)
    (hC : Cap.right.Outside h c e f Y) :
    sarea (0,a) (1,e) Y < 0 ∧ sarea (0,a) (f,1) Y < 0 ∧
      sarea (b,0) (1,e) Y < 0 ∧ sarea (b,0) (f,1) Y < 0 := by
  obtain ⟨hx,hy,_,_,_,_,_⟩ := SidePairCases.right_signs hA hY hC
  have h' := upper_line_negatives hA hY (hA.2.2.2.2.2.2.2.2.2.trans_lt hx)
  obtain ⟨ha,_,_,hb,hbc,hc,hae,_,_,_⟩ := hA
  have he := ha.trans_le hae
  have hD : sarea (c,0) (1,e) Y < 0 := hC
  unfold sarea at hD
  have hline : Y.2 < e*Y.1 := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hc.le)
    nlinarith only [hD,mul_nonneg (mul_nonneg he.le (hb.trans hbc).le) (sub_nonneg.mpr hY.2.1)]
  refine ⟨?_,h'.1,?_,h'.2⟩
  · unfold sarea
    nlinarith only [hline,mul_nonneg ha.le (sub_nonneg.mpr hY.2.1)]
  · unfold sarea
    nlinarith only [hD,mul_pos (sub_pos.mpr hbc) (sub_pos.mpr hy)]

theorem Placement.top_diagonal_signs (p : Placement a h b c e f X) :
    0 < sarea (0,a) (1,e) (X 1) ∧ sarea (0,a) (f,1) (X 1) < 0 ∧
      0 < sarea (b,0) (1,e) (X 1) ∧ sarea (b,0) (f,1) (X 1) < 0 := by
  obtain ⟨hx,hy,hce,_,_,_,_⟩ := SidePairCases.top_signs p.anchors (p.square 1) p.topQ
  obtain ⟨haf,hbf⟩ := upper_line_negatives p.anchors (p.square 1) hx
  obtain ⟨_,_,_,_,hbc,_,hae,_,_,_⟩ := p.anchors
  refine ⟨?_,haf,?_,hbf⟩
  · unfold sarea
    nlinarith only [hy,mul_nonneg (sub_nonneg.mpr hae) (sub_nonneg.mpr (p.square 1).2.1)]
  · unfold sarea at hce ⊢
    nlinarith only [hce,mul_pos (sub_pos.mpr hbc) (sub_pos.mpr hy)]

theorem Placement.upper_in_HCE (p : Placement a h b c e f X) :
    InTriangle (X 0) (0,h) (c,0) (1,e) := by
  have hn := p.area_ne 1 4 6 (by decide) (by decide) (by decide)
  change sarea (0,h) (1,e) (X 0) ≠ 0 at hn
  rcases lt_or_gt_of_ne hn with hn | hp
  · exact ⟨p.upperP.1,p.upperP.2.1,by rw [sarea_swap₁₂]; exact neg_pos.mpr hn⟩
  · exfalso
    have hu := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance 1 4 5 6
      (by decide) ⟨hp,p.upperP.2.2.1,p.upperP.2.2.2⟩
    change 3*s ≤ sarea (0,h) (1,e) (f,1) at hu
    obtain ⟨_,_,_,_,_,hc,_,heh,_,hfc⟩ := p.anchors
    unfold sarea at hu
    nlinarith only [hu,p.e_floor,mul_nonneg (sub_nonneg.mpr (hfc.trans hc.le)) (sub_nonneg.mpr heh)]

/-- The upper occupant lies outside the endpoint triangle of the right support. -/
theorem Placement.upper_BEP_pos (p : Placement a h b c e f X) :
    0 < sarea (b,0) (1,e) (X 0) := by
  have hn := p.area_ne 2 4 6 (by decide) (by decide) (by decide)
  change sarea (b,0) (1,e) (X 0) ≠ 0 at hn
  refine (lt_or_gt_of_ne hn).resolve_left ?_
  intro hp
  obtain ⟨ha,_,_,_,hbc,hc,hae,_,_,_⟩ := p.anchors
  have he := ha.trans_le hae
  have hb := hbc.trans hc
  have h₀ : 0 < sarea (1,e) (b,0) (1,0) := by
    unfold sarea
    nlinarith only [mul_pos he (sub_pos.mpr hb)]
  have hm {Y : Point} (hs : Y ∈ unitSquare) (ht : sarea (b,0) (1,e) Y < 0) :
      Y ∈ convexHull ℝ ({(1,e),(b,0),(1,0)} : Set Point) := by
    refine mem_convexHull_of_sarea h₀ ?_ ?_ ?_
    · unfold sarea
      simpa only [sub_zero,zero_mul,sub_zero] using mul_nonneg (sub_nonneg.mpr hb.le) hs.2.2.1
    · unfold sarea
      nlinarith only [mul_nonneg he.le (sub_nonneg.mpr hs.2.1)]
    · rw [sarea_swap₁₂]
      exact (neg_pos.mpr ht).le
  have hC := hm (Y := (c,0)) ⟨(p.anchors.2.2.2.1.trans hbc).le,hc.le,le_rfl,zero_le_one⟩
    (by unfold sarea; nlinarith only [mul_pos he (sub_pos.mpr hbc)])
  have hR := hm (p.square 2) (right_diagonal_signs p.anchors (p.square 2) p.outerR).2.2.1
  have hS := hm (p.square 3) (right_diagonal_signs p.anchors (p.square 3) p.rightS).2.2.1
  have hP := hm (p.square 0) hp
  have ha' : sarea (1,e) (b,0) (1,0) ≤ (1-s)^2 := by
    unfold sarea
    have hl := (lower_contacts_gt p.anchors p.clearance).2
    nlinarith only [mul_le_mul p.right_ceiling (sub_le_sub_left hl.le 1)
      (sub_nonneg.mpr hb.le) (by norm_num : (0:ℝ)≤897/1000)]
  have hmin : 93/2000 ≤ minTriangleArea ![(1,e),(b,0),(c,0),X 0,X 2,X 3] :=
    min_sub p.clearance _ ![4,2,3,6,8,9] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  exact endpoint_six_small h₀ ha' hC hP hR hS hmin

theorem Placement.bottom_pair_sign (p : Placement a h b c e f X) :
    0 < sarea (b,0) (X 2) (X 3) := by
  have hn := p.area_ne 2 8 9 (by decide) (by decide) (by decide)
  change sarea (b,0) (X 2) (X 3) ≠ 0 at hn
  refine (lt_or_gt_of_ne hn).resolve_left ?_
  intro nh
  have hu := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance 2 3 8 9
    (by decide) ⟨(p.bottom_signs 3).2.2.2.1,p.innerS.2.1,
      by change 0 < sarea (X 2) (b,0) (X 3); rw [sarea_swap₁₂]; exact neg_pos.mpr nh⟩
  change 3*s ≤ sarea (b,0) (c,0) (X 2) at hu
  unfold sarea at hu
  linarith only [hu,p.bottom_ear_ceiling]

theorem Placement.top_side_sign (p : Placement a h b c e f X) (i : Fin 4) (hi : i ≠ 1)
    (hc : Cap.right.Outside h c e f (X i)) : 0 < sarea (1,e) (X 1) (X i) := by
  have hne := sarea_ne_zero_of_min_pos ((by norm_num : (0:ℝ)<93/2000).trans_le p.clearance)
    4 (freeIndex 1) (freeIndex i) (freeIndex_ne_anchor _ (by decide)).symm
    (freeIndex_injective.ne hi.symm) (freeIndex_ne_anchor _ (by decide)).symm
  rw [sixConfig_freeIndex,sixConfig_freeIndex] at hne
  obtain ⟨_,hy,_,_,_,_,_⟩ := SidePairCases.right_signs p.anchors (p.square i) hc
  obtain ⟨_,hv,_,_,_,_,_⟩ := SidePairCases.top_signs p.anchors (p.square 1) p.topQ
  refine lt_of_le_of_ne ?_ hne.symm
  unfold sarea
  nlinarith only [mul_nonneg (sub_nonneg.mpr (p.square 1).2.1) (sub_pos.mpr hy).le,
    mul_nonneg (sub_nonneg.mpr (p.square i).2.1) (sub_pos.mpr hv).le]

end Heilbronn.Ten.SixBoundary.UpperSidePairTop
