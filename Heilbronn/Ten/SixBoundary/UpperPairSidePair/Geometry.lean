module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Box
import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Geometry
import Heilbronn.Ten.Hulls.EndpointCapacity

/-! Strict initial determinant signs for the upper pair and right cap. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperPairSidePair

open TwoLowerCaps (Cap)
local notation "s" => (93/1000 : ℝ)
local notation "α" => (1037/10000 : ℝ)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}

theorem Placement.above_diagonal (p : Placement a h b c e f X) (i : Fin 4) :
    0 < sarea (0,h) (c,0) (X i) := by
  fin_cases i
  · exact p.upperP.1
  · exact p.upperQ.1
  · exact (show Cap.right.Outside h c e f (X 2) from p.outerR).above p.anchors (p.square 2)
  · exact (show Cap.right.Outside h c e f (X 3) from p.rightS).above p.anchors (p.square 3)

theorem Placement.bottom_signs (p : Placement a h b c e f X) (i : Fin 4) :
    0 < sarea (0,a) (b,0) (X i) ∧ 0 < sarea (0,a) (c,0) (X i) ∧
    sarea (0,a) (0,h) (X i) < 0 ∧ 0 < sarea (b,0) (c,0) (X i) ∧
    sarea (b,0) (0,h) (X i) < 0 ∧ sarea (c,0) (0,h) (X i) < 0 := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,_,_,_,_⟩ := p.anchors
  obtain ⟨hx,hy⟩ := free_span_clearance_closed p.anchors p.clearance i (p.square i)
  have hp := p.above_diagonal i
  have hAB := anchor_free_area_ge p.clearance 0 2 (by decide) (by decide) (by decide) i
  have hx₀ : 0 < (X i).1 := (by norm_num : (0:ℝ)<476439/4193000).trans_le (p.abscissa_floor i)
  have hy₀ : 0 < (X i).2 := (by norm_num : (0:ℝ)<930/5123).trans_le (p.ordinate_floor i)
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

theorem Placement.upper_in_HCE (p : Placement a h b c e f X)
    (i : Fin 4) (hi : InCell a h b c e f (X i) .upper) :
    InTriangle (X i) (0,h) (c,0) (1,e) := by
  have hn := p.area_ne 1 4 (freeIndex i) (by decide)
    (freeIndex_ne_anchor _ (by decide)).symm (freeIndex_ne_anchor _ (by decide)).symm
  rw [sixConfig_freeIndex] at hn
  change sarea (0,h) (1,e) (X i) ≠ 0 at hn
  rcases lt_or_gt_of_ne hn with hn | hp
  · exact ⟨hi.1,hi.2.1,by rw [sarea_swap₁₂]; exact neg_pos.mpr hn⟩
  · exfalso
    have ht : InTriangle (sixConfig a h b c e f X (freeIndex i))
        (sixConfig a h b c e f X 1) (sixConfig a h b c e f X 4) (sixConfig a h b c e f X 5) := by
      rw [sixConfig_freeIndex]
      exact ⟨hp,hi.2.2.1,hi.2.2.2⟩
    have hu := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance 1 4 5 (freeIndex i)
      (by rw [← List.nodup_ofFn]; simp [List.ofFn_succ,
        Ne.symm (freeIndex_ne_anchor (j := 1) i (by decide)),
        Ne.symm (freeIndex_ne_anchor (j := 4) i (by decide)),
        Ne.symm (freeIndex_ne_anchor (j := 5) i (by decide))]) ht
    change 3*s ≤ sarea (0,h) (1,e) (f,1) at hu
    obtain ⟨_,_,_,_,_,hc,_,heh,_,hfc⟩ := p.anchors
    unfold sarea at hu
    nlinarith only [hu,p.e_floor,mul_nonneg (sub_nonneg.mpr (hfc.trans hc.le)) (sub_nonneg.mpr heh)]

/-- The upper occupant lies outside the endpoint triangle of the right support. -/
theorem Placement.upper_BE_pos (p : Placement a h b c e f X)
    (i : Fin 4) (hi : InCell a h b c e f (X i) .upper) :
    0 < sarea (b,0) (1,e) (X i) := by
  have hn := p.area_ne 2 4 (freeIndex i) (by decide)
    (freeIndex_ne_anchor _ (by decide)).symm (freeIndex_ne_anchor _ (by decide)).symm
  rw [sixConfig_freeIndex] at hn
  change sarea (b,0) (1,e) (X i) ≠ 0 at hn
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
  have hR := hm (p.square 2) (UpperSidePairTop.right_diagonal_signs p.anchors (p.square 2) p.outerR).2.2.1
  have hS := hm (p.square 3) (UpperSidePairTop.right_diagonal_signs p.anchors (p.square 3) p.rightS).2.2.1
  have hP := hm (p.square i) hp
  have ha' : sarea (1,e) (b,0) (1,0) ≤ (1-s)^2 := by
    unfold sarea
    have hl := (lower_contacts_gt p.anchors p.clearance).2
    nlinarith only [mul_le_mul p.right_ceiling (sub_le_sub_left hl.le 1)
      (sub_nonneg.mpr hb.le) (by norm_num : (0:ℝ)≤907/1000)]
  have hce : 0 < sarea (c,0) (1,e) (X i) := hi.2.1
  have he₂ : i ≠ 2 := by
    rintro rfl
    exact (not_lt_of_gt hce) p.outerR
  have he₃ : i ≠ 3 := by
    rintro rfl
    exact (not_lt_of_gt hce) p.rightS
  have hmin : 93/2000 ≤ minTriangleArea ![(1,e),(b,0),(c,0),X i,X 2,X 3] := by
    apply min_sub p.clearance _ ![4,2,3,freeIndex i,8,9] (by decide)
    · fin_cases i <;> first | decide | contradiction
    · intro j
      fin_cases j <;> first | rfl | exact (sixConfig_freeIndex _ _ _ _ _ _ _ _).symm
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

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
