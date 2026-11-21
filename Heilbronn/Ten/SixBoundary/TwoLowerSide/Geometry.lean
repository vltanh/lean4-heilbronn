module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Setting
public import Heilbronn.Nine.SixBoundary.Hull

/-! The initial signs and cap factors of the two-lower side-cap proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Normalization
open Nine.SixBoundary (transpose InHexagon)
open Nine.QuadrilateralHull (quadArea InQuad)

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point} {u : Side}

local notation "V" => sixConfig a h b c e f X

/-- Positive actual determinants retain their doubled clearance. -/
theorem LowerData.area_ge (p : LowerData a h b c e f X) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hp : 0 < sarea (V i) (V j) (V k)) :
    93 / 1000 ≤ sarea (V i) (V j) (V k) := by
  simpa only [abs_of_pos hp] using p.area_abs i j k hij hjk hik

theorem LowerData.area_le (p : LowerData a h b c e f X) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hp : sarea (V i) (V j) (V k) < 0) :
    sarea (V i) (V j) (V k) ≤ -(93 / 1000) := by
  have ht := p.area_abs i j k hij hjk hik
  rw [abs_of_neg hp] at ht
  linarith only [ht]

theorem LowerData.free_pos (p : LowerData a h b c e f X) (i : Fin 4) :
    0 < (X i).1 ∧ 0 < (X i).2 := by
  obtain ⟨hx, hy⟩ := free_coordinates_ge_closed p.anchors p.clearance i (p.square i)
  exact ⟨(by norm_num : (0 : ℝ) < 930/8963).trans_le hx,
    (by norm_num : (0 : ℝ) < 930/8963).trans_le hy⟩

/-- Both lower sides and the corner chord are positive at all free points. -/
theorem LowerData.bottom_signs (p : LowerData a h b c e f X) (i : Fin 4) :
    0 < sarea (0, a) (b, 0) (X i) ∧ 0 < sarea (b, 0) (c, 0) (X i) ∧
      0 < sarea (0, h) (0, a) (X i) := by
  obtain ⟨hx, hy⟩ := free_span_clearance_closed p.anchors p.clearance i (p.square i)
  obtain ⟨ha, hah, hh, hb, hbc, hc, _, _, _, _⟩ := p.anchors
  have hAB := anchor_free_area_ge p.clearance 0 2 (by decide) (by decide) (by decide) i
  refine ⟨SevenBoundary.lowerCorner_pos ha (hah.trans hh) hb (hbc.trans hc)
    (p.square i).1 (p.square i).2.2.1 (by linarith only [hh]) (by linarith only [hc]) hx hy hAB, ?_, ?_⟩
  · unfold sarea
    linarith only [hy]
  · unfold sarea
    linarith only [hx]

/-- A lower point in the triangle HAC lies on the interior side of every
anchor edge. Both normalized lower support cells lie in this triangle. -/
theorem LowerData.lower_in_hex (p : LowerData a h b c e f X) (i : Fin 4)
    (hi : InTriangle (X i) (0, h) (0, a) (c, 0)) : InHexagon a h b c e f (X i) := by
  obtain ⟨hab, hbc, hha⟩ := p.bottom_signs i
  obtain ⟨_, _, _, _, hace, _, _, haef, _, hafh, _, _, _, _, _, _, hcef, hceh, hcfh, hefh⟩ :=
    Nine.SixBoundaryHull.anchor_triples p.anchors
  have prove (j k : Fin 10) (hjk : j ≠ k) (hj : j.val < 6) (hk : k.val < 6)
      (h₁ : 0 ≤ sarea (V j) (V k) (0, h)) (h₂ : 0 ≤ sarea (V j) (V k) (0, a))
      (h₃ : 0 ≤ sarea (V j) (V k) (c, 0)) : 0 < sarea (V j) (V k) (X i) := by
    have hn := QuadrilateralThree.chord_nonneg hi h₁ h₂ h₃
    have hs := anchor_free_area_ge p.clearance j k hjk hj hk i
    rw [abs_of_nonneg hn] at hs
    exact (by norm_num : (0 : ℝ) < 93/1000).trans_le hs
  exact ⟨hab, hbc,
    prove 3 4 (by decide) (by decide) (by decide) hceh.le
      (by change 0 ≤ sarea (c, 0) (1, e) (0, a); rw [sarea_cycle]; exact hace.le)
      (by change 0 ≤ sarea (c, 0) (1, e) (c, 0); rw [sarea_self₁₃]),
    prove 4 5 (by decide) (by decide) (by decide) hefh.le
      (by change 0 ≤ sarea (1, e) (f, 1) (0, a); rw [sarea_cycle]; exact haef.le)
      (by change 0 ≤ sarea (1, e) (f, 1) (c, 0); rw [sarea_cycle]; exact hcef.le),
    prove 5 1 (by decide) (by decide) (by decide)
      (by change 0 ≤ sarea (f, 1) (0, h) (0, h); rw [sarea_self₂₃])
      (by change 0 ≤ sarea (f, 1) (0, h) (0, a); rw [sarea_cycle]; exact hafh.le)
      (by change 0 ≤ sarea (f, 1) (0, h) (c, 0); rw [sarea_cycle]; exact hcfh.le),
    hha⟩

/-- Positive actual determinants retain their doubled clearance. -/
theorem Placement.area_ge (p : Placement a h b c e f X u) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hp : 0 < sarea (V i) (V j) (V k)) :
    93 / 1000 ≤ sarea (V i) (V j) (V k) := by
  simpa only [abs_of_pos hp] using p.area_abs i j k hij hjk hik

theorem Placement.area_le (p : Placement a h b c e f X u) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hp : sarea (V i) (V j) (V k) < 0) :
    sarea (V i) (V j) (V k) ≤ -(93 / 1000) := by
  have ht := p.area_abs i j k hij hjk hik
  rw [abs_of_neg hp] at ht
  linarith only [ht]

theorem Placement.free_pos (p : Placement a h b c e f X u) (i : Fin 4) :
    0 < (X i).1 ∧ 0 < (X i).2 := by
  obtain ⟨hx, hy⟩ := free_coordinates_ge_closed p.anchors p.clearance i (p.square i)
  exact ⟨(by norm_num : (0 : ℝ) < 930/8963).trans_le hx,
    (by norm_num : (0 : ℝ) < 930/8963).trans_le hy⟩

/-- Both lower sides and the corner chord are positive at all free points. -/
theorem Placement.bottom_signs (p : Placement a h b c e f X u) (i : Fin 4) :
    0 < sarea (0, a) (b, 0) (X i) ∧ 0 < sarea (b, 0) (c, 0) (X i) ∧
      0 < sarea (0, h) (0, a) (X i) := by
  obtain ⟨hx, hy⟩ := free_span_clearance_closed p.anchors p.clearance i (p.square i)
  obtain ⟨ha, hah, hh, hb, hbc, hc, _, _, _, _⟩ := p.anchors
  have hAB := anchor_free_area_ge p.clearance 0 2 (by decide) (by decide) (by decide) i
  refine ⟨SevenBoundary.lowerCorner_pos ha (hah.trans hh) hb (hbc.trans hc)
    (p.square i).1 (p.square i).2.2.1 (by linarith only [hh]) (by linarith only [hc]) hx hy hAB, ?_, ?_⟩
  · unfold sarea
    linarith only [hy]
  · unfold sarea
    linarith only [hx]

/-- A lower point in the triangle HAC lies on the interior side of every
anchor edge. Both normalized lower support cells lie in this triangle. -/
theorem Placement.lower_in_hex (p : Placement a h b c e f X u) (i : Fin 4)
    (hi : InTriangle (X i) (0, h) (0, a) (c, 0)) : InHexagon a h b c e f (X i) := by
  obtain ⟨hab, hbc, hha⟩ := p.bottom_signs i
  obtain ⟨_, _, _, _, hace, _, _, haef, _, hafh, _, _, _, _, _, _, hcef, hceh, hcfh, hefh⟩ :=
    Nine.SixBoundaryHull.anchor_triples p.anchors
  have prove (j k : Fin 10) (hjk : j ≠ k) (hj : j.val < 6) (hk : k.val < 6)
      (h₁ : 0 ≤ sarea (V j) (V k) (0, h)) (h₂ : 0 ≤ sarea (V j) (V k) (0, a))
      (h₃ : 0 ≤ sarea (V j) (V k) (c, 0)) : 0 < sarea (V j) (V k) (X i) := by
    have hn := QuadrilateralThree.chord_nonneg hi h₁ h₂ h₃
    have hs := anchor_free_area_ge p.clearance j k hjk hj hk i
    rw [abs_of_nonneg hn] at hs
    exact (by norm_num : (0 : ℝ) < 93/1000).trans_le hs
  exact ⟨hab, hbc,
    prove 3 4 (by decide) (by decide) (by decide) hceh.le
      (by change 0 ≤ sarea (c, 0) (1, e) (0, a); rw [sarea_cycle]; exact hace.le)
      (by change 0 ≤ sarea (c, 0) (1, e) (c, 0); rw [sarea_self₁₃]),
    prove 4 5 (by decide) (by decide) (by decide) hefh.le
      (by change 0 ≤ sarea (1, e) (f, 1) (0, a); rw [sarea_cycle]; exact haef.le)
      (by change 0 ≤ sarea (1, e) (f, 1) (c, 0); rw [sarea_cycle]; exact hcef.le),
    prove 5 1 (by decide) (by decide) (by decide)
      (by change 0 ≤ sarea (f, 1) (0, h) (0, h); rw [sarea_self₂₃])
      (by change 0 ≤ sarea (f, 1) (0, h) (0, a); rw [sarea_cycle]; exact hafh.le)
      (by change 0 ≤ sarea (f, 1) (0, h) (c, 0); rw [sarea_cycle]; exact hcfh.le),
    hha⟩

theorem Placement.upper_in_hex (p : Placement a h b c e f X u) :
    InHexagon a h b c e f (X 2) := by
  obtain ⟨hab, hbc, hha⟩ := p.bottom_signs 2
  exact ⟨hab, hbc, p.upperR.2.1, p.upperR.2.2.1, p.upperR.2.2.2, hha⟩

/-- The right-cap signs hold even when the free point lies on the right square edge. -/
theorem Placement.right_signs (p : Placement a h b c e f X .right) :
    0 < sarea (1, e) (f, 1) (X 3) ∧ 0 < sarea (f, 1) (0, h) (X 3) ∧
      sarea (0, h) (1, e) (X 3) < 0 ∧ sarea (c, 0) (f, 1) (X 3) < 0 ∧
      0 < sarea (0, h) (c, 0) (X 3) ∧ c < (X 3).1 ∧ (X 3).2 < e := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, hae, heh, hbf, hfc⟩ := p.anchors
  obtain ⟨_, hy⟩ := p.free_pos 3
  obtain ⟨_, hx1, _, _⟩ := p.square 3
  have he := ha.trans_le hae
  have hf := hb.trans_le hbf
  have he1 := heh.trans_lt hh
  have hf1 := hfc.trans_lt hc
  have hz : sarea (c, 0) (1, e) (X 3) < 0 := p.sideS
  have hxy : (1 - c) * (X 3).2 < e * ((X 3).1 - c) := by simpa [sarea] using hz
  have hx' := sub_pos.mp (pos_of_mul_pos_right ((mul_pos (sub_pos.mpr hc) hy).trans hxy) he.le)
  have hy' : (X 3).2 < e := by
    have hg := hxy.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right hx1 c) he.le)
    exact lt_of_mul_lt_mul_left (by simpa only [mul_comm e (1 - c)] using hg) (sub_nonneg.mpr hc.le)
  refine ⟨?_, ?_, ?_, ?_, ?_, hx', hy'⟩
  all_goals unfold sarea
  · nlinarith only [mul_pos (sub_pos.mpr hf1) (sub_pos.mpr hy'),
      mul_nonneg (sub_nonneg.mpr he1.le) (sub_nonneg.mpr hx1)]
  · nlinarith only [mul_pos hf (sub_pos.mpr (hy'.trans he1)),
      mul_pos (sub_pos.mpr hh) (sub_pos.mpr (hfc.trans_lt hx'))]
  · nlinarith only [hy', mul_nonneg (sub_nonneg.mpr heh) (sub_nonneg.mpr hx1)]
  · nlinarith only [hx', mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfc) hy.le]
  · nlinarith only [mul_pos (hb.trans hbc) hy, mul_pos (ha.trans hah) (sub_pos.mpr hx')]

/-- The left-cap signs are the transposed right-cap signs. -/
theorem Placement.left_signs (p : Placement a h b c e f X .left) :
    0 < sarea (c, 0) (1, e) (X 3) ∧ 0 < sarea (1, e) (f, 1) (X 3) ∧
      0 < sarea (0, h) (1, e) (X 3) ∧ 0 < sarea (c, 0) (f, 1) (X 3) ∧
      0 < sarea (0, h) (c, 0) (X 3) ∧ (X 3).1 < f ∧ h < (X 3).2 := by
  obtain ⟨hef, hfh, hhe, hcf, hhc, hx, hy⟩ := p.transpose.right_signs
  simp only [Function.comp_apply, Nine.SixBoundary.transpose, sarea] at hef hfh hhe hcf hhc hx hy ⊢
  exact ⟨by nlinarith only [hfh], by nlinarith only [hef], by nlinarith only [hcf],
    by nlinarith only [hhe], by nlinarith only [hhc], hy, hx⟩

theorem Placement.cap_above (p : Placement a h b c e f X u) :
    0 < sarea (0, h) (c, 0) (X 3) := by
  cases u
  · exact p.right_signs.2.2.2.2.1
  · exact p.left_signs.2.2.2.2.1

/-- Forget the specific locations of the two points above the diagonal. -/
theorem Placement.lowerData (p : Placement a h b c e f X u) : LowerData a h b c e f X :=
  ⟨p.anchors, p.square, p.clearance, p.lowerP, p.lowerQ, p.upperR.1, p.cap_above⟩

/-- A side cap supplies its four coordinate clearance factors and the
nontriangular endpoint bound. -/
theorem Placement.right_costs (p : Placement a h b c e f X .right) :
    93 / 1000 ≤ (X 3).1 - c ∧ 93 / 1000 ≤ e - (X 3).2 ∧
      93 / 1000 ≤ e * ((X 3).1 - c) ∧ 93 / 1000 ≤ (1 - c) * (e - (X 3).2) ∧
      4 * (93 / 1000) ≤ e * (1 - b) := by
  have hce := p.area_le 3 4 9 (by decide) (by decide) (by decide) p.sideS
  change sarea (c, 0) (1, e) (X 3) ≤ -(93 / 1000) at hce
  obtain ⟨_, _, hh, _, hbc, hc, _, heh, _, _⟩ := p.anchors
  obtain ⟨_, _, _, _, _, hx, hy⟩ := p.right_signs
  have he := (p.anchors.1.trans_le p.anchors.2.2.2.2.2.2.1)
  have hpos := p.free_pos 3
  unfold sarea at hce
  have hpx : 93 / 1000 ≤ e * ((X 3).1 - c) := by
    nlinarith only [hce, mul_nonneg (show 0 ≤ 1 - c by linarith only [hc]) hpos.2.le]
  have hpy : 93 / 1000 ≤ (1 - c) * (e - (X 3).2) := by
    nlinarith only [hce, mul_nonneg he.le (sub_nonneg.mpr (p.square 3).2.1)]
  refine ⟨?_, ?_, hpx, hpy, one_right_area_closed p.anchors p.clearance (p.square 3) p.sideS⟩
  · linarith only [hpx.trans (mul_le_mul_of_nonneg_right (heh.trans hh.le) (sub_nonneg.mpr hx.le))]
  · linarith only [hpy.trans (mul_le_mul_of_nonneg_right
      (sub_le_self 1 (p.anchors.2.2.2.1.trans hbc).le) (sub_nonneg.mpr hy.le))]

theorem Placement.left_costs (p : Placement a h b c e f X .left) :
    93 / 1000 ≤ f - (X 3).1 ∧ 93 / 1000 ≤ (X 3).2 - h ∧
      93 / 1000 ≤ (1 - h) * (f - (X 3).1) ∧ 93 / 1000 ≤ f * ((X 3).2 - h) ∧
      4 * (93 / 1000) ≤ f * (1 - a) := by
  obtain ⟨hx, hy, hpx, hpy, hsup⟩ := p.transpose.right_costs
  exact ⟨hy, hx, hpy, hpx, hsup⟩

/-- Every lower-upper pair lies between the two indicated diagonal rays. -/
theorem Placement.cross_signs (p : Placement a h b c e f X u) (i j : Fin 4)
    (hi : InCell a h b c e f (X i) .lower) (hj : 0 < sarea (0, h) (c, 0) (X j)) :
    0 < sarea (0, h) (X i) (X j) ∧ sarea (c, 0) (X i) (X j) < 0 :=
  lower_upper_cross_signs_closed p.anchors (p.lower_open i hi) (p.square j) hi hj


/-- Every lower-upper pair lies between the two indicated diagonal rays. -/
theorem LowerData.cross_signs (p : LowerData a h b c e f X) (i j : Fin 4)
    (hi : InCell a h b c e f (X i) .lower) (hj : 0 < sarea (0, h) (c, 0) (X j)) :
    0 < sarea (0, h) (X i) (X j) ∧ sarea (c, 0) (X i) (X j) < 0 :=
  lower_upper_cross_signs_closed p.anchors (p.lower_open i hi) (p.square j) hi hj

end

end Heilbronn.Ten.SixBoundary.TwoLowerSide
