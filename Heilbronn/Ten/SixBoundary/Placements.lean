module

public import Heilbronn.Ten.SixBoundary.Setting
public import Heilbronn.Ten.SevenBoundary.Placements
public import Heilbronn.Common.Plane

/-!
# The placement partition for six contacts

The incident double-contact sides exclude the lower-left cap. The four
remaining contact chords and the diagonal `HC` determine five disjoint cells.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary

open Normalization
open Nine.SixBoundary (InLowerQuad InUpperQuad transpose)

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point}

/-- A free point has doubled absolute area at least the clearance against
any two distinct anchors. -/
theorem anchor_free_area_ge
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (j k : Fin 10) (hjk : j ≠ k) (hj : j.val < 6) (hk : k.val < 6) (i : Fin 4) :
    93 / 1000 ≤ |sarea (sixConfig a h b c e f X j) (sixConfig a h b c e f X k) (X i)| := by
  have hs := two_le_abs (area_of_le_min hmin j k (freeIndex i) hjk
    (freeIndex_ne_anchor i hk).symm (freeIndex_ne_anchor i hj).symm)
  rw [sixConfig_freeIndex] at hs
  linarith only [hs]

/-- A free point must clear each double-contact side. -/
theorem free_span_clearance_closed (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (i : Fin 4) (hX : X i ∈ unitSquare) :
    93 / 1000 ≤ (h - a) * (X i).1 ∧ 93 / 1000 ≤ (c - b) * (X i).2 := by
  obtain ⟨_, hah, _, _, hbc, _, _, _, _, _⟩ := hA
  have hL := anchor_free_area_ge hmin 1 0 (by decide) (by decide) (by decide) i
  have hJ := anchor_free_area_ge hmin 2 3 (by decide) (by decide) (by decide) i
  change 93 / 1000 ≤ |sarea (0, h) (0, a) (X i)| at hL
  change 93 / 1000 ≤ |sarea (b, 0) (c, 0) (X i)| at hJ
  rw [show sarea (0, h) (0, a) (X i) = (h - a) * (X i).1 by unfold sarea; ring,
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hah.le) hX.1)] at hL
  rw [show sarea (b, 0) (c, 0) (X i) = (c - b) * (X i).2 by unfold sarea; ring,
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hbc.le) hX.2.2.1)] at hJ
  exact ⟨hL, hJ⟩

/-- A free point must clear each double-contact side. -/
theorem free_span_clearance (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (i : Fin 4) (hX : InOpenSquare (X i)) :
    93 / 1000 ≤ (h - a) * (X i).1 ∧ 93 / 1000 ≤ (c - b) * (X i).2 :=
  free_span_clearance_closed hA hmin i ⟨hX.1.le, hX.2.1.le, hX.2.2.1.le, hX.2.2.2.le⟩

/-- The point lies above the lower corner chord `AB`. -/
theorem lowerCorner_pos (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (i : Fin 4) (hX : InOpenSquare (X i)) : 0 < sarea (0, a) (b, 0) (X i) := by
  obtain ⟨hL, hJ⟩ := free_span_clearance hA hmin i hX
  obtain ⟨ha, hah, hh, hb, hbc, hc, _, _, _, _⟩ := hA
  have hAB := anchor_free_area_ge hmin 0 2 (by decide) (by decide) (by decide) i
  exact SevenBoundary.lowerCorner_pos ha (hah.trans hh) hb (hbc.trans hc)
    hX.1.le hX.2.2.1.le (by linarith) (by linarith) hL hJ hAB

end

section
variable {a h b c e f : ℝ} {Y : Point}

private theorem right_signs
    (hA : NAnchors a h b c e f) (hY : InOpenSquare Y)
    (hr : sarea (c, 0) (1, e) Y < 0) :
    0 < sarea (f, 1) (0, h) Y ∧ 0 < sarea (1, e) (f, 1) Y ∧
      0 < sarea (0, h) (c, 0) Y := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, hae, heh, hbf, hfc⟩ := hA
  obtain ⟨hx, hx1, hy, hy1⟩ := hY
  have he := ha.trans_le hae
  have hf := hb.trans_le hbf
  have he1 := heh.trans_lt hh
  have hf1 := hfc.trans_lt hc
  have hy' : (1 - c) * Y.2 < e * (Y.1 - c) := by simpa [sarea] using hr
  have hx' : c < Y.1 := sub_pos.mp
    (pos_of_mul_pos_right ((mul_pos (sub_pos.mpr hc) hy).trans hy') he.le)
  have hy'' : Y.2 < e := by
    have hg := hy'.trans (mul_lt_mul_of_pos_left (sub_lt_sub_right hx1 c) he)
    exact lt_of_mul_lt_mul_left (by simpa [mul_comm e (1 - c)] using hg) (by linarith)
  unfold sarea
  refine ⟨?_, ?_, ?_⟩
  · nlinarith only [mul_pos hf (sub_pos.mpr hy1),
      mul_pos (sub_pos.mpr hh) (sub_pos.mpr (hfc.trans_lt hx'))]
  · nlinarith only [mul_pos (sub_pos.mpr hf1) (sub_pos.mpr hy''),
      mul_pos (sub_pos.mpr he1) (sub_pos.mpr hx1)]
  · nlinarith only [mul_pos (hb.trans hbc) hy, mul_pos (ha.trans hah) (sub_pos.mpr hx')]

private theorem left_signs
    (hA : NAnchors a h b c e f) (hY : InOpenSquare Y)
    (hl : sarea (f, 1) (0, h) Y < 0) :
    0 < sarea (c, 0) (1, e) Y ∧ 0 < sarea (1, e) (f, 1) Y ∧
      0 < sarea (0, h) (c, 0) Y := by
  have ht : InOpenSquare (transpose Y) := ⟨hY.2.2.1, hY.2.2.2, hY.1, hY.2.1⟩
  have hs : sarea (h, 0) (1, f) (transpose Y) < 0 := by
    unfold sarea Nine.SixBoundary.transpose at *
    nlinarith only [hl]
  obtain ⟨hr, ht, hd⟩ := right_signs (anchors_transpose hA) ht hs
  unfold sarea Nine.SixBoundary.transpose at *
  exact ⟨by nlinarith only [hr], by nlinarith only [ht], by nlinarith only [hd]⟩

private theorem top_cap
    (hA : NAnchors a h b c e f) (hY : InOpenSquare Y)
    (ht : sarea (1, e) (f, 1) Y < 0) :
    InCell a h b c e f Y .top := by
  obtain ⟨_, _, hh, _, _, hc, _, heh, _, hfc⟩ := hA
  refine ⟨?_, ?_, ?_⟩
  · rw [sarea_swap₁₂]
    linarith only [ht]
  · unfold sarea
    nlinarith only [mul_pos (sub_pos.mpr (heh.trans_lt hh)) (sub_pos.mpr hY.2.1)]
  · unfold sarea
    nlinarith only [mul_pos (sub_pos.mpr (hfc.trans_lt hc)) (sub_pos.mpr hY.2.2.2)]

private theorem top_diagonal_nonneg
    (hA : NAnchors a h b c e f) (ht : InCell a h b c e f Y .top) :
    0 ≤ sarea (0, h) (c, 0) Y := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, hae, _, hbf, _⟩ := hA
  have hp : InTriangle Y (f, 1) (1, e) (1, 1) := ht
  obtain ⟨u, v, w, hu, hv, hw, hs, rfl⟩ :=
    exists_bary_of_mem_convexHull (mem_convexHull_of_inTriangle hp)
  have hf : 0 ≤ sarea (0, h) (c, 0) (f, 1) := by
    unfold sarea
    nlinarith only [mul_pos (hb.trans hbc) (sub_pos.mpr hh),
      mul_pos (ha.trans hah) (hb.trans_le hbf)]
  have he : 0 ≤ sarea (0, h) (c, 0) (1, e) := by
    unfold sarea
    nlinarith only [mul_pos (hb.trans hbc) (ha.trans_le hae),
      mul_pos (ha.trans hah) (sub_pos.mpr hc)]
  have hq : 0 ≤ sarea (0, h) (c, 0) (1, 1) := by
    unfold sarea
    nlinarith only [mul_pos (hb.trans hbc) (sub_pos.mpr hh), ha.trans hah]
  have hlin : sarea (0, h) (c, 0) (u • ((f, 1) : Point) + v • ((1, e) : Point) +
      w • ((1, 1) : Point)) =
      u * sarea (0, h) (c, 0) (f, 1) + v * sarea (0, h) (c, 0) (1, e) +
        w * sarea (0, h) (c, 0) (1, 1) := by
    simp only [sarea, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (c * h) * hs
  change 0 ≤ sarea (0, h) (c, 0)
    (u • ((f, 1) : Point) + v • ((1, e) : Point) + w • ((1, 1) : Point))
  rw [hlin]
  positivity

private theorem right_cap
    (hA : NAnchors a h b c e f) (hY : InOpenSquare Y)
    (hr : sarea (c, 0) (1, e) Y < 0) :
    InCell a h b c e f Y .right := by
  obtain ⟨ha, _, _, _, _, hc, hae, _, _, _⟩ := hA
  refine ⟨?_, ?_, ?_⟩
  · rw [sarea_swap₁₂]
    linarith only [hr]
  · unfold sarea
    nlinarith only [mul_pos (sub_pos.mpr hc) hY.2.2.1]
  · unfold sarea
    nlinarith only [mul_pos (ha.trans_le hae) (sub_pos.mpr hY.2.1)]

private theorem left_cap
    (hA : NAnchors a h b c e f) (hY : InOpenSquare Y)
    (hl : sarea (f, 1) (0, h) Y < 0) :
    InCell a h b c e f Y .left := by
  have ht : InOpenSquare (transpose Y) := ⟨hY.2.2.1, hY.2.2.2, hY.1, hY.2.1⟩
  have hs : sarea (h, 0) (1, f) (transpose Y) < 0 := by
    unfold sarea Nine.SixBoundary.transpose at *
    nlinarith only [hl]
  exact inCell_transpose (right_cap (anchors_transpose hA) ht hs)

private theorem cap_right_neg (hr : InCell a h b c e f Y .right) :
    sarea (c, 0) (1, e) Y < 0 := by
  have hs : 0 < sarea (1, e) (c, 0) Y := hr.1
  rw [sarea_swap₁₂] at hs
  linarith only [hs]

private theorem cap_top_neg (ht : InCell a h b c e f Y .top) :
    sarea (1, e) (f, 1) Y < 0 := by
  have hs : 0 < sarea (f, 1) (1, e) Y := ht.1
  rw [sarea_swap₁₂] at hs
  linarith only [hs]

private theorem cap_left_neg (hl : InCell a h b c e f Y .left) :
    sarea (f, 1) (0, h) Y < 0 := by
  have hs : 0 < sarea (0, h) (f, 1) Y := hl.1
  rw [sarea_swap₁₂] at hs
  linarith only [hs]

private theorem lower_diagonal_neg (hl : InCell a h b c e f Y .lower) :
    sarea (0, h) (c, 0) Y < 0 := by
  have hs : 0 < sarea (c, 0) (0, h) Y := hl.2.2.2
  rw [sarea_swap₁₂] at hs
  linarith only [hs]

private theorem cells_disjoint (hA : NAnchors a h b c e f) (hY : InOpenSquare Y)
    {u v : Cell} (hu : InCell a h b c e f Y u) (hv : InCell a h b c e f Y v) : u = v := by
  cases u <;> cases v <;> try rfl
  all_goals
    exfalso
    first
    | have hd : 0 < sarea (0, h) (c, 0) Y := hv.1
      exact (not_lt_of_ge hd.le) (lower_diagonal_neg hu)
    | have hd : 0 < sarea (0, h) (c, 0) Y := hu.1
      exact (not_lt_of_ge hd.le) (lower_diagonal_neg hv)
    | exact (not_lt_of_ge (top_diagonal_nonneg hA hv)) (lower_diagonal_neg hu)
    | exact (not_lt_of_ge (top_diagonal_nonneg hA hu)) (lower_diagonal_neg hv)
    | have hr := cap_right_neg hu
      obtain ⟨hl, ht, hd⟩ := right_signs hA hY hr
      first
      | exact (not_lt_of_ge hd.le) (lower_diagonal_neg hv)
      | exact (not_lt_of_ge hl.le) (cap_left_neg hv)
      | exact (not_lt_of_ge ht.le) (cap_top_neg hv)
      | exact (not_lt_of_ge (show 0 ≤ sarea (c, 0) (1, e) Y from hv.2.1.le)) hr
    | have hr := cap_right_neg hv
      obtain ⟨hl, ht, hd⟩ := right_signs hA hY hr
      first
      | exact (not_lt_of_ge hd.le) (lower_diagonal_neg hu)
      | exact (not_lt_of_ge hl.le) (cap_left_neg hu)
      | exact (not_lt_of_ge ht.le) (cap_top_neg hu)
      | exact (not_lt_of_ge (show 0 ≤ sarea (c, 0) (1, e) Y from hu.2.1.le)) hr
    | have hl := cap_left_neg hu
      obtain ⟨_, ht, hd⟩ := left_signs hA hY hl
      first
      | exact (not_lt_of_ge hd.le) (lower_diagonal_neg hv)
      | exact (not_lt_of_ge ht.le) (cap_top_neg hv)
      | exact (not_lt_of_ge (show 0 ≤ sarea (f, 1) (0, h) Y from hv.2.2.2.le)) hl
    | have hl := cap_left_neg hv
      obtain ⟨_, ht, hd⟩ := left_signs hA hY hl
      first
      | exact (not_lt_of_ge hd.le) (lower_diagonal_neg hu)
      | exact (not_lt_of_ge ht.le) (cap_top_neg hu)
      | exact (not_lt_of_ge (show 0 ≤ sarea (f, 1) (0, h) Y from hu.2.2.2.le)) hl
    | have ht : 0 < sarea (1, e) (f, 1) Y := hv.2.2.1
      exact (not_lt_of_ge ht.le) (cap_top_neg hu)
    | have ht : 0 < sarea (1, e) (f, 1) Y := hu.2.2.1
      exact (not_lt_of_ge ht.le) (cap_top_neg hv)

end

/-- Every free point belongs to exactly one of the five cells. -/
theorem free_placement {a h b c e f : ℝ} {X : Fin 4 → Point}
    (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (i : Fin 4) (hY : InOpenSquare (X i)) :
    ∃! u : Cell, InCell a h b c e f (X i) u := by
  suffices h : ∃ u : Cell, InCell a h b c e f (X i) u by
    obtain ⟨u, hu⟩ := h
    exact ⟨u, hu, fun _ hv => cells_disjoint hA hY hv hu⟩
  have hn (j k : Fin 10) (hjk : j ≠ k) (hj : j.val < 6) (hk : k.val < 6) :
      sarea (sixConfig a h b c e f X j) (sixConfig a h b c e f X k) (X i) ≠ 0 := by
    have hs := anchor_free_area_ge hmin j k hjk hj hk i
    intro h0
    rw [h0, abs_zero] at hs
    norm_num at hs
  have nR : sarea (c, 0) (1, e) (X i) ≠ 0 := hn 3 4 (by decide) (by decide) (by decide)
  have nT : sarea (1, e) (f, 1) (X i) ≠ 0 := hn 4 5 (by decide) (by decide) (by decide)
  have nL : sarea (f, 1) (0, h) (X i) ≠ 0 := hn 5 1 (by decide) (by decide) (by decide)
  have nD : sarea (0, h) (c, 0) (X i) ≠ 0 := hn 1 3 (by decide) (by decide) (by decide)
  rcases lt_or_gt_of_ne nR with hr | hr
  · exact ⟨.right, right_cap hA hY hr⟩
  rcases lt_or_gt_of_ne nT with ht | ht
  · exact ⟨.top, top_cap hA hY ht⟩
  rcases lt_or_gt_of_ne nL with hl | hl
  · exact ⟨.left, left_cap hA hY hl⟩
  rcases lt_or_gt_of_ne nD with hd | hd
  · have hl : InLowerQuad a h b c (X i) := by
      change (0 < sarea (0, h) (0, a) (X i)) ∧ (0 < sarea (0, a) (b, 0) (X i)) ∧
        (0 < sarea (b, 0) (c, 0) (X i)) ∧ (0 < sarea (c, 0) (0, h) (X i))
      refine ⟨?_, lowerCorner_pos hA hmin i hY, ?_, ?_⟩
      · unfold sarea
        nlinarith only [mul_pos (sub_pos.mpr hA.2.1) hY.1]
      · unfold sarea
        nlinarith only [mul_pos (sub_pos.mpr hA.2.2.2.2.1) hY.2.2.1]
      · rw [sarea_swap₁₂]
        linarith only [hd]
    exact ⟨.lower, hl⟩
  · exact ⟨.upper, hd, hr, ht, hl⟩

end Heilbronn.Ten.SixBoundary
