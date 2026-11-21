module

public import Heilbronn.Ten.Corners.OppositeCornerBounds
public import Heilbronn.Ten.Hulls.QuadrilateralOccupancy

/-!
# Separation when a half-square contains two central points

Sections 5 and 6 of `n10/hand/OPPOSITE_CORNERS.md`. The determinant
bounds from the nine-point proof give a lower bound on the product of
the two contact offsets. Applying it on both halves limits the capacity
of the middle quadrilateral.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OppositeCorners

open Heilbronn.Nine.OppositeCorners

private abbrev σ : ℝ := 93 / 1000

private def SeparationInequalities (h β : ℝ) : Prop :=
  0 < h * β - σ * (h + β) ∧
    4 * σ * (h * β) * (h + β - h * β) ≤ (h * β - σ * (h + β)) ^ 2

/-- Two points in a central cell imply the stated lower bound for both contact offsets. -/
theorem central_offset_bounds {h f : ℝ} (hh : 0 < h) (hh₁ : h < 1)
    (hf : 0 < f) (hf₁ : f < 1) {P Q : Point}
    (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hm : 93 / 2000 ≤ minTriangleArea (halfSquareConfig h f P Q))
    (hPII : CellII h f P) (hQII : CellII h f Q) :
    34689 / 50000 < h ∧ 34689 / 50000 < 1 - f := by
  have hmP := hm.trans (min_anchor_le h f P Q).1
  have hmQ := hm.trans (min_anchor_le h f P Q).2
  have mh : 93 / 2000 ≤ minTriangleArea ![(0, 0), (1, 1), (0, h), P, Q] := hm.trans (Heilbronn.Nine.OppositeCorners.min_sub _ 0 1 2 4 5 (by decide))
  have mf : 93 / 2000 ≤ minTriangleArea ![(0, 0), (1, 1), (f, 1), P, Q] := hm.trans (Heilbronn.Nine.OppositeCorners.min_sub _ 0 1 3 4 5 (by decide))
  have hH := two_ccw (t := σ / 2) (by norm_num)
    (Endpoint.in_AEH hh hh₁ hf hf₁ hP hmP hPII.2.1)
    (Endpoint.in_AEH hh hh₁ hf hf₁ hQ hmQ hQII.2.1) (by dsimp [σ]; linarith only [mh])
  have hF := two_ccw (t := σ / 2) (by norm_num)
    (Endpoint.in_AEF hh hh₁ hf hf₁ hP hmP hPII.1)
    (Endpoint.in_AEF hh hh₁ hf hf₁ hQ hmQ hQII.1) (by dsimp [σ]; linarith only [mf])
  have hsqrt : (173 / 100 : ℝ) < Real.sqrt 3 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  constructor
  · simp [sarea] at hH
    dsimp [σ] at hH
    linarith only [hH, hsqrt]
  · simp [sarea] at hF
    dsimp [σ] at hF
    linarith only [hF, hsqrt]

private theorem no_HFQ {h β : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hβ : 2 / 3 ≤ β)
    (hl : σ * (2 * h + 2 * β - h * β) ≤ h * β * (1 - β)) : False := by
  have hp : 0 < σ * (2 + β) - β * (1 - β) := by
    have hz := mul_nonneg (sub_nonneg.mpr hβ)
      (show 0 ≤ β - 241 / 1000 by linarith only [hβ])
    dsimp [σ]
    nlinarith only [hz]
  have hz := mul_nonneg (show 0 ≤ 2 * σ * β by norm_num [σ]; linarith only [hβ])
    (sub_nonneg.mpr hh₁)
  nlinarith only [hl, mul_pos hh hp, hz]

private theorem inequalities_of_positive {h f : ℝ} (hh : 0 < h) (hh₁ : h < 1)
    (hf : 0 < f) (hf₁ : f < 1) {P Q : Point}
    (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hm : σ / 2 ≤ minTriangleArea (halfSquareConfig h f P Q))
    (hPII : CellII h f P)
    (hdE : 0 < sarea P Q (1, 1)) (hdH : 0 < sarea P Q (0, h)) :
    SeparationInequalities h (1 - f) := by
  obtain ⟨_, hp, hb⟩ := cellII_bounds_of_dH_dE_pos h f σ hh hh₁ hf hf₁
    (by norm_num) P Q hP hQ hm hPII hdE hdH
  have hd : h * (1 - f) - σ * ((1 - f) + 2 * h - h * (1 - f)) ≤
      h * (1 - f) - σ * (h + (1 - f)) := by
    nlinarith only [mul_nonneg (show 0 ≤ σ * h by positivity) hf.le]
  refine ⟨hp.trans_le hd, ?_⟩
  have he := hb.trans (pow_le_pow_left₀ hp.le hd 2)
  simpa only [mul_assoc, mul_comm, mul_left_comm] using he

private theorem inequalities_of_opposite {h f : ℝ} (hh : 0 < h) (hh₁ : h < 1)
    (hf : 0 < f) (hf₁ : f < 1) {P Q : Point}
    (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hm : σ / 2 ≤ minTriangleArea (halfSquareConfig h f P Q))
    (hPII : CellII h f P) (hQII : CellII h f Q)
    (hh₀ : 2 / 3 < h) (hβ₀ : 2 / 3 < 1 - f)
    (hdA : sarea P Q (0, 0) < 0) (hdE : 0 < sarea P Q (1, 1)) :
    SeparationInequalities h (1 - f) := by
  have hs : 0 < σ := by norm_num
  have hH : σ ≤ |sarea P Q (0, h)| := abs_sarea_ge hm 4 5 2
  have hF : σ ≤ |sarea P Q (f, 1)| := abs_sarea_ge hm 4 5 3
  rcases lt_or_gt_of_ne (ne_zero_of_abs_ge hs hH) with hdH | hdH
  · rcases lt_or_gt_of_ne (ne_zero_of_abs_ge hs hF) with hdF | hdF
    · obtain ⟨hρT, _, _, _, _, _, hII, hρmin⟩ := rho_symmetry h f P P Q
      have hQ' := rho_symmetry h f Q P Q
      have hr := inequalities_of_positive (h := 1 - f) (f := 1 - h)
        (by linarith) (by linarith) (by linarith) (by linarith)
        (hρT.2 hP) (hQ'.1.2 hQ) (by rwa [hρmin]) (hII.1 hPII)
        (by rw [← rho_A, sarea_rho]; linarith only [hdA])
        (by rw [← rho_F, sarea_rho]; linarith only [hdF])
      simpa only [SeparationInequalities, sub_sub_cancel, mul_comm h, add_comm h] using hr
    · have hin : InTriangle P (0, h) Q (f, 1) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [sarea_cycle, sarea_swap₂₃]; linarith only [hdH]
        · rwa [sarea_cycle]
        · have he : sarea (f, 1) (0, h) P = -lineN h f P := by simp only [sarea, lineN]; ring
          rw [he]; linarith only [hPII.2.2]
      rcases le_total h (1 - f) with hhβ | hβh
      · have hb := inTriangle_HFQ_bound_reflected h f σ hh hh₁ hf hf₁ hs P Q hP hQ hm hQII hin hhβ
        exact (no_HFQ (h := 1 - f) (β := h) (by linarith) (by linarith) hh₀.le
          (by linarith only [hb])).elim
      · have hb := (inTriangle_HFQ_bounds h f σ hh hh₁ hf hf₁ hs P Q hP hQ hm hQII hin hβh).2
        exact (no_HFQ hh hh₁.le hβ₀.le (by linarith only [hb])).elim
  · exact inequalities_of_positive hh hh₁ hf hf₁ hP hQ hm hPII hdE hdH

private theorem separation_from_inequalities {h β : ℝ} (hh : 0 < h) (hb : 0 < β)
    (hi : SeparationInequalities h β) : (39 / 50)^2 < h * β ∧ 39 / 25 < h + β := by
  obtain ⟨hu, hq⟩ := hi
  set r := Real.sqrt (h * β) with hr
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hr₂ : r ^ 2 = h * β := Real.sq_sqrt (by positivity)
  have hs : 2 * r ≤ h + β := by
    have hhβ : (2 * r) ^ 2 ≤ (h + β) ^ 2 := by nlinarith only [hr₂, sq_nonneg (h - β)]
    exact le_of_sq_le_sq hhβ (by positivity)
  rw [← hr₂] at hu hq
  have hrpos : 0 < r := Real.sqrt_pos.2 (mul_pos hh hb)
  have hrσ : 2 * σ < r := by
    have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ σ by norm_num)
    by_contra! hn
    have hk := mul_nonneg hr₀ (sub_nonneg.mpr hn)
    nlinarith only [hu, h, hk]
  have he : r ^ 2 * ((1 + 4 * σ) * r ^ 2 - 12 * σ * r + 4 * σ ^ 2) =
      (r ^ 2 - σ * (h + β)) ^ 2 - 4 * σ * r ^ 2 * (h + β - r ^ 2) +
        (h + β - 2 * r) * (σ * (6 * r ^ 2 - σ * (h + β) - 2 * σ * r)) := by ring
  have hfactor : 0 ≤ σ * (6 * r ^ 2 - σ * (h + β) - 2 * σ * r) := by
    have hb := mul_le_mul_of_nonneg_left hs (show 0 ≤ σ by norm_num)
    exact mul_nonneg (by norm_num) (by linarith only [hu, hb, sq_nonneg r])
  have hquad : 0 ≤ (1 + 4 * σ) * r ^ 2 - 12 * σ * r + 4 * σ ^ 2 := by
    apply (mul_nonneg_iff_of_pos_left (sq_pos_of_pos hrpos)).1
    rw [he]
    linarith only [hq, mul_nonneg (sub_nonneg.mpr hs) hfactor]
  have hr39 : 39 / 50 < r := by
    by_contra! hrle
    have hb := mul_nonneg (sub_nonneg.mpr hrσ.le) (sub_nonneg.mpr hrle)
    dsimp [σ] at hquad hb hrle hrσ
    nlinarith only [hquad, hb, hrle, hrσ]
  constructor
  · rw [← hr₂]
    exact pow_lt_pow_left₀ hr39 (by norm_num) (by decide)
  · linarith only [hs, hr39]

/-- Two central free points force the product and sum of their two
contact offsets to exceed the stated rational thresholds. -/
theorem central_separation {h f : ℝ} (hh : 0 < h) (hh₁ : h < 1)
    (hf : 0 < f) (hf₁ : f < 1) {P Q : Point}
    (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hm : 93 / 2000 ≤ minTriangleArea (halfSquareConfig h f P Q))
    (hPII : CellII h f P) (hQII : CellII h f Q) :
    (39 / 50)^2 < h * (1 - f) ∧ 39 / 25 < h + (1 - f) := by
  obtain ⟨hh', hβ'⟩ := central_offset_bounds hh hh₁ hf hf₁ hP hQ hm hPII hQII
  have hh₀ : 2 / 3 < h := lt_trans (by norm_num) hh'
  have hβ₀ : 2 / 3 < 1 - f := lt_trans (by norm_num) hβ'
  have hs : 0 < σ := by norm_num
  have hm' : σ / 2 ≤ minTriangleArea (halfSquareConfig h f P Q) := by dsimp [σ]; linarith only [hm]
  have hmSwap : σ / 2 ≤ minTriangleArea (halfSquareConfig h f Q P) := by rwa [min_swap]
  have sameSign {U V : Point} (hU : U ∈ halfSquare) (hV : V ∈ halfSquare)
      (hUV : σ / 2 ≤ minTriangleArea (halfSquareConfig h f U V))
      (hUII : CellII h f U) (hVII : CellII h f V)
      (hA : sarea U V (0, 0) < 0) (hE : sarea U V (1, 1) < 0) :
      SeparationInequalities h (1 - f) := by
    obtain ⟨_, _, _, ha, hc⟩ :=
      pair_II_II_same_sign_bounds h f σ hh hh₁ hf hf₁ hs U V hU hV hUV hUII hVII hA hE
    exact ⟨ha, hc⟩
  apply separation_from_inequalities hh (by linarith)
  have hA : σ ≤ |sarea P Q (0, 0)| := abs_sarea_ge hm' 4 5 0
  have hE : σ ≤ |sarea P Q (1, 1)| := abs_sarea_ge hm' 4 5 1
  rcases lt_or_gt_of_ne (ne_zero_of_abs_ge hs hA) with hdA | hdA <;>
    rcases lt_or_gt_of_ne (ne_zero_of_abs_ge hs hE) with hdE | hdE
  · exact sameSign hP hQ hm' hPII hQII hdA hdE
  · exact inequalities_of_opposite hh hh₁ hf hf₁ hP hQ hm' hPII hQII hh₀ hβ₀ hdA hdE
  · exact inequalities_of_opposite hh hh₁ hf hf₁ hQ hP hmSwap hQII hPII hh₀ hβ₀
      (by rw [sarea_swap₁₂]; linarith only [hdA]) (by rw [sarea_swap₁₂]; linarith only [hdE])
  · exact sameSign hQ hP hmSwap hQII hPII
      (by rw [sarea_swap₁₂]; linarith only [hdA]) (by rw [sarea_swap₁₂]; linarith only [hdE])

open Nine.QuadrilateralHull (ConvexQuad InClosedQuad quadArea)

/-- A free point is central in the half bounded by its two side contacts
and the occupied diagonal. -/
def CentralInC2 (h b d f : ℝ) (P : Point) : Prop :=
  (P.1 < P.2 ∧ CellII h f P) ∨ (P.2 < P.1 ∧ CellII b d (swapPt P))

private theorem C1Anchors.convex_middle {h b d f : ℝ} (hA : C1Anchors h b d f) :
    ConvexQuad (0, h) (b, 0) (1, d) (f, 1) := by
  obtain ⟨hd, hdh, hh, hf, hfb, hb⟩ := hA
  have h₀ := hd.trans_le hdh
  have b₀ := hf.trans_le hfb
  have d₁ := hdh.trans_lt hh
  have f₁ := hfb.trans_lt hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show sarea (0, h) (b, 0) (1, d) = (1 - b) * h + b * d by unfold sarea; ring]
    positivity
  · rw [show sarea (b, 0) (1, d) (f, 1) = (1 - b) * (1 - d) + (1 - f) * d by unfold sarea; ring]
    positivity
  · rw [show sarea (1, d) (f, 1) (0, h) = (1 - f) * (1 - h) + f * (1 - d) by unfold sarea; ring]
    positivity
  · rw [show sarea (f, 1) (0, h) (b, 0) = f * h + b * (1 - h) by unfold sarea; ring]
    positivity

private theorem central_sum_bounds {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC2 : IsC2 (c2Config h b d f W X Y Z))
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    (hc : ∀ i : Fin 10, 6 ≤ i.val → CentralInC2 h b d f (c2Config h b d f W X Y Z i)) :
    39 / 25 < h + (1 - f) ∧ 39 / 25 < b + (1 - d) := by
  let P := c2Config h b d f W X Y Z
  obtain ⟨hd, hdh, hh, hf, hfb, hb⟩ := hA
  obtain ⟨i, j, _, hi, hj, hiS, hjS, hTop⟩ := c2_upper_pair hC2 hm
  obtain ⟨k, l, _, hk, hl, hkS, hlS, hBottom⟩ := c2_lower_pair hC2 hm
  have top {i : Fin 10} (hi : i ∈ upper P) : CellII h f (P i) := by
    obtain ⟨hiF, hiO⟩ : 6 ≤ i.val ∧ (P i).1 < (P i).2 := by simpa [upper] using hi
    rcases hc i hiF with h | h
    · exact h.2
    · exact (h.1.asymm hiO).elim
  have bottom {i : Fin 10} (hi : i ∈ lower P) : CellII b d (swapPt (P i)) := by
    obtain ⟨hiF, hiO⟩ : 6 ≤ i.val ∧ (P i).2 < (P i).1 := by simpa [lower] using hi
    rcases hc i hiF with h | h
    · exact (h.1.asymm hiO).elim
    · exact h.2
  exact ⟨(central_separation (hd.trans_le hdh) hh hf (hfb.trans_lt hb)
      hiS hjS hTop (top hi) (top hj)).2,
    (central_separation (hf.trans_le hfb) hb hd (hdh.trans_lt hh)
      hkS hlS hBottom (bottom hk) (bottom hl)).2⟩

private theorem middle_area_bound {h b d f : ℝ}
    (hh : h < 89 / 100) (hb : b < 89 / 100) (hf : 1 - f < 89 / 100) (hd : 1 - d < 89 / 100)
    (hTop : 39 / 25 < h + (1 - f)) (hBottom : 39 / 25 < b + (1 - d)) :
    2 * quadArea (0, h) (b, 0) (1, d) (f, 1) < 8 * σ := by
  have he : 2 * quadArea (0, h) (b, 0) (1, d) (f, 1) =
      1 - (h - d) * (b - f) := by unfold quadArea sarea; ring
  have hh' : 0 < 39 / 50 - (h - d) := by linarith only [hh, hd]
  have hb' : 0 < 39 / 50 - (b - f) := by linarith only [hb, hf]
  rw [he]
  dsimp [σ]
  nlinarith only [hTop, hBottom, mul_pos hh' hb']

private theorem three_inside_area {A B C U V W : Point}
    (hU : InTriangle U A B C) (hV : InTriangle V A B C) (hW : InTriangle W A B C)
    (hm : 93 / 2000 ≤ minTriangleArea ![A, B, C, U, V, W]) :
    7921 / 10000 < sarea A B C := by
  have h := Nine.CornerFamilies.sixPointTriangularHullTheorem A B C U V W
    (Or.inl hU) (Or.inl hV) (Or.inl hW) (93 / 2000) hm
  have hsqrt : (67 / 30 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  rw [Nine.QuadrilateralHull.triangleArea_of_pos (inTri_pos hU)] at h
  linarith only [h, hsqrt]

private theorem above_BD {b d : ℝ} (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (hd : 0 ≤ d) (hd₁ : d ≤ 1) {X : Point}
    (hX : X ∈ unitSquare) (hxy : X.1 ≤ X.2) :
    0 ≤ sarea (b, 0) (1, d) X := by
  have he : sarea (b, 0) (1, d) X = (1 - b) * X.2 - d * (X.1 - b) := by unfold sarea; ring
  rw [he]
  rcases le_total X.1 b with hx | hx
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr hx)).trans
      (mul_nonneg (sub_nonneg.mpr hb₁) hX.2.2.1))
  · have h₁ := mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hb₁)
    have h₂ := mul_le_mul_of_nonneg_right hd₁ (sub_nonneg.mpr hx)
    have h₃ := mul_nonneg hb (sub_nonneg.mpr hX.2.1)
    nlinarith only [h₁, h₂, h₃]

private theorem central_outer_edges {h b d f : ℝ} (hA : C1Anchors h b d f)
    {X : Point} (hX : X ∈ unitSquare) (hc : CentralInC2 h b d f X) :
    0 ≤ sarea (b, 0) (1, d) X ∧ 0 ≤ sarea (f, 1) (0, h) X := by
  obtain ⟨hd, hdh, hh, hf, hfb, hb⟩ := hA
  rcases hc with ⟨hxy, hi⟩ | ⟨hyx, hi⟩
  · refine ⟨above_BD (hf.le.trans hfb) hb.le hd.le (hdh.trans hh.le) hX hxy.le, ?_⟩
    rw [show sarea (f, 1) (0, h) X = -lineN h f X by simp only [sarea, lineN]; ring]
    exact neg_nonneg.mpr hi.2.2.le
  · refine ⟨?_, ?_⟩
    · rw [show sarea (b, 0) (1, d) X = -lineN b d (swapPt X) by simp only [sarea, lineN, swapPt]; ring]
      exact neg_nonneg.mpr hi.2.2.le
    · have hs : swapPt X ∈ unitSquare := ⟨hX.2.2.1, hX.2.2.2, hX.1, hX.2.1⟩
      have hb := above_BD (hd.le.trans hdh) hh.le hf.le (hfb.trans hb.le) hs hyx.le
      have he : sarea (f, 1) (0, h) X = sarea (h, 0) (1, f) (swapPt X) := by
        unfold sarea swapPt; ring
      rw [he]
      exact hb

private theorem triangle_side_sign {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC2 : IsC2 (c2Config h b d f W X Y Z))
    (hm : σ / 2 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    {i : Fin 10} (hi : 6 ≤ i.val) :
    let U := c2Config h b d f W X Y Z i
    0 < sarea (0, 0) (b, 0) U ∧ 0 < sarea (0, h) (0, 0) U ∧
      0 < sarea (1, 1) (f, 1) U ∧ 0 < sarea (1, d) (1, 1) U := by
  dsimp only
  let P := c2Config h b d f W X Y Z
  let U := P i
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := free_ne_anchors hi
  have hU := square_of_isC2 hC2 i
  obtain ⟨hd, hdh, hh, hf, hfb, hb⟩ := hA
  have hs : 0 < σ := by norm_num
  have hA₁ : σ ≤ |sarea (0, 0) (b, 0) U| := abs_sarea_ge hm 0 3 i (by decide) h₃.symm h₀.symm
  have hA₂ : σ ≤ |sarea (0, h) (0, 0) U| := abs_sarea_ge hm 2 0 i (by decide) h₀.symm h₂.symm
  have hE₁ : σ ≤ |sarea (1, 1) (f, 1) U| := abs_sarea_ge hm 1 5 i (by decide) h₅.symm h₁.symm
  have hE₂ : σ ≤ |sarea (1, d) (1, 1) U| := abs_sarea_ge hm 4 1 i (by decide) h₁.symm h₄.symm
  refine ⟨hs.trans_le (ge_of_abs_ge hA₁ ?_), hs.trans_le (ge_of_abs_ge hA₂ ?_),
    hs.trans_le (ge_of_abs_ge hE₁ ?_), hs.trans_le (ge_of_abs_ge hE₂ ?_)⟩
  · rw [show sarea (0, 0) (b, 0) U = b * U.2 by unfold sarea; ring]
    exact mul_nonneg (hf.le.trans hfb) hU.2.2.1
  · rw [show sarea (0, h) (0, 0) U = h * U.1 by unfold sarea; ring]
    exact mul_nonneg (hd.le.trans hdh) hU.1
  · rw [show sarea (1, 1) (f, 1) U = (1 - f) * (1 - U.2) by unfold sarea; ring]
    exact mul_nonneg (sub_nonneg.mpr (hfb.trans hb.le)) (sub_nonneg.mpr hU.2.2.2)
  · rw [show sarea (1, d) (1, 1) U = (1 - d) * (1 - U.1) by unfold sarea; ring]
    exact mul_nonneg (sub_nonneg.mpr (hdh.trans hh.le)) (sub_nonneg.mpr hU.2.1)

private theorem freeMin6 {P : Fin 10 → Point} {a b c i j k : Fin 10}
    (ha : a.val < 6) (hb : b.val < 6) (hc : c.val < 6)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hi : 6 ≤ i.val) (hj : 6 ≤ j.val) (hk : 6 ≤ k.val)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {s : ℝ} (hm : s ≤ minTriangleArea P) :
    s ≤ minTriangleArea ![P a, P b, P c, P i, P j, P k] := by
  refine Heilbronn.min_sub hm _ ![a, b, c, i, j, k] (by decide) ?_ ?_
  · rw [← List.nodup_ofFn]
    simp only [List.ofFn_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_zero,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    constructor <;> simp_all [not_or]
    all_goals omega
  · intro l
    fin_cases l <;> rfl

private theorem no_three_in_A {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hh : h < 89 / 100) (hb : b < 89 / 100)
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    {i j k : Fin 10} (hi : 6 ≤ i.val) (hj : 6 ≤ j.val) (hk : 6 ≤ k.val)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ui : InTriangle (c2Config h b d f W X Y Z i) (0, 0) (b, 0) (0, h))
    (uj : InTriangle (c2Config h b d f W X Y Z j) (0, 0) (b, 0) (0, h))
    (uk : InTriangle (c2Config h b d f W X Y Z k) (0, 0) (b, 0) (0, h)) : False := by
  have hm' := freeMin6 (a := 0) (b := 3) (c := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hi hj hk hij hik hjk hm
  have hbig := three_inside_area ui uj uk hm'
  have h₀ : 0 < h := hA.1.trans_le hA.2.1
  have hsmall := (mul_lt_mul_of_pos_right hb h₀).trans
    (mul_lt_mul_of_pos_left hh (by norm_num : (0 : ℝ) < 89 / 100))
  simp [sarea] at hbig
  linarith only [hbig, hsmall]

private theorem no_three_in_E {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hf : 1 - f < 89 / 100) (hd : 1 - d < 89 / 100)
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    {i j k : Fin 10} (hi : 6 ≤ i.val) (hj : 6 ≤ j.val) (hk : 6 ≤ k.val)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ui : InTriangle (c2Config h b d f W X Y Z i) (1, 1) (f, 1) (1, d))
    (uj : InTriangle (c2Config h b d f W X Y Z j) (1, 1) (f, 1) (1, d))
    (uk : InTriangle (c2Config h b d f W X Y Z k) (1, 1) (f, 1) (1, d)) : False := by
  have hm' := freeMin6 (a := 1) (b := 5) (c := 4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hi hj hk hij hik hjk hm
  have hbig := three_inside_area ui uj uk hm'
  have hd₀ : 0 < 1 - d := sub_pos.mpr (hA.2.1.trans_lt hA.2.2.1)
  have hsmall := (mul_lt_mul_of_pos_right hf hd₀).trans
    (mul_lt_mul_of_pos_left hd (by norm_num : (0 : ℝ) < 89 / 100))
  unfold sarea at hbig
  nlinarith only [hbig, hsmall]

/-- The two chords identify the three regions AHB, HBDF, and EFD, in that order. -/
def c2Region (h b d f : ℝ) (P : Point) : Fin 3 := by
  classical
  exact if sarea (0, h) (b, 0) P < 0 then 0
    else if sarea (1, d) (f, 1) P < 0 then 2 else 1

/-- The free indices assigned to one of the three regions. -/
def c2RegionIndices (h b d f : ℝ) (P : Fin 10 → Point) (r : Fin 3) : Finset (Fin 10) :=
  Finset.univ.filter (fun i => 6 ≤ i.val ∧ c2Region h b d f (P i) = r)

private theorem mem_c2RegionIndices {h b d f : ℝ} {P : Fin 10 → Point} {r : Fin 3} {i : Fin 10} :
    i ∈ c2RegionIndices h b d f P r ↔ 6 ≤ i.val ∧ c2Region h b d f (P i) = r := by
  simp [c2RegionIndices]

private theorem region_spec {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC2 : IsC2 (c2Config h b d f W X Y Z))
    (hm : σ / 2 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    {i : Fin 10} (hi : 6 ≤ i.val) (hc : CentralInC2 h b d f (c2Config h b d f W X Y Z i)) :
    let P := c2Config h b d f W X Y Z i
    (c2Region h b d f P = 0 → InTriangle P (0, 0) (b, 0) (0, h)) ∧
      (c2Region h b d f P = 1 → InClosedQuad P (0, h) (b, 0) (1, d) (f, 1)) ∧
      (c2Region h b d f P = 2 → InTriangle P (1, 1) (f, 1) (1, d)) := by
  classical
  dsimp only
  let P := c2Config h b d f W X Y Z i
  obtain ⟨hAB, hHA, hEF, hDE⟩ := triangle_side_sign hA hC2 hm hi
  obtain ⟨hBD, hFH⟩ := central_outer_edges hA (square_of_isC2 hC2 i) hc
  by_cases hHB : sarea (0, h) (b, 0) P < 0
  · have hr : c2Region h b d f P = 0 := by simp [c2Region, hHB]
    refine ⟨fun _ => ⟨hAB, ?_, hHA⟩, ?_, ?_⟩
    · rw [sarea_swap₁₂]; exact neg_pos.mpr hHB
    · rw [hr]; simp
    · rw [hr]; simp
  · by_cases hDF : sarea (1, d) (f, 1) P < 0
    · have hr : c2Region h b d f P = 2 := by simp [c2Region, hHB, hDF]
      refine ⟨?_, ?_, fun _ => ⟨hEF, ?_, hDE⟩⟩
      · rw [hr]; simp
      · rw [hr]; simp
      · rw [sarea_swap₁₂]; exact neg_pos.mpr hDF
    · have hr : c2Region h b d f P = 1 := by simp [c2Region, hHB, hDF]
      refine ⟨?_, fun _ => ⟨le_of_not_gt hHB, hBD, le_of_not_gt hDF, hFH⟩, ?_⟩
      · rw [hr]; simp
      · rw [hr]; simp

private theorem no_two_in_middle {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hArea : 2 * quadArea (0, h) (b, 0) (1, d) (f, 1) < 8 * σ)
    (hm : σ / 2 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    {i j : Fin 10} (hi : 6 ≤ i.val) (hj : 6 ≤ j.val) (hij : i ≠ j)
    (hiM : InClosedQuad (c2Config h b d f W X Y Z i) (0, h) (b, 0) (1, d) (f, 1))
    (hjM : InClosedQuad (c2Config h b d f W X Y Z j) (0, h) (b, 0) (1, d) (f, 1)) : False := by
  let P := c2Config h b d f W X Y Z
  have hm' : σ / 2 ≤ minTriangleArea ![(0, h), (b, 0), (1, d), (f, 1), P i, P j] := by
    refine Heilbronn.min_sub hm _ ![2, 3, 4, 5, i, j] (by decide) ?_ ?_
    · rw [← List.nodup_ofFn]
      simp [List.ofFn_succ]
      have hin := free_ne_anchors hi
      have hjn := free_ne_anchors hj
      tauto
    · intro k
      fin_cases k <;> rfl
  exact (not_le_of_gt hArea) (QuadrilateralOccupancy.twoInteriorPoints
    (C1Anchors.convex_middle hA) hiM hjM hm')

/-- For four central free points, the split across the two corner triangles
and the middle quadrilateral has exactly the three listed possibilities. -/
theorem central_region_counts {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC2 : IsC2 (c2Config h b d f W X Y Z))
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    (hc : ∀ i : Fin 10, 6 ≤ i.val → CentralInC2 h b d f (c2Config h b d f W X Y Z i)) :
    let P := c2Config h b d f W X Y Z
    let a := (c2RegionIndices h b d f P 0).card
    let m := (c2RegionIndices h b d f P 1).card
    let e := (c2RegionIndices h b d f P 2).card
    (a, m, e) = (2, 0, 2) ∨ (a, m, e) = (2, 1, 1) ∨ (a, m, e) = (1, 1, 2) := by
  classical
  dsimp only
  let P := c2Config h b d f W X Y Z
  let S := c2RegionIndices h b d f P
  let F := (Finset.univ : Finset (Fin 10)).filter fun i => 6 ≤ i.val
  change ((S 0).card, (S 1).card, (S 2).card) = (2, 0, 2) ∨
    ((S 0).card, (S 1).card, (S 2).card) = (2, 1, 1) ∨
    ((S 0).card, (S 1).card, (S 2).card) = (1, 1, 2)
  obtain ⟨hh, hb, hf, hd⟩ := c2_contact_bounds hA hC2 hm
  obtain ⟨hTop, hBottom⟩ := central_sum_bounds hA hC2 hm hc
  have hArea := middle_area_bound hh hb hf hd hTop hBottom
  have hm' : σ / 2 ≤ minTriangleArea P := by dsimp [σ]; linarith only [hm]
  have region {i : Fin 10} (hi : 6 ≤ i.val) := region_spec hA hC2 hm' hi (hc i hi)
  have capA : (S 0).card ≤ 2 := by
    by_contra! hn
    obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.1 hn
    obtain ⟨hi', hiA⟩ := mem_c2RegionIndices.1 hi
    obtain ⟨hj', hjA⟩ := mem_c2RegionIndices.1 hj
    obtain ⟨hk', hkA⟩ := mem_c2RegionIndices.1 hk
    exact no_three_in_A hA hh hb hm hi' hj' hk' hij hik hjk
      ((region hi').1 hiA) ((region hj').1 hjA) ((region hk').1 hkA)
  have capM : (S 1).card ≤ 1 := by
    refine Finset.card_le_one.2 fun i hi j hj => ?_
    by_contra hij
    obtain ⟨hi', hiM⟩ := mem_c2RegionIndices.1 hi
    obtain ⟨hj', hjM⟩ := mem_c2RegionIndices.1 hj
    exact no_two_in_middle hA hArea hm' hi' hj' hij ((region hi').2.1 hiM) ((region hj').2.1 hjM)
  have capE : (S 2).card ≤ 2 := by
    by_contra! hn
    obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.1 hn
    obtain ⟨hi', hiE⟩ := mem_c2RegionIndices.1 hi
    obtain ⟨hj', hjE⟩ := mem_c2RegionIndices.1 hj
    obtain ⟨hk', hkE⟩ := mem_c2RegionIndices.1 hk
    exact no_three_in_E hA hf hd hm hi' hj' hk' hij hik hjk
      ((region hi').2.2 hiE) ((region hj').2.2 hjE) ((region hk').2.2 hkE)
  have hF : F.card = 4 := by decide
  have he (r : Fin 3) : F.filter (fun i => c2Region h b d f (P i) = r) = S r := by
    ext i
    simp [F, S, c2RegionIndices]
  have hsum : (S 0).card + (S 1).card + (S 2).card = 4 := by
    have heq := Finset.sum_card_fiberwise_eq_card_filter F (Finset.univ : Finset (Fin 3))
      (c2Region h b d f ∘ P)
    simpa [Function.comp_def, Fin.sum_univ_succ, he, hF, add_assoc] using heq
  simp only [Prod.mk.injEq]
  omega

/-- Four central free points force a pair in one of the two corner triangles. -/
theorem central_corner_pair {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC2 : IsC2 (c2Config h b d f W X Y Z))
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    (hc : ∀ i : Fin 10, 6 ≤ i.val → CentralInC2 h b d f (c2Config h b d f W X Y Z i)) :
    let P := c2Config h b d f W X Y Z
    ∃ i j : Fin 10, i ≠ j ∧ 6 ≤ i.val ∧ 6 ≤ j.val ∧
      ((InTriangle (P i) (0, 0) (b, 0) (0, h) ∧ InTriangle (P j) (0, 0) (b, 0) (0, h)) ∨
       (InTriangle (P i) (1, 1) (f, 1) (1, d) ∧ InTriangle (P j) (1, 1) (f, 1) (1, d))) := by
  classical
  dsimp only
  let P := c2Config h b d f W X Y Z
  let S := c2RegionIndices h b d f P
  have hm' : σ / 2 ≤ minTriangleArea P := by dsimp [σ]; linarith only [hm]
  have h := central_region_counts hA hC2 hm hc
  have ht : (S 0).card = 2 ∨ (S 2).card = 2 := by
    change ((S 0).card, (S 1).card, (S 2).card) = (2, 0, 2) ∨
    ((S 0).card, (S 1).card, (S 2).card) = (2, 1, 1) ∨
    ((S 0).card, (S 1).card, (S 2).card) = (1, 1, 2) at h
    simp only [Prod.mk.injEq] at h
    tauto
  rcases ht with h | h
  · obtain ⟨i, j, hij, hS⟩ := Finset.card_eq_two.1 h
    have hi : i ∈ S 0 := by simp [hS]
    have hj : j ∈ S 0 := by simp [hS]
    obtain ⟨hi', hiA⟩ := mem_c2RegionIndices.1 hi
    obtain ⟨hj', hjA⟩ := mem_c2RegionIndices.1 hj
    exact ⟨i, j, hij, hi', hj', Or.inl ⟨(region_spec hA hC2 hm' hi' (hc i hi')).1 hiA,
      (region_spec hA hC2 hm' hj' (hc j hj')).1 hjA⟩⟩
  · obtain ⟨i, j, hij, hS⟩ := Finset.card_eq_two.1 h
    have hi : i ∈ S 2 := by simp [hS]
    have hj : j ∈ S 2 := by simp [hS]
    obtain ⟨hi', hiE⟩ := mem_c2RegionIndices.1 hi
    obtain ⟨hj', hjE⟩ := mem_c2RegionIndices.1 hj
    exact ⟨i, j, hij, hi', hj', Or.inr ⟨(region_spec hA hC2 hm' hi' (hc i hi')).2.2 hiE,
      (region_spec hA hC2 hm' hj' (hc j hj')).2.2 hjE⟩⟩

end Heilbronn.Ten.OppositeCorners
