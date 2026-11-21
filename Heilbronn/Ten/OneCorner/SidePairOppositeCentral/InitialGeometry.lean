module

public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.Traces
public import Heilbronn.Ten.Hulls.EndpointCapacity
public import Heilbronn.Ten.OneCorner.Counts

/-! The actual initial signs and the two endpoint exclusions for the three rows. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.SidePairOppositeCentral

open Nine.SixBoundary (transpose)
open Nine.QuadrilateralHull (ConvexQuad InQuad)
open Cover SignTrace

theorem virtual_right {d : ℝ} {V : Point} (hd : 0 < d) (hV : V ∈ unitSquare)
    (h : sarea (0, 0) (1, d) V ≤ 0) :
    V ∈ convexHull ℝ ({(1, d), (0, 0), (1, 0)} : Set Point) := by
  apply mem_convexHull_of_sarea
  · simpa [sarea] using hd
  · simpa [sarea] using hV.2.2.1
  · simp only [sarea]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hV.2.1) hd.le]
  · rw [sarea_swap₁₂]
    exact neg_nonneg.mpr h

theorem virtual_left {f : ℝ} {V : Point} (hf : 0 < f) (hV : V ∈ unitSquare)
    (h : 0 ≤ sarea (0, 0) (f, 1) V) :
    V ∈ convexHull ℝ ({(0, 0), (f, 1), (0, 1)} : Set Point) := by
  apply mem_convexHull_of_sarea
  · simpa [sarea] using hf
  · simp only [sarea]
    nlinarith only [mul_nonneg hf.le (sub_nonneg.mpr hV.2.2.2)]
  · simpa [sarea] using hV.1
  · exact h

section
variable {h c d f : ℝ}
local notation "O" => ((0, 0) : Point)
local notation "H" => ((0, h) : Point)
local notation "C" => ((c, 0) : Point)
local notation "D" => ((1, d) : Point)
local notation "F" => ((f, 1) : Point)

/-- The anchor signs needed both for the convex hull and for initialization. -/
structure AnchorSigns (h c d f : ℝ) : Prop where
  ohc : sarea (0, 0) (0, h) (c, 0) < 0
  ohd : sarea (0, 0) (0, h) (1, d) < 0
  ohf : sarea (0, 0) (0, h) (f, 1) < 0
  ocd : 0 < sarea (0, 0) (c, 0) (1, d)
  ocf : 0 < sarea (0, 0) (c, 0) (f, 1)
  odf : 0 < sarea (0, 0) (1, d) (f, 1)
  hcd : 0 < sarea (0, h) (c, 0) (1, d)
  hcf : 0 < sarea (0, h) (c, 0) (f, 1)
  hdf : 0 < sarea (0, h) (1, d) (f, 1)
  cdf : 0 < sarea (c, 0) (1, d) (f, 1)

theorem anchorSigns (hA : C1Anchors h c d f) : AnchorSigns h c d f := by
  have hq := (central_quad hA).1
  obtain ⟨hd, hdh, hh, hf, hfc, hc⟩ := hA
  have hh₀ := hd.trans_le hdh
  have hc₀ := hf.trans_le hfc
  have hd₁ := hdh.trans_lt hh
  have hf₁ := hfc.trans_lt hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hq.1, ?_, ?_, hq.2.1⟩
  · simp [sarea, mul_pos hh₀ hc₀]
  · simpa [sarea] using hh₀
  · simp [sarea, mul_pos hh₀ hf]
  · simp [sarea, mul_pos hc₀ hd]
  · simpa [sarea] using hc₀
  · simp [sarea]
    nlinarith only [mul_pos (sub_pos.mpr hd₁) hf, hf₁]
  · rw [sarea_cycle F H C]
    exact hq.2.2.2
  · rw [← sarea_cycle H D F]
    exact hq.2.2.1

/-- Side-cap signs refer to the actual chords and diagonals. -/
structure RightSigns (h c d f : ℝ) (V : Point) : Prop where
  hc : 0 < sarea (0, h) (c, 0) V
  hf : sarea (0, h) (f, 1) V < 0
  cd : sarea (c, 0) (1, d) V < 0
  df : 0 < sarea (1, d) (f, 1) V
  od : sarea (0, 0) (1, d) V < 0
  of_ : sarea (0, 0) (f, 1) V < 0
  hd : sarea (0, h) (1, d) V < 0
  cf : sarea (c, 0) (f, 1) V < 0

structure LeftSigns (h c d f : ℝ) (V : Point) : Prop where
  hc : 0 < sarea (0, h) (c, 0) V
  hf : 0 < sarea (0, h) (f, 1) V
  cd : 0 < sarea (c, 0) (1, d) V
  df : 0 < sarea (1, d) (f, 1) V
  od : 0 < sarea (0, 0) (1, d) V
  of_ : 0 < sarea (0, 0) (f, 1) V
  hd : 0 < sarea (0, h) (1, d) V
  cf : 0 < sarea (c, 0) (f, 1) V

theorem rightSigns (hA : C1Anchors h c d f) {V : Point} (hV : V ∈ unitSquare)
    (hI : InCell h c d f V .right) : RightSigns h c d f V := by
  obtain ⟨yD, hOD⟩ := right_point_coordinates hA hV hI
  obtain ⟨hd, hdh, hh, hf, hfc, hc⟩ := hA
  have hh₀ := hd.trans_le hdh
  have hc₀ := hf.trans_le hfc
  have hd₁ := hdh.trans_lt hh
  have hf₁ := hfc.trans_lt hc
  have cd : sarea C D V < 0 := hI
  have xC : c < V.1 := by
    have hr : 0 < d * (V.1-c) := by
      simp only [sarea] at cd
      nlinarith only [cd, mul_nonneg (sub_nonneg.mpr hc.le) hV.2.2.1]
    exact sub_pos.mp (pos_of_mul_pos_right hr hd.le)
  have x₀ : 0 < V.1 := hc₀.trans xC
  have yH : V.2 < h := yD.trans_le hdh
  have hy0 := hV.2.2.1
  have hy1 := hV.2.2.2
  have hx1 := hV.2.1
  refine ⟨?_, ?_, cd, ?_, hOD, ?_, ?_, ?_⟩
  · simp only [sarea]
    nlinarith only [mul_pos hh₀ (sub_pos.mpr xC), mul_nonneg hc₀.le hy0]
  · simp only [sarea]
    nlinarith only [mul_neg_of_pos_of_neg hf (sub_neg.mpr yH), mul_pos (sub_pos.mpr hh) x₀]
  · simp only [sarea]
    nlinarith only [mul_pos (sub_pos.mpr hf₁) (sub_pos.mpr yD),
      mul_nonneg (sub_nonneg.mpr hd₁.le) (sub_nonneg.mpr hx1)]
  · simp only [sarea]
    nlinarith only [mul_nonneg hf.le (sub_nonneg.mpr hy1), hfc, xC]
  · simp only [sarea]
    nlinarith only [yD, mul_nonneg (sub_nonneg.mpr hdh) (sub_nonneg.mpr hx1)]
  · simp only [sarea]
    nlinarith only [xC, mul_nonneg (sub_nonneg.mpr hfc) hy0]

theorem leftSigns (hA : C1Anchors h c d f) {V : Point} (hV : V ∈ unitSquare)
    (hI : InCell h c d f V .left) : LeftSigns h c d f V := by
  obtain ⟨hHC, hHF, hCD, hDF, hOD, hOF, hHD, hCF⟩ :=
    rightSigns (anchors_transpose hA) (unitSquare_transpose hV) (inCell_transpose hI)
  simp only [transpose, sarea] at hHC hHF hCD hDF hOD hOF hHD hCF
  constructor <;> simp only [sarea]
  · linarith only [hHC]
  · linarith only [hCD]
  · linarith only [hHF]
  · linarith only [hDF]
  · linarith only [hOF]
  · linarith only [hOD]
  · linarith only [hCF]
  · linarith only [hHD]

theorem lower_extra_signs (hA : C1Anchors h c d f) {V : Point} (hI : InCell h c d f V .lower) :
    sarea H C V < 0 ∧ sarea H F V < 0 ∧ 0 < sarea C D V ∧
      0 < sarea D F V ∧ sarea H D V < 0 ∧ 0 < sarea C F V := by
  let S : Set Point := {O, C, H}
  have hm : V ∈ convexHull ℝ S := mem_convexHull_of_inTriangle hI
  have a := anchorSigns hA
  have carry {A B : Point} (g₀ : sarea A B O < 0) (g₁ : sarea A B C ≤ 0)
      (g₂ : sarea A B H ≤ 0) : sarea A B V < 0 := by
    obtain ⟨u, v, w, hu, hv, hw, hsum, eq⟩ := exists_bary_of_mem_convexHull hm
    have hC : 0 < sarea C H V := hI.2.1
    have eqC : sarea C H V = u * sarea O C H := by
      rw [eq]
      simp only [sarea]
      linear_combination -(c*h) * hsum
    have u₀ := pos_of_mul_pos_left (show 0 < u * sarea O C H by rwa [← eqC])
      (by rw [sarea_swap₂₃]; exact neg_nonneg.mpr a.ohc.le)
    have eV : sarea A B V = u * sarea A B O + v * sarea A B C + w * sarea A B H := by
      rw [eq]
      simp only [sarea]
      linear_combination ((B.1 - A.1)*A.2 - (B.2 - A.2)*A.1) * hsum
    rw [eV]
    linarith only [mul_neg_of_pos_of_neg u₀ g₀, mul_nonpos_of_nonneg_of_nonpos hv g₁,
      mul_nonpos_of_nonneg_of_nonpos hw g₂]
  have carry' {A B : Point} (g₀ : 0 < sarea A B O) (g₁ : 0 ≤ sarea A B C)
      (g₂ : 0 ≤ sarea A B H) : 0 < sarea A B V := by
    rw [sarea_swap₁₂, neg_pos]
    apply carry <;> rw [sarea_swap₁₂]
    · exact neg_neg_of_pos g₀
    · exact neg_nonpos.mpr g₁
    · exact neg_nonpos.mpr g₂
  refine ⟨?_, carry ?_ ?_ ?_, carry' ?_ ?_ ?_, carry' ?_ ?_ ?_, carry ?_ ?_ ?_, carry' ?_ ?_ ?_⟩
  · rw [sarea_swap₁₂]; exact neg_neg_of_pos hI.2.1
  · rw [sarea_cycle]; exact a.ohf
  · rw [sarea_swap₂₃]; exact neg_nonpos.mpr a.hcf.le
  · simp [sarea_self₁₃]
  · rw [sarea_cycle]; exact a.ocd
  · simp [sarea_self₁₃]
  · rw [sarea_cycle]; exact a.hcd.le
  · rw [sarea_cycle]; exact a.odf
  · rw [sarea_cycle]; exact a.cdf.le
  · rw [sarea_cycle]; exact a.hdf.le
  · rw [sarea_cycle]; exact a.ohd
  · rw [sarea_swap₂₃]; exact neg_nonpos.mpr a.hcd.le
  · simp [sarea_self₁₃]
  · rw [sarea_cycle]; exact a.ocf
  · simp [sarea_self₁₃]
  · rw [sarea_cycle]; exact a.hcf.le

/-- The two inner cells lie in the hull of the five anchors. -/
theorem anchor_hull (hA : C1Anchors h c d f) {V : Point}
    (hI : InCell h c d f V .lower ∨ InCell h c d f V .central) :
    V ∈ convexHull ℝ ({O,H,C,D,F} : Set Point) := by
  have a := anchorSigns hA
  rcases hI with hI | hI
  · apply (convexHull_mono (?_ : ({O,C,H} : Set Point) ⊆ {O,H,C,D,F}))
      (mem_convexHull_of_inTriangle hI)
    intro T hT
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT ⊢
    tauto
  rcases le_or_gt (sarea H D V) 0 with hd | hd
  · have hm : V ∈ convexHull ℝ ({H,C,D} : Set Point) := by
      apply mem_convexHull_of_sarea a.hcd hI.2.1.le _ hI.1.le
      rw [sarea_swap₁₂]
      exact neg_nonneg.mpr hd
    apply (convexHull_mono (?_ : ({H,C,D} : Set Point) ⊆ {O,H,C,D,F})) hm
    intro T hT
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT ⊢
    tauto
  · have hm := mem_convexHull_of_sarea a.hdf hI.2.2.1.le hI.2.2.2.le hd.le
    apply (convexHull_mono (?_ : ({H,D,F} : Set Point) ⊆ {O,H,C,D,F})) hm
    intro T hT
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT ⊢
    tauto

end

end Heilbronn.Ten.OneCorner.SidePairOppositeCentral
