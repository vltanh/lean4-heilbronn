module

public import Heilbronn.Ten.Corners.Endpoint

/-!
# The mixed I–II pair in one half-square

At the ten-point threshold, the I–II pair is possible only when the
cell-I point lies in the triangle of the central point and the left
support side. This uses the general nine-point mixed-pair estimate.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3TwoSide

open Nine.OppositeCorners

local notation "σ" => ((93 : ℝ) / 1000)
local notation "t" => ((93 : ℝ) / 2000)

private theorem mixed_cubic_pos {b : ℝ} (hb : 3 / 10 ≤ b) :
    0 < b ^ 3 - b ^ 2 + (3 * σ + σ ^ 2) * b - 2 * σ ^ 2 := by
  let z := b - 9 / 20
  have hz : 0 ≤ z + 3 / 20 := by dsimp [z]; linarith only [hb]
  have e : b ^ 3 - b ^ 2 + (3 * σ + σ ^ 2) * b - 2 * σ ^ 2 =
      z ^ 3 + (7 / 20) * z ^ 2 - (4851 / 1000000) * z + 15381 / 20000000 := by
    unfold z
    ring
  have hq := sq_nonneg (z - 4851 / 400000)
  have hc := mul_nonneg hz (sq_nonneg z)
  rw [e]
  nlinarith only [hq, hc]

/-- A cell-I point and a cell-II point of one supporting triangle force
the cell-I point into the smaller triangle AQH. -/
theorem cell_I_inside_AQH {h f : ℝ} (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    {P Q : Point} (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hmin : t ≤ minTriangleArea (halfSquareConfig h f P Q))
    (hPI : CellI h f P) (hQII : CellII h f Q) :
    InTriangle P (0, 0) Q (0, h) := by
  have hs : 0 < σ := by norm_num
  have hm : σ / 2 ≤ minTriangleArea (halfSquareConfig h f P Q) := by linarith only [hmin]
  have hmP := hm.trans (min_anchor_le h f P Q).1
  have hmQ := hm.trans (min_anchor_le h f P Q).2
  have hPC := Endpoint.in_AEH hh hh1 hf hf1 hP (by linarith only [hmP]) hPI.2.1
  have hQC := Endpoint.in_AEH hh hh1 hf hf1 hQ (by linarith only [hmQ]) hQII.2.1
  have hsub : t ≤ minTriangleArea ![(0, 0), (1, 1), (0, h), P, Q] :=
    min_sub hmin _ ![0, 1, 2, 4, 5] (by decide) (by decide)
      (fun i => by fin_cases i <;> rfl)
  have hb := two_ccw (by norm_num) hPC hQC hsub
  have hH : sarea (0, 0) (1, 1) (0, h) = h := by unfold sarea; ring
  rw [hH] at hb
  have lowH : (69 / 100 : ℝ) < h := by
    have hr : (173 / 100 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith only [hb, hr]
  have hF : 3 * σ ≤ h * f := AFH_bound hmP (inTri_AFH hh hh1 hf hf1 hs hP hmP hPI.1 hPI.2.2)
  have hab := abs_sarea_ge hm 1 2 3
  have e : sarea (1, 1) (0, h) (f, 1) = -((1 - h) * (1 - f)) := by unfold sarea; ring
  change σ ≤ |sarea (1, 1) (0, h) (f, 1)| at hab
  rw [e, abs_neg, abs_of_pos (mul_pos (sub_pos.mpr hh1) (sub_pos.mpr hf1))] at hab
  let b := 1 - f
  have b0 : 0 < b := sub_pos.mpr hf1
  have hbb : 3 / 10 ≤ b := by
    have hk := mul_le_mul_of_nonneg_right (show 1 - h ≤ 31 / 100 by linarith only [lowH]) b0.le
    change σ ≤ (1 - h) * b at hab
    linarith only [hab, hk]
  have hbh : b ≤ h := by
    by_contra! hneg
    have hfupper : f ≤ 1 - h := by dsimp [b] at hneg; linarith only [hneg]
    have hk := mul_le_mul_of_nonneg_left hfupper hh.le
    nlinarith only [hF, hk, sq_nonneg (h - 1 / 2)]
  obtain ⟨dA, dF, hn⟩ := pair_I_II_signs h f σ hh hh1 hf hf1 hs P Q hP hQ hm hPI hQII
  have hA := abs_sarea_ge hm 4 5 2
  have nH : sarea P Q (0, h) ≠ 0 := ne_zero_of_abs_ge hs hA
  have dH : 0 < sarea P Q (0, h) := by
    rcases nH.lt_or_gt with dH | dH
    · have hin : InTriangle P (0, h) Q (f, 1) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [sarea_cycle P (0, h) Q, sarea_swap₂₃ P Q (0, h)]
          exact neg_pos.mpr dH
        · rw [sarea_cycle P Q (f, 1)]
          exact dF
        · have e : sarea (f, 1) (0, h) P = -lineN h f P := by unfold lineN sarea; ring
          rw [e]
          exact neg_pos.mpr hPI.2.2
      have hmixed := (inTriangle_HFQ_bounds h f σ hh hh1 hf hf1 hs P Q hP hQ hm hQII hin hbh).2
      let k := b * (1 - b) - σ * (2 - b)
      have hK : 2 * σ * b ≤ h * k := by
        change σ * (2 * h + 2 * b - h * b) ≤ h * b * f at hmixed
        rw [show f = 1 - b by unfold b; ring] at hmixed
        linarith only [hmixed, show h * k = h * (b * (1 - b)) - h * (σ * (2 - b)) by unfold k; ring]
      have k0 : 0 ≤ k := by
        by_contra! hneg
        linarith only [hK, mul_pos (show 0 < 2 * σ by norm_num) b0, mul_neg_of_pos_of_neg hh hneg]
      have hhb : h * b ≤ b - σ := by change σ ≤ (1 - h) * b at hab; linarith only [hab]
      have hpoly : b ^ 3 - b ^ 2 + (3 * σ + σ ^ 2) * b - 2 * σ ^ 2 ≤ 0 := by
        have hmul := mul_le_mul_of_nonneg_right hK b0.le
        have hmul' := mul_le_mul_of_nonneg_right hhb k0
        dsimp only [k] at hmul hmul'
        linarith only [hmul, hmul']
      exact (not_le_of_gt (mixed_cubic_pos hbb) hpoly).elim
    · exact dH
  refine ⟨?_, ?_, hPC.2.2⟩
  · rw [sarea_swap₁₃ P Q (0, 0)]
    exact neg_pos.mpr dA
  · rw [sarea_cycle P Q (0, h)]
    exact dH

/-- The reflected III–II pair forces the cell-III point inside EFX. -/
theorem cell_III_inside_EFX {h f : ℝ} (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    {S X : Point} (hS : S ∈ halfSquare) (hX : X ∈ halfSquare)
    (hmin : t ≤ minTriangleArea (halfSquareConfig h f S X))
    (hSIII : CellIII h f S) (hXII : CellII h f X) :
    InTriangle S (1, 1) (f, 1) X := by
  obtain ⟨hSt, -, -, -, -, hSclass, -, hm⟩ := rho_symmetry h f S S X
  have hx := rho_symmetry h f X S X
  have h := cell_I_inside_AQH (h := 1 - f) (f := 1 - h) (by linarith only [hf1])
    (by linarith only [hf]) (by linarith only [hh1]) (by linarith only [hh])
    (hSt.2 hS) (hx.1.2 hX) (hm ▸ hmin) (hSclass.1 hSIII) (hx.2.2.2.2.2.2.1.1 hXII)
  rw [← rho_F f, ← show rho (1, 1) = (0, 0) by norm_num [rho]] at h
  refine ⟨?_, ?_, ?_⟩
  · have hh := h.2.2
    rw [sarea_rho, sarea_swap₁₂ (1, 1) (f, 1), neg_neg] at hh
    exact hh
  · have hh := h.2.1
    rw [sarea_rho, sarea_swap₁₂ (f, 1) X, neg_neg] at hh
    exact hh
  · have hh := h.1
    rw [sarea_rho, sarea_swap₁₂ X (1, 1), neg_neg] at hh
    exact hh

end Heilbronn.Ten.Corners.U3TwoSide
