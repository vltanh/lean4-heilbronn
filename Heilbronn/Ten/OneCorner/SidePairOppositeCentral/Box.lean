module

public import Heilbronn.Ten.OneCorner.SidePairOppositeTop
public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.Tables

/-!
# Coordinate bounds for the opposite side cap and central alternatives

Section 1 of C1_SIDE_PAIR_OPPOSITE_CENTRAL.md. The inner right point is
inside two actual triangles. The four affine bounds use its barycentric
coefficients in the smaller right triangle.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.SidePairOppositeCentral

open Nine.OppositeCorners (abs_sarea_ge ge_of_abs_ge le_neg_of_abs_ge)

local notation "s" => (93 / 1000 : ℝ)

/-- The row's physical point cloud in its printed label order. -/
def cloud (x : ℕ → ℝ) (i : Fin 10) : Point := physicalPoint x i.val

/-- The exact geometry before deriving the coordinate box and the initial row signs. -/
structure Placement (lowerPoint : Bool) (x : ℕ → ℝ) : Prop where
  tail : ∀ i, 14 ≤ i → x i = 0
  anchors : C1Anchors (x 0) (x 1) (x 2) (x 3)
  inSquare : ∀ i, cloud x i ∈ unitSquare
  minArea : 93 / 2000 ≤ minTriangleArea (cloud x)
  yCell : InCell (x 0) (x 1) (x 2) (x 3) (cloud x 5) (if lowerPoint then .lower else .central)
  zCell : InCell (x 0) (x 1) (x 2) (x 3) (cloud x 6) .central
  pCell : InCell (x 0) (x 1) (x 2) (x 3) (cloud x 7) .right
  qCell : InCell (x 0) (x 1) (x 2) (x 3) (cloud x 8) .right
  rCell : InCell (x 0) (x 1) (x 2) (x 3) (cloud x 9) .left
  qInDCP : InTriangle (cloud x 8) (cloud x 3) (cloud x 2) (cloud x 7)
  qInDOP : InTriangle (cloud x 8) (cloud x 3) (cloud x 0) (cloud x 7)
  outerArea : 3 * (93 / 1000) ≤ sarea (cloud x 3) (cloud x 2) (cloud x 7)
  dLower : 347 / 500 < x 2
  dUpper : x 2 ≤ 907 / 1000
  rightCost : (93 / 1000) * (1 + 2 * x 1) ≤ x 2 * x 1 * (1 - x 1)
  innerCost : 93 / 1000 ≤ x 1 * x 2 * (x 10 - x 1)
  leftCost : 93 / 1000 ≤ x 3 * x 0 * (1 - x 0)
  leftEdge : 93 / 1000 ≤ x 0 * x 3 * (x 13 - x 0)

/-- Formula for the minimum-area premise in its doubled form. -/
theorem Placement.doubled {lowerPoint : Bool} {x : ℕ → ℝ} (p : Placement lowerPoint x) :
    (93 / 1000 : ℝ) / 2 ≤ minTriangleArea (cloud x) := by linarith only [p.minArea]

/-- Both coordinates of every free point are bounded by its actual OH
and OC triangle clearances. -/
theorem Placement.coordinate_clearance {lowerPoint : Bool} {x : ℕ → ℝ} (p : Placement lowerPoint x)
    {i : Fin 10} (hi : 5 ≤ i.val) :
    93 / 1000 ≤ x 0 * (cloud x i).1 ∧ 93 / 1000 ≤ x 1 * (cloud x i).2 := by
  have ne0 : (0 : Fin 10) ≠ i := by rintro rfl; omega
  have ne1 : (1 : Fin 10) ≠ i := by rintro rfl; omega
  have ne2 : (2 : Fin 10) ≠ i := by rintro rfl; omega
  have h0 := p.anchors.1.trans_le p.anchors.2.1
  have c0 := p.anchors.2.2.2.1.trans_le p.anchors.2.2.2.2.1
  have hX := p.inSquare i
  have e1 : sarea (cloud x 1) (cloud x 0) (cloud x i) = x 0 * (cloud x i).1 := by simp [cloud, physicalPoint, sarea]
  have e2 : sarea (cloud x 0) (cloud x 2) (cloud x i) = x 1 * (cloud x i).2 := by simp [cloud, physicalPoint, sarea]
  have hX1 := abs_sarea_ge p.doubled 1 0 i (by decide) ne0 ne1
  have hX2 := abs_sarea_ge p.doubled 0 2 i (by decide) ne2 ne0
  rw [e1, abs_of_nonneg (mul_nonneg h0.le hX.1)] at hX1
  rw [e2, abs_of_nonneg (mul_nonneg c0.le hX.2.2.1)] at hX2
  exact ⟨hX1, hX2⟩

theorem central_caps {h c d f : ℝ} {T : Point}
    (hA : C1Anchors h c d f) (hT : T ∈ unitSquare)
    (ha : s ≤ sarea (c, 0) (1, d) T) (hb : s ≤ sarea (1, d) (f, 1) T)
    (hc : s ≤ -sarea (0, h) (f, 1) T) :
    T.1 ≤ 907 / 1000 ∧ T.2 ≤ 907 / 1000 := by
  obtain ⟨hd, hdh, hh, hf, hfc, hC⟩ := hA
  have h₁ : 0 < 1 - f := sub_pos.mpr (hfc.trans_lt hC)
  have h₂ : 0 < 1 - d := sub_pos.mpr (hdh.trans_lt hh)
  have eX : (1 - f) * sarea (c, 0) (1, d) T + (1 - c) * sarea (1, d) (f, 1) T =
      sarea (c, 0) (1, d) (f, 1) * (1 - T.1) := by unfold sarea; ring
  have eY : (1 - d) * (-sarea (0, h) (f, 1) T) + (1 - h) * sarea (1, d) (f, 1) T =
      sarea (0, h) (1, d) (f, 1) * (1 - T.2) := by unfold sarea; ring
  have hCD : sarea (c, 0) (1, d) (f, 1) ≤ 1 - f := by
    unfold sarea
    nlinarith only [mul_nonneg (sub_nonneg.mpr hfc) h₂.le]
  have hHD : sarea (0, h) (1, d) (f, 1) ≤ 1 - d := by
    unfold sarea
    nlinarith only [mul_nonneg (sub_nonneg.mpr hdh) h₁.le]
  have hDf := mul_le_mul_of_nonneg_right hCD (sub_nonneg.mpr hT.2.1)
  have hDh := mul_le_mul_of_nonneg_right hHD (sub_nonneg.mpr hT.2.2.2)
  have hx : (1 - f) * s ≤ (1 - f) * (1 - T.1) := by
    nlinarith only [eX, hDf, mul_le_mul_of_nonneg_left ha h₁.le,
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hC.le),
      mul_nonneg (sub_nonneg.mpr hC.le) (by norm_num : 0 ≤ s)]
  have hy : (1 - d) * s ≤ (1 - d) * (1 - T.2) := by
    nlinarith only [eY, hDh, mul_le_mul_of_nonneg_left hc h₂.le,
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hh.le),
      mul_nonneg (sub_nonneg.mpr hh.le) (by norm_num : 0 ≤ s)]
  exact ⟨by have hx' := le_of_mul_le_mul_left hx h₁; linarith only [hx'],
    by have hy' := le_of_mul_le_mul_left hy h₂; linarith only [hy']⟩

/-- A central point is bounded away from the upper and right sides. -/
theorem Placement.central_bounds {lowerPoint : Bool} {x : ℕ → ℝ} (p : Placement lowerPoint x)
    (i : Fin 10) (hi : 5 ≤ i.val)
    (hI : InCell (x 0) (x 1) (x 2) (x 3) (cloud x i) .central) :
    (cloud x i).1 ≤ 907 / 1000 ∧ (cloud x i).2 ≤ 907 / 1000 := by
  have hne (a : Fin 10) (ha : a.val < 5) : a ≠ i := by rintro rfl; omega
  have h₁ := abs_sarea_ge p.doubled 2 3 i (by decide) (hne 3 (by decide)) (hne 2 (by decide))
  have h₂ := abs_sarea_ge p.doubled 3 4 i (by decide) (hne 4 (by decide)) (hne 3 (by decide))
  have h₃ := abs_sarea_ge p.doubled 4 1 i (by decide) (hne 1 (by decide)) (hne 4 (by decide))
  have e : sarea (cloud x 1) (cloud x 4) (cloud x i) =
      -sarea (cloud x 4) (cloud x 1) (cloud x i) := sarea_swap₁₂ _ _ _
  exact central_caps p.anchors (p.inSquare i) (ge_of_abs_ge h₁ hI.2.1.le)
    (ge_of_abs_ge h₂ hI.2.2.1.le) (by
      change s ≤ -sarea (cloud x 1) (cloud x 4) (cloud x i)
      rw [e, neg_neg]
      exact ge_of_abs_ge h₃ hI.2.2.2.le)

private theorem inner_affine {d c : ℝ} {P Q : Point}
    (hD : 0 ≤ d) (hC1 : c ≤ 1)
    (hx : c ≤ P.1) (hx₁ : P.1 ≤ 1) (hy : 0 ≤ P.2) (hy₁ : P.2 ≤ d)
    (hPos : 0 < sarea (1, d) (c, 0) P)
    (hS : sarea (1, d) (c, 0) P ≤ 4 * s)
    (h₁ : s ≤ sarea (1, d) (c, 0) Q)
    (h₂ : s ≤ sarea (c, 0) P Q)
    (h₃ : s ≤ sarea P (1, d) Q) :
    2 * c + 1 + P.1 ≤ 4 * Q.1 ∧ 4 * Q.1 ≤ 2 + c + P.1 ∧
      d + P.2 ≤ 4 * Q.2 ∧ 4 * Q.2 ≤ 2 * d + P.2 := by
  let S := sarea (1, d) (c, 0) P
  let A := 4 * sarea (c, 0) P Q - S
  let B := 4 * sarea P (1, d) Q - S
  let C := 4 * sarea (1, d) (c, 0) Q - S
  have hA : 0 ≤ A := by dsimp [A, S]; linarith only [hS, h₂]
  have hB : 0 ≤ B := by dsimp [B, S]; linarith only [hS, h₃]
  have hC' : 0 ≤ C := by dsimp [C, S]; linarith only [hS, h₁]
  have hSum : A + B + C = S := by dsimp [A, B, C, S]; unfold sarea; ring
  have eX : S * (4 * Q.1 - (1 + c + P.1)) = A + B * c + C * P.1 := by
    dsimp [A, B, C, S]
    unfold sarea
    ring
  have eY : S * (4 * Q.2 - (d + P.2)) = A * d + C * P.2 := by
    dsimp [A, C, S]
    unfold sarea
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs := mul_le_mul_of_nonneg_left hC1 hA
    have ht := mul_le_mul_of_nonneg_left hx hC'
    have he : S * (2 * c + 1 + P.1) ≤ S * (4 * Q.1) := by
      nlinarith only [eX, hs, ht, congrArg (fun z : ℝ => c * z) hSum]
    exact le_of_mul_le_mul_left he hPos
  · have hs := mul_le_mul_of_nonneg_left hC1 hB
    have ht := mul_le_mul_of_nonneg_left hx₁ hC'
    have he : S * (4 * Q.1) ≤ S * (2 + c + P.1) := by nlinarith only [eX, hSum, hs, ht]
    exact le_of_mul_le_mul_left he hPos
  · have he : S * (d + P.2) ≤ S * (4 * Q.2) := by
      nlinarith only [eY, mul_nonneg hA hD, mul_nonneg hC' hy]
    exact le_of_mul_le_mul_left he hPos
  · have hs := mul_le_mul_of_nonneg_left hy₁ hC'
    have he : S * (4 * Q.2) ≤ S * (2 * d + P.2) := by
      nlinarith only [eY, congrArg (fun z : ℝ => d * z) hSum, hs, mul_nonneg hB hD]
    exact le_of_mul_le_mul_left he hPos

/-- The four affine inequalities from the support triangle for Q. -/
def InnerAffine (x : ℕ → ℝ) : Prop :=
  2 * x 1 + 1 + x 8 ≤ 4 * x 10 ∧ 4 * x 10 ≤ 2 + x 1 + x 8 ∧
    x 2 + x 9 ≤ 4 * x 11 ∧ 4 * x 11 ≤ 2 * x 2 + x 9

private theorem lower_caps {h c d f : ℝ} {P : Point}
    (hA : C1Anchors h c d f) (hP : P ∈ unitSquare)
    (hh : h ≤ 79 / 100) (hc : c ≤ 56 / 100)
    (hclear : s ≤ -sarea (0, h) (c, 0) P) :
    P.1 ≤ 443 / 1000 ∧ P.2 ≤ 624 / 1000 := by
  have h₀ := hA.1.trans_le hA.2.1
  have c₀ := hA.2.2.2.1.trans_le hA.2.2.2.2.1
  have he : -sarea (0, h) (c, 0) P = h * c - h * P.1 - c * P.2 := by unfold sarea; ring
  rw [he] at hclear
  constructor
  · by_contra! hn
    have hnon : 0 ≤ c - P.1 := by
      apply nonneg_of_mul_nonneg_right _ h₀
      have hn := mul_nonneg c₀.le hP.2.2.1
      nlinarith only [hn, hclear]
    have hb := mul_le_mul hh (show c - P.1 ≤ 117 / 1000 by linarith only [hc, hn]) hnon (by norm_num)
    nlinarith only [hb, hclear, mul_nonneg c₀.le hP.2.2.1]
  · by_contra! hn
    have hnon : 0 ≤ h - P.2 := by
      apply nonneg_of_mul_nonneg_right _ c₀
      have hn := mul_nonneg h₀.le hP.1
      nlinarith only [hn, hclear]
    have hb := mul_le_mul hc (show h - P.2 ≤ 166 / 1000 by linarith only [hh, hn]) hnon (by norm_num)
    nlinarith only [hb, hclear, mul_nonneg h₀.le hP.1]

/-- The exact side support and same-side occupancy give the printed
coordinate box and the inner-point affine inequalities. -/
theorem Placement.box_and_affine {lowerPoint : Bool} {x : ℕ → ℝ} (p : Placement lowerPoint x) :
    Box lowerPoint x ∧ InnerAffine x := by
  let h := x 0
  let c := x 1
  let d := x 2
  let f := x 3
  let Y := cloud x 5
  let Z := cloud x 6
  let P := cloud x 7
  let Q := cloud x 8
  let R := cloud x 9
  have hA : C1Anchors h c d f := p.anchors
  obtain ⟨hd₀, hdh, hh₁, hf₀, hfc, hc₁⟩ := hA
  have hA : C1Anchors h c d f := p.anchors
  obtain ⟨hdLo, hhHi, hfLo, hcHi⟩ := narrow_side_anchors hA p.dLower p.dUpper p.rightCost p.leftCost
  have hhLo := (hdLo.trans_le hdh).le
  have hdHi := hdh.trans hhHi.le
  have hfHi := hfc.trans hcHi.le
  have hcLo := hfLo.le.trans hfc
  have hP := p.inSquare 7
  have hR := p.inSquare 9
  have hQ := p.inSquare 8
  have hxys (i : Fin 10) (hi : 5 ≤ i.val) :
      117 / 1000 ≤ (cloud x i).1 ∧ 166 / 1000 ≤ (cloud x i).2 := by
    obtain ⟨hx, hy⟩ := p.coordinate_clearance hi
    have hs := p.inSquare i
    constructor
    · by_contra! hn
      have hp := mul_le_mul hhHi.le hn.le hs.1 (by norm_num : (0 : ℝ) ≤ 79 / 100)
      linarith only [hx, hp]
    · by_contra! hn
      have hp := mul_le_mul hcHi.le hn.le hs.2.2.1 (by norm_num : (0 : ℝ) ≤ 56 / 100)
      linarith only [hy, hp]
  have hpC : 3 * s ≤ d * (P.1 - c) - (1 - c) * P.2 := by
    have hp := p.outerArea
    change 3 * s ≤ sarea (1, d) (c, 0) P at hp
    unfold sarea at hp
    nlinarith only [hp]
  have hPD : P.2 < d := (right_point_coordinates hA hP p.pCell).1
  have hPx : c ≤ P.1 := by
    have hw := mul_nonneg (sub_nonneg.mpr hc₁.le) hP.2.2.1
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hd₀
    nlinarith only [hpC, hw]
  have hParea : sarea (1, d) (c, 0) P ≤ (1 - c) * (d - P.2) := by
    unfold sarea
    nlinarith only [mul_nonneg hd₀.le (sub_nonneg.mpr hP.2.1)]
  have hPcap : 3 * s ≤ (1 - c) * (d - P.2) := p.outerArea.trans hParea
  obtain ⟨hPX, hPY⟩ := right_outer_position hd₀ hcLo hdHi hcHi.le hP.2.2.1 hpC
    (p.coordinate_clearance (i := 7) (by decide)).2
  have hPY' : P.2 ≤ 283 / 1000 := by
    by_contra! hn
    have he := mul_le_mul (show 1 - c ≤ 55 / 100 by linarith only [hcLo])
      (show d - P.2 ≤ 507 / 1000 by linarith only [hdHi, hn]) (sub_nonneg.mpr hPD.le) (by norm_num)
    linarith only [he, hPcap]
  obtain ⟨hRX, hRY⟩ := left_position hhLo hhHi.le hfHi hf₀ hR.1
    (p.coordinate_clearance (i := 9) (by decide)).1 p.leftEdge
  have hRclear : s ≤ sarea (0, h) (f, 1) R := by
    have hAbs := abs_sarea_ge p.doubled 1 4 9
    change s ≤ |sarea (0, h) (f, 1) R| at hAbs
    apply ge_of_abs_ge hAbs
    rw [sarea_swap₁₂]
    exact neg_nonneg.mpr p.rCell.le
  have hRf : R.1 ≤ f := by
    have hr := (right_point_coordinates (anchors_transpose hA) (unitSquare_transpose hR)
      (inCell_transpose p.rCell)).1
    exact hr.le
  have hRX' : R.1 ≤ 24 / 100 := by
    by_contra! hn
    have hb : s ≤ (1 - h) * (f - R.1) := by
      unfold sarea at hRclear
      nlinarith only [hRclear, mul_nonneg hf₀.le (sub_nonneg.mpr hR.2.2.2)]
    have he := mul_le_mul (show 1 - h ≤ 29 / 100 by linarith only [hhLo])
      (show f - R.1 ≤ 32 / 100 by linarith only [hfHi, hn]) (sub_nonneg.mpr hRf) (by norm_num)
    linarith only [he, hb]
  have hPa : sarea (1, d) (c, 0) P ≤ 4 * s := by
    have hb := mul_le_mul (show 1 - c ≤ 55 / 100 by linarith only [hcLo])
      (show d - P.2 ≤ 624 / 1000 by linarith only [hdHi, hPY]) (sub_nonneg.mpr hPD.le) (by norm_num)
    linarith only [hb, hParea]
  have hA₁ : s ≤ sarea (1, d) (c, 0) Q :=
    ge_of_abs_ge (abs_sarea_ge p.doubled 3 2 8) p.qInDCP.1.le
  have hA₂ : s ≤ sarea (c, 0) P Q :=
    ge_of_abs_ge (abs_sarea_ge p.doubled 2 7 8) p.qInDCP.2.1.le
  have hA₃ : s ≤ sarea P (1, d) Q :=
    ge_of_abs_ge (abs_sarea_ge p.doubled 7 3 8) p.qInDCP.2.2.le
  have haff : InnerAffine x :=
    inner_affine hd₀.le hc₁.le hPx hP.2.1 hP.2.2.1 hPD.le
      ((by norm_num : (0 : ℝ) < 3 * s).trans_le p.outerArea) hPa hA₁ hA₂ hA₃
  have hQx : 711 / 1000 ≤ Q.1 := by
    by_contra! hn
    have he : s ≤ c * d * (Q.1 - c) := p.innerCost
    have hnon : 0 ≤ Q.1 - c := by
      apply nonneg_of_mul_nonneg_right _ (mul_pos (hf₀.trans_le hfc) hd₀)
      linarith only [he]
    have h₁ := mul_le_mul_of_nonneg_right hdHi hnon
    have h₂ := mul_le_mul_of_nonneg_left h₁ (hf₀.trans_le hfc).le
    have h₃ := mul_le_mul_of_nonneg_left (sub_le_sub_right hn.le c) (show 0 ≤ (79 / 100) * c by positivity)
    have hC : s ≤ (79 / 100) * c * (711 / 1000 - c) := by nlinarith only [h₂, h₃, he]
    have hl := mul_nonneg (sub_nonneg.mpr hcLo) (show 0 ≤ c + 45 / 100 - 711 / 1000 by linarith only [hcLo])
    nlinarith only [hC, hl]
  have hQU : Q.1 ≤ 89 / 100 := by
    have hz := haff.2.1
    change 4 * Q.1 ≤ 2 + c + P.1 at hz
    linarith only [hz, hcHi, hP.2.1]
  have hQY : 219 / 1000 ≤ Q.2 := by
    have hz := haff.2.2.1
    change d + P.2 ≤ 4 * Q.2 at hz
    linarith only [hz, hdLo, hPY]
  have hQV : Q.2 ≤ 466 / 1000 := by
    have hz := haff.2.2.2
    change 4 * Q.2 ≤ 2 * d + P.2 at hz
    linarith only [hz, hdHi, hPY']
  have hZ := p.central_bounds 6 (by decide) p.zCell
  have hY : Y.1 ≤ (if lowerPoint then (443 / 1000 : ℝ) else 907 / 1000) ∧
      Y.2 ≤ (if lowerPoint then (624 / 1000 : ℝ) else 907 / 1000) := by
    cases lowerPoint
    · exact p.central_bounds 5 (by decide) p.yCell
    · have hs := abs_sarea_ge p.doubled 1 2 5
      change s ≤ |sarea (0, h) (c, 0) Y| at hs
      have hneg : sarea (0, h) (c, 0) Y < 0 := by
        rw [sarea_swap₁₂]
        exact neg_neg_of_pos p.yCell.2.1
      rw [abs_of_neg hneg] at hs
      exact lower_caps hA (p.inSquare 5) hhHi.le hcHi.le hs
  refine ⟨?_, haff⟩
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  · norm_num [low, high]; exact ⟨hhLo, hhHi.le⟩
  · have hh : (45 / 100 : ℝ) ≤ x 1 ∧ x 1 ≤ 56 / 100 := ⟨hcLo, hcHi.le⟩
    norm_num [low, high] at hh ⊢
    exact hh
  · norm_num [low, high]; exact ⟨hdLo.le, hdHi⟩
  · have hh : (45 / 100 : ℝ) ≤ x 3 ∧ x 3 ≤ 56 / 100 := ⟨hfLo.le, hfHi⟩
    norm_num [low, high] at hh ⊢
    exact hh
  · cases lowerPoint <;> norm_num [low, high] at hY ⊢ <;> exact ⟨(hxys 5 (by decide)).1, hY.1⟩
  · have hb : (166 / 1000 : ℝ) ≤ x 5 := (hxys 5 (by decide)).2
    cases lowerPoint <;> norm_num [low, high] at hb hY ⊢ <;> exact ⟨hb, hY.2⟩
  · norm_num [low, high]; exact ⟨(hxys 6 (by decide)).1, hZ.1⟩
  · have hb : (166 / 1000 : ℝ) ≤ x 7 ∧ x 7 ≤ 907 / 1000 := ⟨(hxys 6 (by decide)).2, hZ.2⟩
    norm_num [low, high] at hb ⊢
    exact hb
  · norm_num [low, high]; exact ⟨hPX.le, hP.2.1⟩
  · have hb : (166 / 1000 : ℝ) ≤ x 9 ∧ x 9 ≤ 283 / 1000 := ⟨hPY.le, hPY'⟩
    norm_num [low, high] at hb ⊢
    exact hb
  · norm_num [low, high]; exact ⟨hQx, hQU⟩
  · have hb : (219 / 1000 : ℝ) ≤ x 11 ∧ x 11 ≤ 466 / 1000 := ⟨hQY, hQV⟩
    norm_num [low, high] at hb ⊢
    exact hb
  · have hb : (117 / 1000 : ℝ) ≤ x 12 ∧ x 12 ≤ 24 / 100 := ⟨hRX.le, hRX'⟩
    norm_num [low, high] at hb ⊢
    exact hb
  · norm_num [low, high]; exact ⟨hRY.le, hR.2.2.2⟩
  · rw [p.tail _ (by omega)]
    norm_num [low, high]

end Heilbronn.Ten.OneCorner.SidePairOppositeCentral
