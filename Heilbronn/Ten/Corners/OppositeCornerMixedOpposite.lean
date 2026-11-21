module

public import Heilbronn.Ten.Corners.OppositeCornerMixedCentral
public import Heilbronn.Ten.Corners.OppositeCornerMixedNormal
public import Heilbronn.Ten.Corners.OppositeCornerMixedReverse

/-!
# Opposite mixed halves

Sections 1–7 of `n10/hand/C2_OPPOSITE_MIXED.md`. In the normalized
orientation, the upper noncentral point is toward A and the lower
noncentral point toward E. The half-turn supplies every corresponding
bound from the opposite corner.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OppositeCorners

open Nine.OppositeCorners

private abbrev σ : ℝ := 93 / 1000

private theorem fan_three {S : Fin 10 → Point} {a b c p : Fin 10}
    (hm : σ / 2 ≤ minTriangleArea S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hap : a ≠ p) (hbp : b ≠ p) (hcp : c ≠ p)
    (hi : InTriangle (S p) (S a) (S b) (S c)) :
    3 * σ ≤ sarea (S a) (S b) (S c) :=
  three_le_of_inTriangle hi (abs_sarea_ge hm a b p hab hbp hap)
    (abs_sarea_ge hm b c p hbc hcp hbp) (abs_sarea_ge hm c a p hac.symm hap hcp)

private theorem other_outside_AHB {h b d f : ℝ} {W X Y Z : Point}
    (hh : 0 < h) (hb : 0 < b) (hSize : h * b < 34689 / 50000)
    (hC : IsC2 (c2Config h b d f W X Y Z))
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    {i j : Fin 10} (hi : 6 ≤ i.val) (hj : 6 ≤ j.val) (hij : i ≠ j)
    (hiT : InTriangle (c2Config h b d f W X Y Z i) (0, 0) (b, 0) (0, h)) :
    sarea (b, 0) (0, h) (c2Config h b d f W X Y Z j) < 0 := by
  let S := c2Config h b d f W X Y Z
  let Q := S j
  have hQ := square_of_isC2 hC j
  have hm' : σ / 2 ≤ minTriangleArea S := by dsimp [σ]; linarith only [hm]
  have hs : 0 < σ := by norm_num
  by_contra! hn
  have a₁ : σ ≤ |sarea (0, 0) (b, 0) Q| := abs_free hm' (a := 0) (b := 3) (by decide) (by decide) (by decide) hj
  have a₂ : σ ≤ |sarea (b, 0) (0, h) Q| := abs_free hm' (a := 3) (b := 2) (by decide) (by decide) (by decide) hj
  have a₃ : σ ≤ |sarea (0, h) (0, 0) Q| := abs_free hm' (a := 2) (b := 0) (by decide) (by decide) (by decide) hj
  have e₁ : sarea (0, 0) (b, 0) Q = b * Q.2 := by simp [sarea]
  have e₃ : sarea (0, h) (0, 0) Q = h * Q.1 := by simp [sarea]
  have hT : InTriangle Q (0, 0) (b, 0) (0, h) :=
    ⟨hs.trans_le (ge_of_abs_ge a₁ (by rw [e₁]; exact mul_nonneg hb.le hQ.2.2.1)),
      hs.trans_le (ge_of_abs_ge a₂ hn),
      hs.trans_le (ge_of_abs_ge a₃ (by rw [e₃]; exact mul_nonneg hh.le hQ.1))⟩
  have hsub : 93 / 2000 ≤ minTriangleArea ![(0, 0), (b, 0), (0, h), S i, Q] := by
    obtain ⟨hi₀, _, hi₂, hi₃, _, _⟩ := free_ne_anchors hi
    obtain ⟨hj₀, _, hj₂, hj₃, _, _⟩ := free_ne_anchors hj
    exact hm.trans (Heilbronn.Nine.OppositeCorners.min_sub S 0 3 2 i j
      (injective_five (by decide) (by decide) hi₀.symm hj₀.symm (by decide)
        hi₃.symm hj₃.symm hi₂.symm hj₂.symm hij))
  apply two_small_false hiT hT _ hsub
  simpa [sarea, mul_comm] using hSize

private theorem across_H_pos {h b : ℝ} {P Q : Point}
    (hh : 0 < h) (hb : 0 < b) (hp : P ∈ unitSquare)
    (hT : InTriangle P (0, 0) (b, 0) (0, h)) (hout : sarea (b, 0) (0, h) Q < 0)
    (hba : Q.2 < Q.1) : 0 < sarea (0, h) P Q := by
  have he : (h + b) * sarea (0, h) P Q =
      (h + Q.1 - Q.2) * sarea (b, 0) (0, h) P +
        (h - P.2 + P.1) * (-sarea (b, 0) (0, h) Q) := by unfold sarea; ring
  have hpC : 0 < h * b - h * P.1 - b * P.2 := by
    have hP := hT.2.1
    unfold sarea at hP
    nlinarith only [hP]
  have hPy : P.2 < h := by
    by_contra! hn
    nlinarith only [hpC, mul_nonneg hh.le hp.1, mul_le_mul_of_nonneg_left hn hb.le]
  have h₁ : 0 < h + Q.1 - Q.2 := by linarith only [hh, hba]
  have h₂ : 0 < h - P.2 + P.1 := by linarith only [hPy, hp.1]
  have hm : 0 < (h + b) * sarea (0, h) P Q := by
    rw [he]
    exact add_pos (mul_pos h₁ hT.2.1) (mul_pos h₂ (neg_pos.mpr hout))
  exact pos_of_mul_pos_right hm (add_nonneg hh.le hb.le)

private structure UpperMixedGeometry (S : Fin 10 → Point) (h b f : ℝ) (p q r : Fin 10) where
  corner : InTriangle (S p) (0, 0) (b, 0) (0, h)
  sameFan : InTriangle (S p) (0, 0) (S q) (0, h)
  crossFan : InTriangle (S p) (0, 0) (S r) (0, h)
  qOutside : sarea (b, 0) (0, h) (S q) < 0
  rOutside : sarea (b, 0) (0, h) (S r) < 0
  qClearance : 3 * σ ≤ h * (S q).1
  rClearance : 3 * σ ≤ h * (S r).1
  crossB : sarea (b, 0) (S p) (S r) < 0
  pXClearance : σ ≤ h * (S p).1
  pFClearance : σ ≤ f * (S p).2 - (S p).1
  qFClearance : σ ≤ (S q).1 - f * (S q).2
  qKClearance : σ ≤ h * (1 - (S q).1) - ((S q).2 - (S q).1)
  qDiagonal : σ ≤ (S q).2 - (S q).1
  qLeft : 0 < (S q).1
  qTop : 0 < 1 - (S q).2
  pairESigns : (sarea (S p) (S q) (1, 1) < 0) ∨ 0 < sarea (S p) (S q) (1, 1)

private theorem mixed_upper_geometry {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC : IsC2 (c2Config h b d f W X Y Z))
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    (hhc : h ≤ 89 / 100) (hbA : b ≤ 69 / 100)
    {p q r : Fin 10} (hp : 6 ≤ p.val) (hq : 6 ≤ q.val) (hr : 6 ≤ r.val)
    (hpq : p ≠ q) (hpr : p ≠ r)
    (hpU : (c2Config h b d f W X Y Z p).1 < (c2Config h b d f W X Y Z p).2)
    (hrL : (c2Config h b d f W X Y Z r).2 < (c2Config h b d f W X Y Z r).1)
    (hpS : c2Config h b d f W X Y Z p ∈ halfSquare)
    (hqS : c2Config h b d f W X Y Z q ∈ halfSquare)
    (hpI : CellI h f (c2Config h b d f W X Y Z p))
    (hqII : CellII h f (c2Config h b d f W X Y Z q))
    (hmPair : 93 / 2000 ≤ minTriangleArea (halfSquareConfig h f
      (c2Config h b d f W X Y Z p) (c2Config h b d f W X Y Z q))) :
    Nonempty (UpperMixedGeometry (c2Config h b d f W X Y Z) h b f p q r) := by
  let S := c2Config h b d f W X Y Z
  let P := S p
  let Q := S q
  let R := S r
  have hP := square_of_isC2 hC p
  have hR := square_of_isC2 hC r
  obtain ⟨hd, hdh, hh, hf, hfb, hb⟩ := hA
  have h₀ := hd.trans_le hdh
  have b₀ := hf.trans_le hfb
  have f₁ := hfb.trans_lt hb
  have hs : 0 < σ := by norm_num
  have hm' : σ / 2 ≤ minTriangleArea S := by dsimp [σ]; linarith only [hm]
  have hmp : σ / 2 ≤ minTriangleArea (halfSquareConfig h f P Q) := by dsimp [σ]; linarith only [hmPair]
  have hB : σ ≤ |sarea (b, 0) (0, h) P| :=
    abs_free hm' (a := 3) (b := 2) (by decide) (by decide) (by decide) hp
  have hPin := universal_mixed_noncentral_in_AHB h₀ hh hhc hf f₁ hfb hpS hqS hmPair hpI hqII hB
  have hSize : h * b < 34689 / 50000 := by
    have h := mul_le_mul hhc hbA b₀.le (by norm_num : (0 : ℝ) ≤ 89 / 100)
    linarith only [h]
  have hQout := other_outside_AHB h₀ b₀ hSize hC hm hp hq hpq hPin
  have hRout := other_outside_AHB h₀ b₀ hSize hC hm hp hr hpr hPin
  obtain ⟨_, hpX, _, hpF, _, _, _, _⟩ :=
    anchor_area_bounds h f σ h₀ hh hf f₁ hs P hpS (hmp.trans (min_anchor_le h f P Q).1)
  obtain ⟨hqD, hqX, hqY, hqF, hqK, _, _, _⟩ :=
    anchor_area_bounds h f σ h₀ hh hf f₁ hs Q hqS (hmp.trans (min_anchor_le h f P Q).2)
  have hpF' : σ ≤ f * P.2 - P.1 := by simpa [lineL, sarea] using ge_of_abs_ge hpF hpI.1.le
  have hqF' : σ ≤ Q.1 - f * Q.2 := by
    have h := le_neg_of_abs_ge hqF hqII.1.le
    unfold lineL sarea at h
    linarith only [h]
  have hqK' := ge_of_abs_ge hqK hqII.2.1.le
  rw [(lineL_lineK_lineN_eq h f Q).2.1] at hqK'
  have hqX' : 0 < Q.1 := pos_of_mul_pos_right (hs.trans_le hqX) h₀.le
  have hqY' : 0 < 1 - Q.2 :=
    pos_of_mul_pos_right (hs.trans_le hqY) (sub_nonneg.mpr f₁.le)
  obtain ⟨dA, _, _⟩ := pair_I_II_signs h f σ h₀ hh hf f₁ hs P Q hpS hqS hmp hpI hqII
  obtain ⟨dH, dE⟩ := mixed_half_orientations h₀ hh hf f₁ hhc hpS hqS hmPair hpI hqII
  have hAH : 0 < sarea (0, h) (0, 0) P := hPin.2.2
  have hFanQ : InTriangle P (0, 0) Q (0, h) := by
    refine ⟨?_, ?_, hAH⟩
    · rw [← sarea_cycle, sarea_swap₁₂]; exact neg_pos.mpr dA
    · rwa [sarea_cycle]
  have hD := cross_A_neg (positive_x_in_AHB h₀ hPin) hpU hR.2.2.1 hrL
  have hH := across_H_pos h₀ b₀ hP hPin hRout hrL
  have hFanR : InTriangle P (0, 0) R (0, h) := by
    refine ⟨?_, ?_, hAH⟩
    · rw [sarea_swap₂₃]; exact neg_pos.mpr hD
    · rwa [← sarea_cycle]
  obtain ⟨hp₀, _, hp₂, _, _, _⟩ := free_ne_anchors hp
  obtain ⟨hq₀, _, hq₂, _, _, _⟩ := free_ne_anchors hq
  obtain ⟨hr₀, _, hr₂, hr₃, _, _⟩ := free_ne_anchors hr
  have hFQ : 3 * σ ≤ sarea (0, 0) Q (0, h) :=
    fan_three hm' hq₀.symm (by decide) hq₂ hp₀.symm hpq.symm hp₂.symm hFanQ
  have hFR : 3 * σ ≤ sarea (0, 0) R (0, h) :=
    fan_three hm' hr₀.symm (by decide) hr₂ hp₀.symm hpr.symm hp₂.symm hFanR
  have hPy : 0 < P.2 := positive_y_in_AHB b₀ hPin
  have hPRx : P.1 < b := by
    have ht := hPin.2.1
    unfold sarea at ht
    by_contra! hn
    nlinarith only [ht, mul_nonneg b₀.le hPy.le, mul_le_mul_of_nonneg_left hn h₀.le]
  have hRy : 0 < R.2 := by
    have ha : σ ≤ |sarea (0, 0) (b, 0) R| := abs_sarea_ge hm' 0 3 r (by decide) hr₃.symm hr₀.symm
    rw [show sarea (0, 0) (b, 0) R = b * R.2 by simp [sarea], abs_of_nonneg (mul_nonneg b₀.le hR.2.2.1)] at ha
    exact pos_of_mul_pos_right (hs.trans_le ha) b₀.le
  have hCrossB : sarea (b, 0) P R < 0 := by
    have e : sarea (b, 0) P R = b * (P.2 - R.2) - (P.2 * R.1 - P.1 * R.2) := by unfold sarea; ring
    rw [e]
    apply corner_exit_B_neg hPRx hPy.le hR.1 hRy _ _ _ h₀
    · unfold sarea at hD; nlinarith only [hD]
    · unfold sarea at hH; nlinarith only [hH]
    · unfold sarea at hRout; nlinarith only [hRout]
  refine ⟨⟨hPin, hFanQ, hFanR, hQout, hRout, ?_, ?_, hCrossB, hpX, hpF', hqF', hqK', hqD,
    hqX', hqY', ?_⟩⟩
  · simpa [sarea, mul_comm] using hFQ
  · simpa [sarea, mul_comm] using hFR
  · exact dE.imp And.left id

private theorem half_turn_sarea (P Q R : Point) :
    sarea (halfTurnC2.apply P) (halfTurnC2.apply Q) (halfTurnC2.apply R) = sarea P Q R := by
  simp [halfTurnC2, SquareSymmetry.apply, sarea]
  ring

private theorem half_turn_BF {b f : ℝ} {P : Point} :
    sarea (1 - f, 0) (1 - b, 1) (halfTurnC2.apply P) = -sarea (b, 0) (f, 1) P := by
  simp [halfTurnC2, SquareSymmetry.apply, sarea]
  ring

private theorem central_H_neg {h b d f δ : ℝ} {W X Y Z : Point} {p q r : Fin 10}
    (hC : IsC2 (c2Config h b d f W X Y Z))
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    (hh : 0 < h) (hhc : h ≤ 89 / 100) (hδc : δ ≤ 89 / 100)
    (hp : 6 ≤ p.val) (hq : 6 ≤ q.val) (hr : 6 ≤ r.val)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hqU : (c2Config h b d f W X Y Z q).1 < (c2Config h b d f W X Y Z q).2)
    (hrL : (c2Config h b d f W X Y Z r).2 < (c2Config h b d f W X Y Z r).1)
    (G : UpperMixedGeometry (c2Config h b d f W X Y Z) h b f p q r)
    (hrRight : 3 * σ ≤ δ * (1 - (c2Config h b d f W X Y Z r).1)) :
    sarea (0, h) (c2Config h b d f W X Y Z q) (c2Config h b d f W X Y Z r) < 0 := by
  let S := c2Config h b d f W X Y Z
  let Q := S q
  let R := S r
  have hR := square_of_isC2 hC r
  have hm' : σ / 2 ≤ minTriangleArea S := by dsimp [σ]; linarith only [hm]
  have hA := cross_A_neg G.qLeft hqU hR.2.2.1 hrL
  have hH : σ ≤ |sarea (0, h) Q R| := abs_pair hm' (a := 2) (by decide) hq hr hqr
  rcases lt_or_gt_of_ne (ne_zero_of_abs_ge (by norm_num : 0 < σ) hH) with hNeg | hPos
  · exact hNeg
  · exfalso
    have hQin : InTriangle Q (0, 0) R (0, h) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [sarea_swap₂₃]; exact neg_pos.mpr hA
      · rw [← sarea_cycle]
        exact hPos
      · simpa [sarea] using mul_pos hh G.qLeft
    have hsize : sarea (0, 0) R (0, h) < 34689 / 50000 := by
      have hhR := mul_le_mul_of_nonneg_right hhc hR.1
      have hhD := mul_le_mul_of_nonneg_right hδc (sub_nonneg.mpr hR.2.1)
      change 3 * σ ≤ δ * (1 - R.1) at hrRight
      dsimp [σ] at hrRight
      unfold sarea
      nlinarith only [hhR, hhD, hrRight]
    have hsub : 93 / 2000 ≤ minTriangleArea ![(0, 0), R, (0, h), S p, Q] := by
      obtain ⟨hp₀, _, hp₂, _, _, _⟩ := free_ne_anchors hp
      obtain ⟨hq₀, _, hq₂, _, _, _⟩ := free_ne_anchors hq
      obtain ⟨hr₀, _, hr₂, _, _, _⟩ := free_ne_anchors hr
      exact hm.trans (Heilbronn.Nine.OppositeCorners.min_sub S 0 r 2 p q
        (injective_five hr₀.symm (by decide) hp₀.symm hq₀.symm hr₂
          hpr.symm hqr.symm hp₂.symm hq₂.symm hpq))
    exact two_small_false G.crossFan hQin hsize hsub

private theorem mate_product {h b d f : ℝ} {W X Y Z : Point} {p q r : Fin 10}
    (hm : σ / 2 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    (hh : 0 < h) (hp : 6 ≤ p.val) (hq : 6 ≤ q.val) (hpq : p ≠ q)
    (G : UpperMixedGeometry (c2Config h b d f W X Y Z) h b f p q r)
    (hE : 0 < sarea (c2Config h b d f W X Y Z p) (c2Config h b d f W X Y Z q) (1, 1)) :
    let Q := c2Config h b d f W X Y Z q
    h * σ ≤ (h * Q.1 - σ) * (h * (1 - Q.1) - (Q.2 - Q.1)) := by
  let S := c2Config h b d f W X Y Z
  let P := S p
  let Q := S q
  dsimp only
  let K := h * (1 - Q.1) - (Q.2 - Q.1)
  let w := Q.2 - Q.1
  let A := sarea Q (0, h) P
  let B := sarea (0, 0) Q P
  let C := sarea (0, h) (0, 0) P
  have hK : 0 ≤ K := (by norm_num : 0 ≤ σ).trans G.qKClearance
  have hw : 0 ≤ w := (by norm_num : 0 ≤ σ).trans G.qDiagonal
  have aE : σ ≤ |sarea (1, 1) P Q| := abs_pair hm (a := 1) (by decide) hp hq hpq
  have aA : σ ≤ |sarea (0, h) P Q| := abs_pair hm (a := 2) (by decide) hp hq hpq
  have aC : σ ≤ |sarea (0, h) (0, 0) P| :=
    abs_free hm (a := 2) (b := 0) (by decide) (by decide) (by decide) hp
  have aE' : σ ≤ sarea P Q (1, 1) := by
    rw [← sarea_cycle] at aE
    exact ge_of_abs_ge aE hE.le
  have hA : σ ≤ A := by
    dsimp only [A]
    rw [← sarea_cycle Q (0, h) P]
    exact ge_of_abs_ge aA (by rw [sarea_cycle Q (0, h) P]; exact G.sameFan.2.1.le)
  have hC : σ ≤ C := ge_of_abs_ge aC G.sameFan.2.2.le
  have hSum : A + B + C = h * Q.1 := by dsimp [A, B, C]; unfold sarea; ring
  have hB : B ≤ h * Q.1 - 2 * σ := by linarith only [hSum, hA, hC]
  have he : h * Q.1 * sarea P Q (1, 1) = B * K - A * w := by
    dsimp [B, K, A, w]
    unfold sarea
    ring
  have hB' := mul_le_mul_of_nonneg_right hB hK
  have hA' := mul_le_mul_of_nonneg_right hA hw
  have hE' := mul_le_mul_of_nonneg_left aE' (mul_nonneg hh.le G.qLeft.le)
  dsimp only [K, w] at *
  nlinarith only [he, hB', hA', hE']

private theorem positive_E_in_normal {h b d f : ℝ} {W X Y Z : Point} {p q r : Fin 10}
    (hA : C1Anchors h b d f)
    (hm : σ / 2 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    (hmPair : σ / 2 ≤ minTriangleArea (halfSquareConfig h f (c2Config h b d f W X Y Z p)
      (c2Config h b d f W X Y Z q)))
    (hpS : c2Config h b d f W X Y Z p ∈ halfSquare)
    (hqS : c2Config h b d f W X Y Z q ∈ halfSquare)
    (hpI : CellI h f (c2Config h b d f W X Y Z p)) (hqC : CellII h f (c2Config h b d f W X Y Z q))
    (hq : 6 ≤ q.val) (hbA : b ≤ 69 / 100)
    (G : UpperMixedGeometry (c2Config h b d f W X Y Z) h b f p q r)
    (hBF : 0 < sarea (b, 0) (f, 1) (c2Config h b d f W X Y Z q)) :
    0 < sarea (c2Config h b d f W X Y Z p) (c2Config h b d f W X Y Z q) (1, 1) := by
  let S := c2Config h b d f W X Y Z
  let P := S p
  let Q := S q
  rcases G.pairESigns with hEneg | hEpos
  · exfalso
    obtain ⟨hd, hdh, hh, hf, hfb, hb⟩ := hA
    have h₀ := hd.trans_le hdh
    have f₁ := hfb.trans_lt hb
    have hs : 0 < σ := by norm_num
    obtain ⟨_, hFpos, _⟩ := pair_I_II_signs h f σ h₀ hh hf f₁ hs P Q hpS hqS hmPair hpI hqC
    have aF : σ ≤ |sarea P Q (f, 1)| := abs_sarea_ge hmPair 4 5 3
    have aE : σ ≤ |sarea P Q (1, 1)| := abs_sarea_ge hmPair 4 5 1
    have hF' := ge_of_abs_ge aF hFpos.le
    have hE' := le_neg_of_abs_ge aE hEneg.le
    have he : sarea P Q (f, 1) - sarea P Q (1, 1) = (1 - f) * (Q.2 - P.2) := by unfold sarea; ring
    have hBFa : σ ≤ |sarea (b, 0) (f, 1) Q| := abs_free hm (a := 3) (b := 5) (by decide) (by decide) (by decide) hq
    have hBF' := ge_of_abs_ge hBFa hBF.le
    exact normal_excludes_negative_E h₀ hh hf f₁ hfb hbA G.pXClearance G.pFClearance
      (by dsimp [σ] at hF' hE'; linarith only [he, hF', hE'])
      G.qFClearance (by unfold sarea at hBF'; dsimp [σ] at hBF'; nlinarith only [hBF'])
  · exact hEpos

private theorem bf_opposite_signs {b f : ℝ} {Q R : Point}
    (hQy : 0 < Q.2) (hRy : 0 < R.2) (hQtop : 0 < 1 - Q.2) (hRtop : 0 < 1 - R.2)
    (hq : 0 < sarea (b, 0) (f, 1) Q) (hr : sarea (b, 0) (f, 1) R < 0) :
    sarea (b, 0) Q R < 0 ∧ 0 < sarea (f, 1) Q R := by
  have eB : sarea (b, 0) Q R =
      -(sarea (b, 0) (f, 1) Q * R.2) + sarea (b, 0) (f, 1) R * Q.2 := by
    unfold sarea
    ring
  have eF : sarea (f, 1) Q R =
      sarea (b, 0) (f, 1) Q * (1 - R.2) - sarea (b, 0) (f, 1) R * (1 - Q.2) := by
    unfold sarea
    ring
  rw [eB, eF]
  constructor
  · linarith only [mul_pos hq hRy, mul_neg_of_neg_of_pos hr hQy]
  · linarith only [mul_pos hq hRtop, mul_neg_of_neg_of_pos hr hQtop]

private theorem central_BF_choices {h b d f : ℝ} {W X Y Z : Point} {p q r : Fin 10}
    (hC : IsC2 (c2Config h b d f W X Y Z))
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    (hb : 0 < b) (hf₁ : f < 1) (hb₁ : b ≤ 69 / 100) (hβ : 1 - f ≤ 69 / 100)
    (hq : 6 ≤ q.val) (hr : 6 ≤ r.val) (hqr : q ≠ r)
    (hqU : (c2Config h b d f W X Y Z q).1 < (c2Config h b d f W X Y Z q).2)
    (hrL : (c2Config h b d f W X Y Z r).2 < (c2Config h b d f W X Y Z r).1)
    (hrC : CellII b d (swapPt (c2Config h b d f W X Y Z r)))
    (hrY : 0 < (c2Config h b d f W X Y Z r).2)
    (G : UpperMixedGeometry (c2Config h b d f W X Y Z) h b f p q r) :
    let Q := c2Config h b d f W X Y Z q
    let R := c2Config h b d f W X Y Z r
    (0 < sarea (b, 0) (f, 1) Q ∧ sarea (b, 0) (f, 1) R < 0) ∨
      (sarea (b, 0) (f, 1) Q < 0 ∧ 0 < sarea (b, 0) (f, 1) R) := by
  dsimp only
  let S := c2Config h b d f W X Y Z
  let Q := S q
  let R := S r
  have hQ := square_of_isC2 hC q
  have hR := square_of_isC2 hC r
  have hs : 0 < σ := by norm_num
  have hm' : σ / 2 ≤ minTriangleArea S := by dsimp [σ]; linarith only [hm]
  have ab (X : Point) (hy : 0 < X.2) : 0 < sarea (0, 0) (b, 0) X := by
    simpa [sarea] using mul_pos hb hy
  have ef (X : Point) (hy : 0 < 1 - X.2) : 0 < sarea (1, 1) (f, 1) X := by
    rw [show sarea (1, 1) (f, 1) X = (1 - f) * (1 - X.2) by unfold sarea; ring]
    exact mul_pos (sub_pos.mpr hf₁) hy
  have fa (X : Point) (h : 0 < X.1 - f * X.2) : 0 < sarea (f, 1) (0, 0) X := by
    unfold sarea
    nlinarith only [h]
  have hbeQ : 0 < sarea (b, 0) (1, 1) Q := by
    unfold sarea
    nlinarith only [hqU, mul_nonneg hb.le (sub_nonneg.mpr hQ.2.2.2)]
  have hbeR : 0 < sarea (b, 0) (1, 1) R := by
    rw [show sarea (b, 0) (1, 1) R = lineK b (swapPt R) by simp only [sarea, lineK, swapPt]; ring]
    exact hrC.2.1
  have hfaR : 0 < R.1 - f * R.2 := by
    nlinarith only [hrL, mul_nonneg (sub_nonneg.mpr hf₁.le) hR.2.2.1]
  have hk : σ ≤ |sarea (b, 0) (f, 1) Q| := abs_free hm' (a := 3) (b := 5) (by decide) (by decide) (by decide) hq
  have hl : σ ≤ |sarea (b, 0) (f, 1) R| := abs_free hm' (a := 3) (b := 5) (by decide) (by decide) (by decide) hr
  obtain ⟨hq₀, hq₁, _, hq₃, _, hq₅⟩ := free_ne_anchors hq
  obtain ⟨hr₀, hr₁, _, hr₃, _, hr₅⟩ := free_ne_anchors hr
  rcases lt_or_gt_of_ne (ne_zero_of_abs_ge hs hk) with hqv | hqv <;>
    rcases lt_or_gt_of_ne (ne_zero_of_abs_ge hs hl) with hrv | hrv
  · apply False.elim
    have hQtri : InTriangle Q (1, 1) (f, 1) (b, 0) :=
      ⟨ef Q G.qTop, by rw [sarea_swap₁₂]; exact neg_pos.mpr hqv, hbeQ⟩
    have hRtri : InTriangle R (1, 1) (f, 1) (b, 0) :=
      ⟨ef R (sub_pos.mpr (hrL.trans_le hR.2.1)), by rw [sarea_swap₁₂]; exact neg_pos.mpr hrv, hbeR⟩
    have hsub : 93 / 2000 ≤ minTriangleArea ![(1, 1), (f, 1), (b, 0), Q, R] :=
      hm.trans (Heilbronn.Nine.OppositeCorners.min_sub S 1 5 3 q r
        (injective_five (by decide) (by decide) hq₁.symm hr₁.symm (by decide) hq₅.symm hr₅.symm
          hq₃.symm hr₃.symm hqr))
    apply two_small_false hQtri hRtri _ hsub
    unfold sarea
    nlinarith only [hβ]
  · exact Or.inr ⟨hqv, hrv⟩
  · exact Or.inl ⟨hqv, hrv⟩
  · apply False.elim
    have hQtri : InTriangle Q (0, 0) (b, 0) (f, 1) :=
      ⟨ab Q (G.qLeft.trans hqU), hqv, fa Q (hs.trans_le G.qFClearance)⟩
    have hRtri : InTriangle R (0, 0) (b, 0) (f, 1) := ⟨ab R hrY, hrv, fa R hfaR⟩
    have hsub : 93 / 2000 ≤ minTriangleArea ![(0, 0), (b, 0), (f, 1), Q, R] :=
      hm.trans (Heilbronn.Nine.OppositeCorners.min_sub S 0 3 5 q r
        (injective_five (by decide) (by decide) hq₀.symm hr₀.symm (by decide) hq₃.symm hr₃.symm
          hq₅.symm hr₅.symm hqr))
    apply two_small_false hQtri hRtri _ hsub
    unfold sarea
    linarith only [hb₁]

private theorem reverse_for_upper {h b d f : ℝ} {W X Y Z : Point} {p q r : Fin 10}
    (hA : C1Anchors h b d f) (hC : IsC2 (c2Config h b d f W X Y Z))
    (hm : σ / 2 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    (hhc : h ≤ 89 / 100) (hfl : 3 / 10 < f)
    (hp : 6 ≤ p.val) (hr : 6 ≤ r.val) (hpr : p ≠ r)
    (G : UpperMixedGeometry (c2Config h b d f W X Y Z) h b f p q r)
    (hDiag : σ ≤ (c2Config h b d f W X Y Z r).1 - (c2Config h b d f W X Y Z r).2)
    (hBF : 0 < sarea (b, 0) (f, 1) (c2Config h b d f W X Y Z r)) :
    0 ≤ reverseContactPolynomial f b := by
  let S := c2Config h b d f W X Y Z
  let P := S p
  let R := S r
  have hP := square_of_isC2 hC p
  have hha : 0 < h := hA.1.trans_le hA.2.1
  have hfb : f ≤ b := hA.2.2.2.2.1
  have hB : σ ≤ |sarea (b, 0) P R| := abs_pair hm (a := 3) (by decide) hp hr hpr
  have hBFa : σ ≤ |sarea (b, 0) (f, 1) R| := abs_free hm (a := 3) (b := 5) (by decide) (by decide) (by decide) hr
  have hRa := ge_of_abs_ge hBFa hBF.le
  have hB' := le_neg_of_abs_ge hB G.crossB.le
  have he : -sarea (b, 0) P R =
      (b - P.1 - (b - f) * P.2) * R.2 - P.2 * (b - R.1 - (b - f) * R.2) := by unfold sarea; ring
  have hr : sarea (b, 0) (f, 1) R = b - R.1 - (b - f) * R.2 := by unfold sarea; ring
  exact reverse_contact_nonneg hha hhc hfl hfb hP.2.2.1 hP.2.2.2 G.pXClearance G.pFClearance hDiag
    (by rwa [← hr]) (by rw [← he]; dsimp [σ] at hB'; linarith only [hB'])

private theorem normal_from_signs {h b d f : ℝ} {Q R : Point}
    (hA : C1Anchors h b d f) (hh : h ≤ 89 / 100) (hd : 1 - d ≤ 89 / 100)
    (hQ : Q ∈ unitSquare) (hR : R ∈ unitSquare)
    (hqK : σ ≤ h * (1 - Q.1) - (Q.2 - Q.1)) (hrK : σ ≤ R.2 - d * R.1)
    (hp : h * σ ≤ (h * Q.1 - σ) * (h * (1 - Q.1) - (Q.2 - Q.1)))
    (hr : (1 - d) * σ ≤ ((1 - d) * (1 - R.1) - σ) * (R.2 - d * R.1))
    (hH : σ ≤ -sarea (0, h) Q R) (hD : σ ≤ sarea (1, d) Q R)
    (hB : σ ≤ -sarea (b, 0) Q R) (hF : σ ≤ sarea (f, 1) Q R) : False := by
  obtain ⟨hd₀, hdh, hh₁, hf, hfb, hb⟩ := hA
  have hhh := hd₀.trans_le hdh
  have hδ : 0 < 1 - d := sub_pos.mpr (hdh.trans_lt hh₁)
  have hK := (by norm_num : 0 < σ).trans_le hqK
  have hL := (by norm_num : 0 < σ).trans_le hrK
  have ht : 0 ≤ b - f := sub_nonneg.mpr hfb
  have ht₁ : b - f ≤ 1 := by linarith only [hf, hb]
  have hj : 0 ≤ h - d := sub_nonneg.mpr hdh
  have hj₁ : h - d < 1 := by linarith only [hh₁, hd₀]
  have eSum : sarea (1, d) Q R - sarea (0, h) Q R =
      (1 - d) * Q.1 + h * (1 - R.1) - (h * (1 - Q.1) - (Q.2 - Q.1)) - (R.2 - d * R.1) := by
    unfold sarea
    ring
  have eBF : sarea (f, 1) Q R - sarea (b, 0) Q R =
      (R.1 - Q.1) - (b - f) * (Q.2 - R.2) := by unfold sarea; ring
  have eHD : sarea (1, d) Q R - sarea (0, h) Q R =
      (Q.2 - R.2) - (h - d) * (R.1 - Q.1) := by unfold sarea; ring
  have h₁ := add_le_add hH hD
  have h₂ := add_le_add hB hF
  dsimp [σ] at h₁ h₂
  exact normal_mate_products_false hhh hδ hh hd hK hL hQ.1 (sub_nonneg.mpr hR.2.1) ht ht₁ hj hj₁
    (k := R.1 - Q.1) (l := Q.2 - R.2) rfl hp hr
    (by linarith only [h₁, eSum]) (by linarith only [h₂, eBF]) (by linarith only [h₁, eHD])

set_option maxHeartbeats 1000000 in
private theorem opposite_A_E_false {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC : IsC2 (c2Config h b d f W X Y Z))
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    (hu : ∃ i ∈ upper (c2Config h b d f W X Y Z), CellI h f (c2Config h b d f W X Y Z i))
    (hl : ∃ l ∈ lower (c2Config h b d f W X Y Z), CellIII b d (swapPt (c2Config h b d f W X Y Z l))) :
    False := by
  let S := c2Config h b d f W X Y Z
  let T := c2Config (1 - d) (1 - f) (1 - h) (1 - b) (halfTurnC2.apply W)
    (halfTurnC2.apply X) (halfTurnC2.apply Y) (halfTurnC2.apply Z)
  obtain ⟨i, hiU, hiI⟩ := hu
  obtain ⟨l, hlL, hlIII⟩ := hl
  obtain ⟨hi, hiUp⟩ : 6 ≤ i.val ∧ (S i).1 < (S i).2 := by simpa [upper] using hiU
  obtain ⟨hl, hlLow⟩ : 6 ≤ l.val ∧ (S l).2 < (S l).1 := by simpa [lower] using hlL
  obtain ⟨hAT, hCT, hET, _⟩ := half_turn_setting hA hC
  have hmT : 93 / 2000 ≤ minTriangleArea T := by rwa [show minTriangleArea T = minTriangleArea S from hET]
  have el : T l = halfTurnC2.apply (S l) := half_turn_free hl
  have hlUpT : (T l).1 < (T l).2 := by rw [el]; change 1 - (S l).1 < 1 - (S l).2; linarith only [hlLow]
  have hlUT : l ∈ upper T := by simpa [upper] using And.intro hl hlUpT
  have hlIT : CellI (1 - d) (1 - b) (T l) := by
    rw [el]
    exact (rho_symmetry b d (swapPt (S l)) (S l) (S l)).2.2.2.2.2.1.1 hlIII
  obtain ⟨j, hij, hjU, hiS, hjS, hjC, hmIJ⟩ := upper_mate_of_cellI hA hC hm hiU hiI
  obtain ⟨k, hlk, hkUT, hlST, hkST, hkCT, hmLK⟩ := upper_mate_of_cellI hAT hCT hmT hlUT hlIT
  obtain ⟨hj, hjUp⟩ : 6 ≤ j.val ∧ (S j).1 < (S j).2 := by simpa [upper] using hjU
  obtain ⟨hk, hkUpT⟩ : 6 ≤ k.val ∧ (T k).1 < (T k).2 := by simpa [upper] using hkUT
  have ej : T j = halfTurnC2.apply (S j) := half_turn_free hj
  have ek : T k = halfTurnC2.apply (S k) := half_turn_free hk
  have hkLow : (S k).2 < (S k).1 := by
    rw [ek] at hkUpT
    change 1 - (S k).1 < 1 - (S k).2 at hkUpT
    linarith only [hkUpT]
  have hjLowT : (T j).2 < (T j).1 := by
    rw [ej]
    change 1 - (S j).2 < 1 - (S j).1
    linarith only [hjUp]
  have hkC : CellII b d (swapPt (S k)) := by
    change CellII (1 - d) (1 - b) (T k) at hkCT
    rw [ek] at hkCT
    exact (rho_symmetry b d (swapPt (S k)) (S k) (S k)).2.2.2.2.2.2.1.2 hkCT
  have hik : i ≠ k := by rintro rfl; exact hiUp.asymm hkLow
  have hlj : l ≠ j := by rintro rfl; exact hjUp.asymm hlLow
  have hjk : j ≠ k := by rintro rfl; exact hjUp.asymm hkLow
  obtain ⟨hHcap, _, _, hDcap⟩ := c2_contact_bounds hA hC hm
  have hhh : 0 < h := hA.1.trans_le hA.2.1
  have hh₁ : h < 1 := hA.2.2.1
  have hf₀ : 0 < f := hA.2.2.2.1
  have hf₁ : f < 1 := hA.2.2.2.2.1.trans_lt hA.2.2.2.2.2
  have hbb : 0 < b := hf₀.trans_le hA.2.2.2.2.1
  have hδ : 0 < 1 - d := sub_pos.mpr (hA.2.1.trans_lt hh₁)
  have hδ₁ : 1 - d < 1 := by linarith only [hA.1]
  have hγ : 0 < 1 - b := sub_pos.mpr hA.2.2.2.2.2
  have hγ₁ : 1 - b < 1 := by linarith only [hbb]
  obtain ⟨_, _, hβa⟩ := mixed_half_offsets hhh hh₁ hf₀ hf₁ hHcap.le hiS hjS hmIJ hiI hjC
  obtain ⟨_, _, hb'⟩ := mixed_half_offsets hδ hδ₁ hγ hγ₁ hDcap.le hlST hkST hmLK hlIT hkCT
  have hba : b ≤ 69 / 100 := by linarith only [hb']
  have hfa : 3 / 10 < f := by linarith only [hβa]
  have hbU : b < 7 / 10 := by linarith only [hba]
  obtain ⟨G⟩ := mixed_upper_geometry hA hC hm hHcap.le hba hi hj hk hij hik hiUp hkLow
    hiS hjS hiI hjC hmIJ
  obtain ⟨GT⟩ := mixed_upper_geometry hAT hCT hmT hDcap.le hβa.le hl hk hj hlk hlj hlUpT hjLowT
    hlST hkST hlIT hkCT hmLK
  have hRightK : 3 * σ ≤ (1 - d) * (1 - (S k).1) := by
    have h := GT.qClearance
    change 3 * σ ≤ (1 - d) * (T k).1 at h
    rwa [ek] at h
  have hRightJ : 3 * σ ≤ h * (1 - (T j).1) := by
    rw [ej]
    change 3 * σ ≤ h * (1 - (1 - (S j).1))
    rw [sub_sub_cancel]
    exact G.qClearance
  have hHneg := central_H_neg hC hm hhh hHcap.le hDcap.le hi hj hk hij hik hjk hjUp hkLow G hRightK
  have hHnegT := central_H_neg hCT hmT hδ hDcap.le hHcap.le hl hk hj hlk hlj hjk.symm
    hkUpT hjLowT GT hRightJ
  have hDpos : 0 < sarea (1, d) (S j) (S k) := by
    change sarea (0, 1 - d) (T k) (T j) < 0 at hHnegT
    rw [ej, ek] at hHnegT
    have e : sarea (0, 1 - d) (halfTurnC2.apply (S k)) (halfTurnC2.apply (S j)) =
        -sarea (1, d) (S j) (S k) := by
      have h : halfTurnC2.apply (1, d) = (0, 1 - d) := by norm_num [halfTurnC2, SquareSymmetry.apply]
      rw [← h, half_turn_sarea, sarea_swap₂₃]
    rw [e] at hHnegT
    exact neg_neg_iff_pos.mp hHnegT
  have hkY : 0 < (S k).2 := by
    have h := GT.qTop
    change 0 < 1 - (T k).2 at h
    rw [ek] at h
    change 0 < 1 - (1 - (S k).2) at h
    rwa [sub_sub_cancel] at h
  have hm' : σ / 2 ≤ minTriangleArea S := by dsimp [σ]; linarith only [hm]
  have hmT' : σ / 2 ≤ minTriangleArea T := by dsimp [σ]; linarith only [hmT]
  have hmIJ' : σ / 2 ≤ minTriangleArea (halfSquareConfig h f (S i) (S j)) := by dsimp [σ]; linarith only [hmIJ]
  have hmLK' : σ / 2 ≤ minTriangleArea (halfSquareConfig (1 - d) (1 - b) (T l) (T k)) := by
    dsimp [σ]; linarith only [hmLK]
  have hTBF {u : Fin 10} (hu : 6 ≤ u.val) :
      sarea (1 - f, 0) (1 - b, 1) (T u) = -sarea (b, 0) (f, 1) (S u) := by
    have e : T u = halfTurnC2.apply (S u) := half_turn_free hu
    rw [e, half_turn_BF]
  rcases central_BF_choices hC hm hbb hf₁ hba hβa.le hj hk hjk hjUp hkLow hkC hkY G with hN | hR
  · have hEpos := positive_E_in_normal hA hm' hmIJ' hiS hjS hiI hjC hj hba G hN.1
    have hKBF : 0 < sarea (1 - f, 0) (1 - b, 1) (T k) := by rw [hTBF hk]; exact neg_pos.mpr hN.2
    have hEposT := positive_E_in_normal hAT hmT' hmLK' hlST hkST hlIT hkCT hk hβa.le GT hKBF
    have hProdJ := mate_product hm' hhh hi hj hij G hEpos
    have hProdKT := mate_product hmT' hδ hl hk hlk GT hEposT
    have hProdK : (1 - d) * σ ≤ ((1 - d) * (1 - (S k).1) - σ) * ((S k).2 - d * (S k).1) := by
      change (1 - d) * σ ≤ ((1 - d) * (T k).1 - σ) *
        ((1 - d) * (1 - (T k).1) - ((T k).2 - (T k).1)) at hProdKT
      rw [ek] at hProdKT
      change (1 - d) * σ ≤ ((1 - d) * (1 - (S k).1) - σ) *
        ((1 - d) * (1 - (1 - (S k).1)) - ((1 - (S k).2) - (1 - (S k).1))) at hProdKT
      have e : (1 - d) * (1 - (1 - (S k).1)) - ((1 - (S k).2) - (1 - (S k).1)) =
          (S k).2 - d * (S k).1 := by ring
      rwa [e] at hProdKT
    have hkK : σ ≤ (S k).2 - d * (S k).1 := by
      have h := GT.qKClearance
      change σ ≤ (1 - d) * (1 - (T k).1) - ((T k).2 - (T k).1) at h
      rw [ek] at h
      change σ ≤ (1 - d) * (1 - (1 - (S k).1)) - ((1 - (S k).2) - (1 - (S k).1)) at h
      linarith only [h, show (1 - d) * (1 - (1 - (S k).1)) - ((1 - (S k).2) - (1 - (S k).1)) =
        (S k).2 - d * (S k).1 by ring]
    have hSq := square_of_isC2 hC j
    have hSk := square_of_isC2 hC k
    obtain ⟨hBneg, hFpos⟩ := bf_opposite_signs (G.qLeft.trans hjUp) hkY G.qTop
      (sub_pos.mpr (hkLow.trans_le hSk.2.1)) hN.1 hN.2
    have aH : σ ≤ |sarea (0, h) (S j) (S k)| := abs_pair hm' (a := 2) (by decide) hj hk hjk
    have aD : σ ≤ |sarea (1, d) (S j) (S k)| := abs_pair hm' (a := 4) (by decide) hj hk hjk
    have aB : σ ≤ |sarea (b, 0) (S j) (S k)| := abs_pair hm' (a := 3) (by decide) hj hk hjk
    have aF : σ ≤ |sarea (f, 1) (S j) (S k)| := abs_pair hm' (a := 5) (by decide) hj hk hjk
    exact normal_from_signs hA hHcap.le hDcap.le hSq hSk G.qKClearance hkK hProdJ hProdK
      (by rwa [abs_of_neg hHneg] at aH) (ge_of_abs_ge aD hDpos.le)
      (by rwa [abs_of_neg hBneg] at aB) (ge_of_abs_ge aF hFpos.le)
  · have hDiagK : σ ≤ (S k).1 - (S k).2 := by
      have h := GT.qDiagonal
      change σ ≤ (T k).2 - (T k).1 at h
      rw [ek] at h
      change σ ≤ (1 - (S k).2) - (1 - (S k).1) at h
      linarith only [h]
    have hDiagJT : σ ≤ (T j).1 - (T j).2 := by
      rw [ej]
      change σ ≤ (1 - (S j).1) - (1 - (S j).2)
      linarith only [G.qDiagonal]
    have hJBF : 0 < sarea (1 - f, 0) (1 - b, 1) (T j) := by rw [hTBF hj]; exact neg_pos.mpr hR.1
    have hFa := reverse_for_upper hA hC hm' hHcap.le hfa hi hk hik G hDiagK hR.2
    have hFb := reverse_for_upper hAT hCT hmT' hDcap.le (show 3 / 10 < 1 - b by linarith only [hbU])
      hl hj hlj GT hDiagJT hJBF
    exact reverse_contact_impossible hfa hA.2.2.2.2.1 hbU hFa hFb

/-- The two mixed halves cannot point toward different occupied corners. -/
theorem mixed_opposite_excluded {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC : IsC2 (c2Config h b d f W X Y Z))
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    (hcase : let P := c2Config h b d f W X Y Z
      ((∃ i ∈ upper P, CellI h f (P i)) ∧ (∃ j ∈ lower P, CellIII b d (swapPt (P j)))) ∨
        ((∃ i ∈ upper P, CellIII h f (P i)) ∧ (∃ j ∈ lower P, CellI b d (swapPt (P j))))) :
    False := by
  let P := c2Config h b d f W X Y Z
  let T := c2Config b h f d (transposeC2.apply W) (transposeC2.apply X)
    (transposeC2.apply Y) (transposeC2.apply Z)
  dsimp only at hcase
  rcases hcase with ⟨hu, hl⟩ | ⟨hu, hl⟩
  · exact opposite_A_E_false hA hC hm hu hl
  obtain ⟨hAT, hCT, hET, _⟩ := transpose_setting hA hC
  refine opposite_A_E_false hAT hCT (by rwa [hET]) ?_ ?_
  · obtain ⟨j, hj, hI⟩ := hl
    obtain ⟨hjF, hjT⟩ : 6 ≤ j.val ∧ (P j).2 < (P j).1 := by simpa [lower] using hj
    have e : T j = transposeC2.apply (P j) := transpose_free hjF
    refine ⟨j, ?_, ?_⟩
    · change j ∈ upper T
      simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [e]
      exact ⟨hjF, hjT⟩
    · change CellI b d (T j)
      rw [e]
      exact hI
  · obtain ⟨i, hi, hIII⟩ := hu
    obtain ⟨hiF, hiT⟩ : 6 ≤ i.val ∧ (P i).1 < (P i).2 := by simpa [upper] using hi
    have e : T i = transposeC2.apply (P i) := transpose_free hiF
    refine ⟨i, ?_, ?_⟩
    · change i ∈ lower T
      simp only [lower, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [e]
      exact ⟨hiF, hiT⟩
    · change CellIII h f (swapPt (T i))
      rw [e]
      exact hIII

end Heilbronn.Ten.OppositeCorners
