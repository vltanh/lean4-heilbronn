module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.CoreScalar

/-!
# Rational bounds of the eight-point core
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

open Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)
local notation "Ω₀" => ((271 : ℝ) / 500)

structure CoreBox (b l : ℝ) (H F P X : Point) : Prop where
  bottom : (297 / 1000 : ℝ) ≤ b ∧ b ≤ 229 / 500
  left : (62 / 1000 : ℝ) ≤ l ∧ l ≤ 315 / 1000
  h_x : (576 / 1000 : ℝ) ≤ H.1 ∧ H.1 ≤ 885 / 1000
  h_y : 0 ≤ H.2 ∧ H.2 ≤ 19 / 100
  f_x : (839 / 1000 : ℝ) ≤ F.1 ∧ F.1 ≤ 1
  f_y : (164 / 1000 : ℝ) ≤ F.2 ∧ F.2 ≤ 604 / 1000
  p_x : (99 / 1000 : ℝ) ≤ P.1 ∧ P.1 ≤ 26 / 100
  p_y : (247 / 1000 : ℝ) ≤ P.2 ∧ P.2 ≤ 581 / 1000
  x_x : (501 / 1000 : ℝ) ≤ X.1 ∧ X.1 ≤ 889 / 1000
  x_y : (158 / 1000 : ℝ) ≤ X.2 ∧ X.2 ≤ 71 / 100
  p_diagonal : σ ≤ P.2 - P.1
  h_edge : H.1 ≤ (836 / 1000) + (164 / 1000) * b
  h_gap : 3 * σ ≤ H.1 - b
  f_gap : (271 / 500 : ℝ) ≤ F.1 - b
  x_gap : (178 / 1000 : ℝ) ≤ X.1 - b
  f_y_strict : (164 / 1000 : ℝ) < F.2

private theorem subtriangle_floor {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (i j : Fin 3)
    (h : InTriangle (P (r j)) ptC (ptB b) (P (r i))) : 3 * σ ≤ sarea ptC (ptB b) (P (r i)) := by
  have hI : InTriangle (P (r j)) (P 1) (P 3) (P (r i)) := by rw [F.c_eq, F.b_eq]; exact h
  have ha := positive_clearance F.floor 1 3 (r j) hI.1
  have hb := positive_clearance F.floor 3 (r i) (r j) hI.2.1
  have hc := positive_clearance F.floor (r i) 1 (r j) hI.2.2
  have eq := sarea_add_sarea_add_sarea (P 1) (P 3) (P (r i)) (P (r j))
  rw [← F.c_eq, ← F.b_eq]
  linarith only [ha, hb, hc, eq]

/-- The ten coordinates and five extra affine bounds in the manuscript. -/
theorem core_box {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (Support : RightSupport P b r j k x R) :
    CoreBox b l (P (r j)) (P (r k)) (P p) (P (r x)) := by
  let H := P (r j)
  let K := P (r k)
  let L := P p
  let X := P (r x)
  let w := 1 - b
  let q := 1 - l
  let Ω := sarea ptC (ptB b) R
  have hL := left_triangle_floor F (left_is_triangle F)
  have h0 := F.bottom_pos.le
  have hq := sub_pos.mpr F.left_lt
  have hb₁ : b < 1 := by linarith only [F.bottom_half]
  have Olo := (right_area_large F Support).le
  have Ohi := Support.area_cap
  have O0 : 0 < Ω := Support.frame.1
  have w0 : 0 < w := sub_pos.mpr hb₁
  have hb0 : 3 * σ ≤ b := by linarith only [hL, mul_nonneg h0 F.left_pos.le]
  have hbmax := (bottom_small F Support).le
  have hR := Support.square F
  have hH := F.square (r j)
  have hK := F.square (r k)
  have hX := F.square (r x)
  have hP := F.square p
  obtain ⟨h, β, hc⟩ := contact_parameters F Support
  have hco : σ / Ω ≤ h * (1 - β) := by rw [div_le_iff₀ O0]; exact hc.h_area
  have hbe : σ / Ω ≤ β * (1 - h) := by rw [div_le_iff₀ O0]; exact hc.beta_area
  have hhu : h ≤ 1 - σ / Ω := by
    rw [le_sub_comm]
    have hp := mul_le_mul_of_nonneg_right hc.beta_lt.le (sub_nonneg.mpr hc.h_lt.le)
    linarith only [hp, hbe]
  have hρ : R.2 ≤ 1 - Ω / w := by
    rw [le_sub_comm, div_le_iff₀ w0]
    change sarea ptC (ptB b) R ≤ (1 - R.2) * (1 - b)
    rw [right_area]
    linarith only [hR.2.1]
  have hk := contact_height_bound hb0 Olo Ohi hc.h_pos.le hR.2.2.1 hhu hρ hc.hy
  have hAreaHF : sarea ptC H K = β * (1 - h) * Ω := by
    unfold Ω ptC ptB sarea
    rw [hc.hx, hc.hy, hc.fx, hc.fy]
    ring
  have ha₀ : H.1 ≤ 907 / 1000 := by
    have h := hc.beta_area
    rw [← hAreaHF] at h
    have eq : sarea ptC H K = (1 - H.1) * (1 - K.2) - (1 - K.1) * (1 - H.2) := by
      unfold ptC sarea
      ring
    rw [eq] at h
    have hm := mul_le_mul_of_nonneg_left (show 1 - K.2 ≤ 1 by linarith only [hK.2.2.1])
      (sub_nonneg.mpr hH.2.1)
    linarith only [h, hm, mul_nonneg (sub_nonneg.mpr hK.2.1) (sub_nonneg.mpr hH.2.2.2)]
  have hebh : σ ≤ l * (H.1 - b) + b * H.2 := by
    have he : sarea (ptE l) (ptB b) H = l * (H.1 - b) + b * H.2 := by unfold ptE ptB sarea; ring
    have hp : 0 < sarea (P 2) (P 3) H := by
      rw [F.e_eq, F.b_eq, he]
      exact add_pos_of_pos_of_nonneg (mul_pos F.left_pos (sub_pos.mpr (right_horizontal F j)))
        (mul_nonneg h0 hH.2.2.1)
    have h := positive_clearance F.floor 2 3 (r j) hp
    rw [F.e_eq, F.b_eq, he] at h
    exact h
  have hl₁ := bootstrap_left (b₀ := 279 / 1000) (l₀ := 56 / 1000) (by norm_num)
    (show (279 / 1000 : ℝ) ≤ b by linarith only [hb0]) hb₁ ha₀ F.left_pos.le hk hebh
    (by norm_num) (by norm_num [contactHeightCap])
  have hb₁' := bootstrap_bottom (b₀ := 295 / 1000) hL h0 hl₁ (by norm_num) (by norm_num)
  have hl₂ := bootstrap_left (b₀ := 295 / 1000) (l₀ := 59 / 1000) (by norm_num)
    hb₁' hb₁ ha₀ F.left_pos.le hk hebh (by norm_num) (by norm_num [contactHeightCap])
  have hb₂ := bootstrap_bottom (b₀ := 296 / 1000) hL h0 hl₂ (by norm_num) (by norm_num)
  have ht : (93 / 704 : ℝ) ≤ σ / Ω := by
    rw [le_div_iff₀ O0]
    change Ω ≤ 1 - b at Ohi
    linarith only [Ohi, hb₂]
  obtain ⟨hsmall, βsmall⟩ := contact_parameters_small hc.h_pos.le hc.beta_pos.le hc.h_lt.le
    hc.beta_lt.le ht hco hbe hc.central
  have hs : H.1 ≤ b + h * (1 - b) := by
    rw [hc.hx]
    have hl := mul_le_mul_of_nonneg_left (show R.1 - b ≤ 1 - b by linarith only [hR.2.1]) hc.h_pos.le
    linarith only [hl]
  have ha_max : H.1 ≤ 885 / 1000 := by
    linarith only [horizontal_contact_small h0 Olo Ohi hc.h_lt hc.beta_lt hc.beta_pos.le
      hs ht hc.beta_area hc.central]
  have hl₃ := bootstrap_left (b₀ := 296 / 1000) (l₀ := 62 / 1000) (by norm_num)
    hb₂ hb₁ ha_max F.left_pos.le hk hebh (by norm_num) (by norm_num [contactHeightCap])
  have hbmin := bootstrap_bottom (b₀ := 297 / 1000) hL h0 hl₃ (by norm_num) (by norm_num)
  have kh : H.2 ≤ 19 / 100 := by
    have hden : 0 < 1 - (297 / 1000 : ℝ) := by norm_num
    have hdiv : Ω₀ / (1 - (297 / 1000 : ℝ)) ≤ Ω₀ / (1 - b) :=
      div_le_div_of_nonneg_left (by norm_num) w0 (by linarith only [hbmin])
    have he := mul_le_mul_of_nonneg_left (sub_le_sub_left hdiv 1) (show 0 ≤ 1 - σ / Ω₀ by norm_num)
    change H.2 ≤ contactHeightCap b at hk
    unfold contactHeightCap at hk
    norm_num at he
    linarith only [hk, he]
  have hed : H.1 ≤ (836 / 1000) + (164 / 1000) * b := by
    have hh := mul_le_mul_of_nonneg_right hsmall.le w0.le
    linarith only [hs, hh]
  have kD : 164 / 1000 < K.2 := by
    rw [hc.fy]
    have h := mul_le_mul_of_nonneg_left (show 1 - R.2 ≤ 1 by linarith only [hR.2.2.1]) hc.beta_pos.le
    linarith only [h, βsmall]
  obtain ⟨hIX, hKX⟩ := right_cell_II F Support
  have aH := subtriangle_floor F j x hIX
  have aK := subtriangle_floor F k x hKX
  rw [right_area] at aH aK
  have hg : 3 * σ ≤ H.1 - b := by linarith only [aH, mul_nonneg w0.le hH.2.2.1]
  have Klo : (271 / 500 : ℝ) ≤ K.1 - b := by
    have hKR : R.1 ≤ K.1 := by
      rw [hc.fx]
      linarith only [mul_nonneg (sub_nonneg.mpr hc.beta_lt.le) (sub_nonneg.mpr hR.2.1)]
    change 271 / 500 ≤ sarea ptC (ptB b) R at Olo
    rw [right_area] at Olo
    linarith only [Olo, hKR, mul_nonneg w0.le hR.2.2.1]
  have Khi : K.2 ≤ 604 / 1000 := by
    have h := mul_le_mul_of_nonneg_right (show 1 - b ≤ 703 / 1000 by linarith only [hbmin])
      (sub_nonneg.mpr hK.2.2.2)
    linarith only [aK, hK.2.1, h]
  have fan := left_fan_bounds F
  have hCE := left_above_CE F Support
  change σ ≤ sarea (ptE l) ptC L at hCE
  have eCE : sarea (ptE l) ptC L = L.2 - l - (1 - l) * L.1 := by unfold ptE ptC sarea; ring
  rw [eCE] at hCE
  have pLo : 99 / 1000 ≤ L.1 := by
    have ht := mul_le_mul_of_nonneg_right (show 1 - l ≤ 938 / 1000 by linarith only [hl₃]) hP.1
    linarith only [fan.1, ht]
  have pHi : L.1 ≤ 26 / 100 := by
    have he : 0 ≤ b - L.1 := by linarith only [fan.2.2, mul_nonneg h0 hP.2.2.1]
    have hu := mul_le_mul_of_nonneg_right (show 1 - l ≤ 938 / 1000 by linarith only [hl₃]) he
    linarith only [fan.2.1, fan.2.2, hu, hbmax]
  have yHi : L.2 ≤ 581 / 1000 := by
    have ht := mul_le_mul_of_nonneg_right hbmax (sub_nonneg.mpr hP.2.2.2)
    linarith only [pLo, fan.2.2, ht]
  have lHi : l ≤ 315 / 1000 := by
    have hbr : 0 ≤ b * q + 1 := by linarith only [mul_nonneg h0 hq.le]
    have ht := mul_le_mul_of_nonneg_left fan.1 hbr
    have huv : (b * q + 1) * L.1 ≤ b * q - b * σ - σ := by
      have hp := mul_le_mul_of_nonneg_left (show l + q * L.1 + σ ≤ L.2 by
        unfold q; linarith only [hCE]) h0
      unfold q
      linarith only [fan.2.2, hp]
    have hi := mul_le_mul_of_nonneg_right huv hq.le
    change (b * q + 1) * σ ≤ (b * q + 1) * (q * L.1) at ht
    have hpoly : 0 ≤ b * q ^ 2 - σ * (2 * b + 1) * q - σ := by linarith only [ht, hi]
    have qbig : 3 * σ ≤ q := by
      have hk := mul_le_mul_of_nonneg_right (show b ≤ 1 from hb₁.le) hq.le
      change 3 * σ ≤ b * q at hL
      linarith only [hL, hk]
    have hpoly' : 0 ≤ (229 / 500) * q ^ 2 - σ * (2 * (229 / 500) + 1) * q - σ := by
      have hp := mul_le_mul_of_nonneg_right hbmax (show 0 ≤ q ^ 2 - 2 * σ * q by
        nlinarith only [mul_nonneg hq.le (show 0 ≤ q - 2 * σ by linarith only [qbig])])
      linarith only [hpoly, hp]
    by_contra! hn
    have qcap : q ≤ 685 / 1000 := by unfold q; linarith only [hn]
    have hsq := mul_le_mul_of_nonneg_right qcap hq.le
    linarith only [hpoly', hsq, qcap]
  have hBH := positive_clearance F.floor 3 (r j) (r x) (by rw [F.b_eq]; exact hIX.2.1)
  have hBC := positive_clearance F.floor 1 3 (r x) (by rw [F.c_eq, F.b_eq]; exact hIX.1)
  have hFC := positive_clearance F.floor (r k) 1 (r x) (by rw [F.c_eq]; exact hKX.2.2)
  have hBHv : σ ≤ (H.1 - b) * X.2 := by
    rw [F.b_eq, show sarea (ptB b) H X = (H.1 - b) * X.2 - H.2 * (X.1 - b) by
      unfold ptB sarea; ring] at hBH
    linarith only [hBH, mul_nonneg hH.2.2.1 (sub_nonneg.mpr (right_horizontal F x).le)]
  rw [F.c_eq, F.b_eq, right_area] at hBC
  have hFCu : σ ≤ (1 - K.2) * (1 - X.1) := by
    rw [F.c_eq, show sarea K ptC X = (1 - K.2) * (1 - X.1) - (1 - K.1) * (1 - X.2) by
      unfold ptC sarea; ring] at hFC
    linarith only [hFC, mul_nonneg (sub_nonneg.mpr hK.2.1) (sub_nonneg.mpr hX.2.2.2)]
  have vLo : (158 / 1000 : ℝ) ≤ X.2 := by
    have z := mul_le_mul_of_nonneg_right (show H.1 - b ≤ 588 / 1000 by linarith only [ha_max, hbmin]) hX.2.2.1
    linarith only [z, hBHv]
  have uLo : (501 / 1000 : ℝ) ≤ X.1 := by
    have z := mul_le_mul_of_nonneg_right (show H.1 - b ≤ 885 / 1000 - b by linarith only [ha_max]) hX.2.2.1
    have a : (703 / 588 : ℝ) * (885 / 1000 - b) ≤ 1 - b := by linarith only [hbmin]
    have r := mul_le_mul_of_nonneg_right a hX.2.2.1
    linarith only [hBC, r, z, hbmin, hBHv]
  have uHi : X.1 ≤ 889 / 1000 := by
    have z := mul_le_mul_of_nonneg_right (show 1 - K.2 ≤ 836 / 1000 by linarith only [kD.le])
      (sub_nonneg.mpr hX.2.1)
    linarith only [z, hFCu]
  have vHi : X.2 ≤ 71 / 100 := by
    have hi := mul_le_mul_of_nonneg_right hbmin (sub_nonneg.mpr hX.2.2.2)
    linarith only [hi, hBC, uHi]
  have gapU : (178 / 1000 : ℝ) ≤ X.1 - b := by
    have z := mul_le_mul (show (271 / 500 : ℝ) ≤ 1 - b by linarith only [hbmax])
      vLo (by norm_num) w0.le
    linarith only [z, hBC]
  exact ⟨⟨hbmin, hbmax⟩, ⟨hl₃, lHi⟩, ⟨by linarith only [hbmin, hg], ha_max⟩,
    ⟨hH.2.2.1, kh⟩, ⟨by linarith only [Klo, hbmin], hK.2.1⟩, ⟨kD.le, Khi⟩,
    ⟨pLo, pHi⟩, ⟨by linarith only [hCE, hl₃, fan.1], yHi⟩, ⟨uLo, uHi⟩, ⟨vLo, vHi⟩,
    by linarith only [hCE, mul_nonneg F.left_pos.le (sub_nonneg.mpr hP.2.1)], hed, hg, Klo, gapU, kD⟩

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
