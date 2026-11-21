module

public import Heilbronn.Ten.Corners.OppositeCorners

/-!
# Contact bounds for two occupied opposite corners

Sections 2–2.3 of `n10/hand/OPPOSITE_CORNERS.md`. In a half-square with
two free points, a noncentral cell gives the contact bounds directly.
When both points are central, a contact of height at least `89/100`
forces both points into a triangle too narrow for their two diagonal
endpoint areas.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OppositeCorners

open Heilbronn.Nine.OppositeCorners

private abbrev σ : ℝ := 93 / 1000
private abbrev H₀ : ℝ := 89 / 100
private abbrev β₀ : ℝ := 93 / 110
private abbrev wMax : ℝ := 39543 / 157900

private def heightCeiling (h : ℝ) : ℝ := h - σ / (1 - h)

private theorem halfThreshold {P : Fin 5 → Point} (hm : 93 / 2000 ≤ minTriangleArea P) :
    σ / 2 ≤ minTriangleArea P := by dsimp [σ]; linarith only [hm]

private theorem mixed_contact_bounds {h f : ℝ} (hh : 0 < h) (hh₁ : h < 1)
    (hf : 0 < f) (hf₁ : f < 1)
    {X : Point} (hX : X ∈ halfSquare)
    (hm : 93 / 2000 ≤ minTriangleArea (anchorConfig h f X))
    (hI : CellI h f X) : h < H₀ ∧ 1 - f < H₀ := by
  have hin := inTri_AFH hh hh₁ hf hf₁ (show 0 < σ by norm_num) hX (halfThreshold hm) hI.1 hI.2.2
  have hf₃ := AFH_bound (halfThreshold hm) hin
  have hf₀ : h * f ≤ f := mul_le_of_le_one_left hf.le hh₁.le
  obtain ⟨_, _, _, _, _, _, _, he⟩ :=
    anchor_area_bounds h f σ hh hh₁ hf hf₁ (by norm_num) X hX (halfThreshold hm)
  constructor
  · by_contra! h
    have hb := mul_le_mul_of_nonneg_right (sub_le_sub_left h 1) (sub_nonneg.mpr hf₁.le)
    dsimp [σ, H₀] at *
    linarith only [hf₃, hf₀, he, hb]
  · dsimp [σ, H₀] at *
    linarith only [hf₃, hf₀]

private theorem rho_anchor_min (h f : ℝ) (X : Point) :
    minTriangleArea (anchorConfig (1 - f) (1 - h) (rho X)) =
      minTriangleArea (anchorConfig h f X) := by
  have he : anchorConfig (1 - f) (1 - h) (rho X) =
      (affineMap 0 (-1) (-1) 0 1 1 ∘ anchorConfig h f X) ∘
        (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (2 : Fin 5) 3) := by
    funext i
    simp only [Function.comp, ← rho_eq_affineMap]
    fin_cases i <;> simp [anchorConfig, rho, Equiv.swap_apply_of_ne_of_ne]
  rw [he, minTriangleArea_comp_perm, minTriangleArea_affineMap]
  norm_num

private theorem central_height {h f : ℝ} (hh : 0 < h) (hh₁ : h < 1)
    (hf : 0 < f) (hf₁ : f < 1) {X : Point} (hX : X ∈ halfSquare)
    (hm : 93 / 2000 ≤ minTriangleArea (anchorConfig h f X)) (hII : CellII h f X) :
    σ ≤ X.2 - X.1 ∧ X.2 - X.1 ≤ heightCeiling (min h (1 - f)) := by
  have hw := (anchor_area_bounds h f σ hh hh₁ hf hf₁ (by norm_num) X hX (halfThreshold hm)).1
  refine ⟨hw, ?_⟩
  rcases le_total h (1 - f) with hle | hle
  · rw [min_eq_left hle]
    exact EndpointSeven.height_bound hh hh₁ hf hf₁ hle hX hm hII
  · rw [min_eq_right hle]
    obtain ⟨hρ, _, _, _, _, _, hc, _⟩ := rho_symmetry h f X X X
    have hρmin : 93 / 2000 ≤ minTriangleArea (anchorConfig (1 - f) (1 - h) (rho X)) := by
      rwa [rho_anchor_min]
    have hb : 1 - f ≤ 1 - (1 - h) := by linarith only [hle]
    have hh' := EndpointSeven.height_bound (sub_pos.mpr hf₁) (by linarith)
      (sub_pos.mpr hh₁) (by linarith) hb (hρ.2 hX) hρmin (hc.1 hII)
    change X.2 - X.1 ≤ _
    rw [show X.2 - X.1 = (rho X).2 - (rho X).1 by simp [rho]]
    exact hh'

private theorem height_ceiling_small {t : ℝ} (ht : H₀ ≤ t) (ht₁ : t < 1) :
    heightCeiling t < σ := by
  have hp : 0 < 1 - t := sub_pos.mpr ht₁
  have hq : 0 < 1 - H₀ := by norm_num
  have hprod : (1 - t) * (1 - H₀) ≤ σ := by
    have h := mul_le_mul_of_nonneg_right (sub_le_sub_left ht 1) hq.le
    norm_num at h ⊢
    linarith only [h, ht]
  have he : (heightCeiling H₀ - heightCeiling t) * ((1 - t) * (1 - H₀)) =
      (t - H₀) * (σ - (1 - t) * (1 - H₀)) := by
    unfold heightCeiling
    field_simp [hp.ne', hq.ne']
    ring
  have hn : 0 ≤ (heightCeiling H₀ - heightCeiling t) * ((1 - t) * (1 - H₀)) := by
    rw [he]
    exact mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hprod)
  have hmono := sub_nonneg.mp (nonneg_of_mul_nonneg_left hn (mul_pos hp hq))
  exact hmono.trans_lt (by norm_num [heightCeiling])

private def rightEdge (h β w : ℝ) : ℝ := ((1 - β) * (h - w) - σ) / (h - β)

private theorem rightEdge_height {h β w : ℝ} (hH : H₀ ≤ h) (hβH : β < H₀)
    (hβ : β < 1) (hw : w ≤ heightCeiling β) :
    rightEdge h β w ≤ rightEdge H₀ β w := by
  have h₁ : 0 < h - β := sub_pos.mpr (hβH.trans_le hH)
  have h₂ : 0 < H₀ - β := sub_pos.mpr hβH
  have h₂' : (89 : ℝ) - β * 100 ≠ 0 := by
    dsimp [H₀] at h₂
    linarith only [h₂]
  have hβw : σ ≤ (1 - β) * (β - w) := by
    have hd : σ / (1 - β) ≤ β - w := by unfold heightCeiling at hw; linarith only [hw]
    have h := (div_le_iff₀ (sub_pos.mpr hβ)).1 hd
    linarith only [h]
  have he : (rightEdge H₀ β w - rightEdge h β w) * ((H₀ - β) * (h - β)) =
      (h - H₀) * ((1 - β) * (β - w) - σ) := by
    unfold rightEdge
    field_simp [h₁.ne', h₂.ne', h₂']
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (mul_pos h₂ h₁)
  rw [he]
  exact mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hβw)

private theorem rightEdge_width {β w : ℝ} (hβ₀ : β₀ ≤ β) (hβH : β < H₀) (hw : σ ≤ w) :
    rightEdge H₀ β w ≤ rightEdge H₀ β₀ w := by
  have h₁ := sub_pos.mpr hβH
  have h₂ : 0 < H₀ - β₀ := by norm_num
  have hb : 0 ≤ σ - (1 - H₀) * (H₀ - w) := by
    dsimp [σ, H₀] at hw ⊢
    linarith only [hw]
  have identity (H v u : ℝ) (hu : H - u ≠ 0) (hv : H - v ≠ 0) :
      (rightEdge H v w - rightEdge H u w) * ((H - v) * (H - u)) =
      (u - v) * (σ - (1 - H) * (H - w)) := by
    unfold rightEdge
    field_simp
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (mul_pos h₂ h₁)
  rw [identity H₀ β₀ β h₁.ne' h₂.ne']
  exact mul_nonneg (sub_nonneg.mpr hβ₀) hb

private theorem narrow_placement {h f : ℝ} (hh : 0 < h) (hh₁ : h < 1)
    (hf : 0 < f) (hf₁ : f < 1) (hH : H₀ ≤ h) {X : Point} (hX : X ∈ halfSquare)
    (hm : 93 / 2000 ≤ minTriangleArea (anchorConfig h f X)) (hII : CellII h f X) :
    let w := X.2 - X.1
    σ ≤ w ∧ w ≤ wMax ∧ 31 / 300 + w / 9 ≤ X.1 ∧ X.1 ≤ 1 - (170 / 49) * w := by
  let β := 1 - f
  let w := X.2 - X.1
  have ⟨hw, hCeil⟩ := central_height hh hh₁ hf hf₁ hX hm hII
  have hβ : β < H₀ := by
    by_contra! h
    exact (not_lt_of_ge (hw.trans hCeil)) (height_ceiling_small (le_min hH h) (min_lt_of_left_lt hh₁))
  have hβ₁ : β < 1 := by dsimp [β]; linarith
  have hβh : min h β = β := min_eq_right (hβ.le.trans hH)
  change w ≤ heightCeiling (min h β) at hCeil
  rw [hβh] at hCeil
  obtain ⟨_, _, _, hL, _, hN, _, ha⟩ :=
    anchor_area_bounds h f σ hh hh₁ hf hf₁ (by norm_num) X hX (halfThreshold hm)
  have hβ₀ : β₀ ≤ β := by
    have hb := mul_le_mul_of_nonneg_right (sub_le_sub_left hH 1) (sub_nonneg.mpr hf₁.le)
    dsimp [σ, H₀, β₀, β] at *
    linarith only [ha, hb]
  have hL' := le_neg_of_abs_ge hL hII.1.le
  have hN' := le_neg_of_abs_ge hN hII.2.2.le
  obtain ⟨eL, _, eN⟩ := lineL_lineK_lineN_eq h f X
  rw [eL] at hL'
  rw [eN] at hN'
  have hright : X.1 ≤ rightEdge h β w := by
    unfold rightEdge
    apply (le_div_iff₀ (sub_pos.mpr (hβ.trans_le hH))).2
    dsimp only [β, w]
    nlinarith only [hN']
  have hr : X.1 ≤ 1 - (170 / 49) * w := by
    calc
      _ ≤ rightEdge h β w := hright
      _ ≤ rightEdge H₀ β w := rightEdge_height hH hβ hβ₁ hCeil
      _ ≤ rightEdge H₀ β₀ w := rightEdge_width hβ₀ hβ hw
      _ = _ := by norm_num [rightEdge]; ring
  have hl : 31 / 300 + w / 9 ≤ X.1 := by
    have hynonneg : 0 ≤ X.2 := hX.1.trans hX.2.1
    have hβ' : β ≤ 9 / 10 := by dsimp [H₀] at hβ; linarith only [hβ]
    have hm' := mul_le_mul_of_nonneg_right hβ' hynonneg
    dsimp [β, w, σ] at *
    linarith only [hL', hm']
  change σ ≤ w ∧ w ≤ wMax ∧ 31 / 300 + w / 9 ≤ X.1 ∧ X.1 ≤ 1 - (170 / 49) * w
  exact ⟨hw, by dsimp [wMax]; linarith only [hr, hl], hl, hr⟩

private theorem not_both_negative {p q w v : ℝ}
    (hw : σ ≤ w) (hv : σ ≤ v)
    (pl : 31 / 300 + w / 9 ≤ p) (qr : q ≤ 1 - (170 / 49) * v)
    (hA : p * v - q * w ≤ -σ) (hE : p * v - q * w + w - v ≤ -σ) : False := by
  have hw₀ : 0 ≤ w := (by norm_num : 0 ≤ σ).trans hw
  have hv₀ : 0 ≤ v := (by norm_num : 0 ≤ σ).trans hv
  have hp := mul_le_mul_of_nonneg_right pl hv₀
  have hq := mul_le_mul_of_nonneg_right qr hw₀
  have bound (z : ℝ) :
      (1 - 31 / 300) * z - (1579 / 441) * z ^ 2 < σ := by
    dsimp [σ]
    nlinarith only [sq_nonneg (z - (1 - 31 / 300) / (2 * (1579 / 441)))]
  rcases le_total v w with h | h
  · have hmul := mul_le_mul_of_nonneg_right h hv₀
    have hb := bound v
    dsimp [σ] at *
    nlinarith only [hp, hq, hmul, hb, hE]
  · have hmul := mul_le_mul_of_nonneg_right h hw₀
    have hb := bound w
    dsimp [σ] at *
    nlinarith only [hp, hq, hmul, hb, hA, h]

private theorem narrow_pair_impossible {P Q : Point} {h f : ℝ}
    (hmin : 93 / 2000 ≤ minTriangleArea (halfSquareConfig h f P Q))
    (hP : let w := P.2 - P.1
      σ ≤ w ∧ w ≤ wMax ∧ 31 / 300 + w / 9 ≤ P.1 ∧ P.1 ≤ 1 - (170 / 49) * w)
    (hQ : let v := Q.2 - Q.1
      σ ≤ v ∧ v ≤ wMax ∧ 31 / 300 + v / 9 ≤ Q.1 ∧ Q.1 ≤ 1 - (170 / 49) * v) : False := by
  let w := P.2 - P.1
  let v := Q.2 - Q.1
  let p := P.1
  let q := Q.1
  let DA := p * v - q * w
  let DE := DA + w - v
  change σ ≤ w ∧ w ≤ wMax ∧ 31 / 300 + w / 9 ≤ p ∧ p ≤ 1 - (170 / 49) * w at hP
  change σ ≤ v ∧ v ≤ wMax ∧ 31 / 300 + v / 9 ≤ q ∧ q ≤ 1 - (170 / 49) * v at hQ
  obtain ⟨hw, hw', pl, pr⟩ := hP
  obtain ⟨hv, hv', ql, qr⟩ := hQ
  have hA : σ ≤ |sarea (0, 0) P Q| := by
    have hh := two_le_abs (area_of_le_min hmin 0 4 5)
    change 2 * (93 / 2000) ≤ |sarea (0, 0) P Q| at hh
    convert hh using 1
    norm_num
  have hE : σ ≤ |sarea (1, 1) P Q| := by
    have hh := two_le_abs (area_of_le_min hmin 1 4 5)
    change 2 * (93 / 2000) ≤ |sarea (1, 1) P Q| at hh
    convert hh using 1
    norm_num
  have eA : sarea (0, 0) P Q = DA := by dsimp [DA, p, q, v, w, sarea]; ring
  have eE : sarea (1, 1) P Q = DE := by dsimp [DE, DA, p, q, v, w, sarea]; ring
  rw [eA] at hA
  rw [eE] at hE
  rcases le_abs'.1 hA with hAn | hAp <;> rcases le_abs'.1 hE with hEn | hEp
  · exact not_both_negative hw hv pl qr hAn hEn
  · change p * v - q * w ≤ -σ at hAn
    change σ ≤ p * v - q * w + w - v at hEp
    dsimp [σ, wMax] at *
    linarith only [hw', hv, hAn, hEp]
  · change σ ≤ p * v - q * w at hAp
    change p * v - q * w + w - v ≤ -σ at hEn
    dsimp [σ, wMax] at *
    linarith only [hv', hw, hAp, hEn]
  · change σ ≤ p * v - q * w at hAp
    change σ ≤ p * v - q * w + w - v at hEp
    exact not_both_negative hv hw ql pr (by linarith only [hAp]) (by linarith only [hEp])

private theorem central_contact_bound {h f : ℝ} (hh : 0 < h) (hh₁ : h < 1)
    (hf : 0 < f) (hf₁ : f < 1) {P Q : Point}
    (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (halfSquareConfig h f P Q))
    (pII : CellII h f P) (qII : CellII h f Q) : h < H₀ := by
  by_contra! hlarge
  have hPm := hmin.trans (min_anchor_le h f P Q).1
  have hQm := hmin.trans (min_anchor_le h f P Q).2
  exact narrow_pair_impossible hmin
    (narrow_placement hh hh₁ hf hf₁ hlarge hP hPm pII)
    (narrow_placement hh hh₁ hf hf₁ hlarge hQ hQm qII)

/-- The two anchored contact offsets in a competitive half-square are both
strictly below `89/100`. -/
theorem half_contact_bounds {h f : ℝ} (hh : 0 < h) (hh₁ : h < 1)
    (hf : 0 < f) (hf₁ : f < 1) {P Q : Point}
    (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (halfSquareConfig h f P Q)) :
    h < 89 / 100 ∧ 1 - f < 89 / 100 := by
  have hPm := hmin.trans (min_anchor_le h f P Q).1
  have hQm := hmin.trans (min_anchor_le h f P Q).2
  have hρP := rho_symmetry h f P P Q
  have hρQ := rho_symmetry h f Q P Q
  have hPm' : 93 / 2000 ≤ minTriangleArea (anchorConfig (1 - f) (1 - h) (rho P)) := by
    rwa [rho_anchor_min]
  have hQm' : 93 / 2000 ≤ minTriangleArea (anchorConfig (1 - f) (1 - h) (rho Q)) := by
    rwa [rho_anchor_min]
  have refl_bounds {X : Point} (hX : X ∈ halfSquare)
      (hm : 93 / 2000 ≤ minTriangleArea (anchorConfig (1 - f) (1 - h) (rho X)))
      (hIII : CellIII h f X) : h < H₀ ∧ 1 - f < H₀ := by
    obtain ⟨hρ, _, _, _, _, hcell, _, _⟩ := rho_symmetry h f X P Q
    have hx := mixed_contact_bounds (sub_pos.mpr hf₁) (by linarith) (sub_pos.mpr hh₁)
      (by linarith) (hρ.2 hX) hm (hcell.1 hIII)
    exact ⟨by linarith only [hx.2], hx.1⟩
  rcases Endpoint.three_cells_cover hh hh₁ hf hf₁ hP hPm with hI | pII | hIII
  · exact mixed_contact_bounds hh hh₁ hf hf₁ hP hPm hI
  · rcases Endpoint.three_cells_cover hh hh₁ hf hf₁ hQ hQm with hI | qII | hIII
    · exact mixed_contact_bounds hh hh₁ hf hf₁ hQ hQm hI
    · refine ⟨central_contact_bound hh hh₁ hf hf₁ hP hQ hmin pII qII, ?_⟩
      exact central_contact_bound (sub_pos.mpr hf₁) (by linarith) (sub_pos.mpr hh₁) (by linarith)
        (hρP.1.2 hP) (hρQ.1.2 hQ) (by rwa [min_rho])
        (hρP.2.2.2.2.2.2.1.1 pII) (hρQ.2.2.2.2.2.2.1.1 qII)
    · exact refl_bounds hQ hQm' hIII
  · exact refl_bounds hP hPm' hIII


/-- All points in a normalized opposite-corner configuration lie in the square. -/
theorem square_of_isC2 {P : Fin 10 → Point} (hP : IsC2 P) : ∀ i, P i ∈ unitSquare := by
  obtain ⟨h, b, d, f, W, X, Y, Z, ⟨hd, hdh, hh, hf, hfb, hb⟩,
    hW, hX, hY, hZ, _, _, rfl⟩ := hP
  intro i
  fin_cases i
  exacts [by norm_num [c2Config, unitSquare], by norm_num [c2Config, unitSquare],
    ⟨le_rfl, zero_le_one, hd.le.trans hdh, hh.le⟩,
    ⟨hf.le.trans hfb, hb.le, le_rfl, zero_le_one⟩,
    ⟨zero_le_one, le_rfl, hd.le, hdh.trans hh.le⟩,
    ⟨hf.le, hfb.trans hb.le, zero_le_one, le_rfl⟩, hW, hX, hY, hZ]

/-- A free index differs from each of the six anchor indices. -/
theorem free_ne_anchors {u : Fin 10} (hu : 6 ≤ u.val) :
    u ≠ 0 ∧ u ≠ 1 ∧ u ≠ 2 ∧ u ≠ 3 ∧ u ≠ 4 ∧ u ≠ 5 := by
  fin_cases u <;> first | contradiction | decide

/-- The two upper free points and the four anchors of their half preserve
the minimum-area threshold. -/
theorem c2_upper_pair {h b d f : ℝ} {W X Y Z : Point}
    (hC2 : IsC2 (c2Config h b d f W X Y Z))
    (hmin : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z)) :
    let P := c2Config h b d f W X Y Z
    ∃ i j : Fin 10, i ≠ j ∧ i ∈ upper P ∧ j ∈ upper P ∧
      P i ∈ halfSquare ∧ P j ∈ halfSquare ∧
      93 / 2000 ≤ minTriangleArea (halfSquareConfig h f (P i) (P j)) := by
  classical
  dsimp only
  let P := c2Config h b d f W X Y Z
  have hP := square_of_isC2 hC2
  obtain ⟨i, j, hij, hu⟩ := Finset.card_eq_two.1 (diagonal_balance hC2 hmin).1
  have hi : i ∈ upper P := by rw [hu]; simp
  have hj : j ∈ upper P := by rw [hu]; simp
  have hi' : 6 ≤ i.val ∧ (P i).1 < (P i).2 := by simpa [upper] using hi
  have hj' : 6 ≤ j.val ∧ (P j).1 < (P j).2 := by simpa [upper] using hj
  refine ⟨i, j, hij, hi, hj, ?_, ?_, ?_⟩
  · exact ⟨(hP i).1, hi'.2.le, (hP i).2.2.2⟩
  · exact ⟨(hP j).1, hj'.2.le, (hP j).2.2.2⟩
  · refine min_sub hmin _ ![0, 1, 2, 5, i, j] (by decide) ?_ ?_
    · rw [← List.nodup_ofFn]
      simp [List.ofFn_succ]
      have hin := free_ne_anchors hi'.1
      have hjn := free_ne_anchors hj'.1
      tauto
    · intro u
      fin_cases u <;> rfl

/-- Transposing the lower half gives the corresponding six-point
configuration at the same minimum-area threshold. -/
theorem c2_lower_pair {h b d f : ℝ} {W X Y Z : Point}
    (hC2 : IsC2 (c2Config h b d f W X Y Z))
    (hmin : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z)) :
    let P := c2Config h b d f W X Y Z
    ∃ i j : Fin 10, i ≠ j ∧ i ∈ lower P ∧ j ∈ lower P ∧
      swapPt (P i) ∈ halfSquare ∧ swapPt (P j) ∈ halfSquare ∧
      93 / 2000 ≤ minTriangleArea (halfSquareConfig b d (swapPt (P i)) (swapPt (P j))) := by
  classical
  dsimp only
  let P := c2Config h b d f W X Y Z
  have hP := square_of_isC2 hC2
  obtain ⟨i, j, hij, hl⟩ := Finset.card_eq_two.1 (diagonal_balance hC2 hmin).2
  have hi : i ∈ lower P := by rw [hl]; simp
  have hj : j ∈ lower P := by rw [hl]; simp
  have hi' : 6 ≤ i.val ∧ (P i).2 < (P i).1 := by simpa [lower] using hi
  have hj' : 6 ≤ j.val ∧ (P j).2 < (P j).1 := by simpa [lower] using hj
  refine ⟨i, j, hij, hi, hj, ?_, ?_, ?_⟩
  · exact ⟨(hP i).2.2.1, hi'.2.le, (hP i).2.1⟩
  · exact ⟨(hP j).2.2.1, hj'.2.le, (hP j).2.1⟩
  · let swap : SquareSymmetry := ⟨true, false, false⟩
    let g : Fin 6 → Fin 10 := ![0, 1, 3, 4, i, j]
    have hg : Function.Injective g := by
      rw [← List.nodup_ofFn]
      simp [g, List.ofFn_succ]
      have hin := free_ne_anchors hi'.1
      have hjn := free_ne_anchors hj'.1
      tauto
    have he : halfSquareConfig b d (swapPt (P i)) (swapPt (P j)) =
        swap.apply ∘ (P ∘ g) := by
      funext u
      fin_cases u <;> rfl
    rw [he, SquareSymmetry.minTriangleArea_comp]
    exact hmin.trans (le_min_comp (by decide) P hg)

/-- All four contact offsets in a competitive normalized opposite-corner
configuration are strictly below `89/100`. -/
theorem c2_contact_bounds {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC2 : IsC2 (c2Config h b d f W X Y Z))
    (hmin : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z)) :
    h < 89 / 100 ∧ b < 89 / 100 ∧ 1 - f < 89 / 100 ∧ 1 - d < 89 / 100 := by
  obtain ⟨hd, hdh, hh, hf, hfb, hb⟩ := hA
  obtain ⟨i, j, _, _, _, hi, hj, hminUpper⟩ := c2_upper_pair hC2 hmin
  obtain ⟨k, l, _, _, _, hk, hl, hminLower⟩ := c2_lower_pair hC2 hmin
  have htop := half_contact_bounds (hd.trans_le hdh) hh hf (hfb.trans_lt hb) hi hj hminUpper
  have hbottom := half_contact_bounds (hf.trans_le hfb) hb hd (hdh.trans_lt hh) hk hl hminLower
  exact ⟨htop.1, hbottom.1, htop.2, hbottom.2⟩

end Heilbronn.Ten.OppositeCorners
