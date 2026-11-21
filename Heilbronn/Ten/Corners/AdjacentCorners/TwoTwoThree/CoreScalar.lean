module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.ContactParameters

/-!
# Scalar bounds for the rational core box
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

local notation "σ" => ((93 : ℝ) / 1000)
local notation "Ω₀" => ((271 : ℝ) / 500)

/-- The height bound for the bottom contact as a function of b. -/
def contactHeightCap (b : ℝ) : ℝ := (1 - σ / Ω₀) * (1 - Ω₀ / (1 - b))

/-- Decreasing the support area to Ω₀ can only increase the bound
for the height of the bottom contact. -/
theorem contact_height_bound {b Ω h ρ k : ℝ} (hb : 3 * σ ≤ b) (hΩ : Ω₀ ≤ Ω)
    (hΩw : Ω ≤ 1 - b) (hh0 : 0 ≤ h) (hρ : 0 ≤ ρ)
    (hh : h ≤ 1 - σ / Ω) (hρ' : ρ ≤ 1 - Ω / (1 - b)) (hk : k = h * ρ) :
    k ≤ contactHeightCap b := by
  let w := 1 - b
  have Ω0 : 0 < Ω := lt_of_lt_of_le (by norm_num) hΩ
  have w0 : 0 < w := Ω0.trans_le hΩw
  have first : k ≤ (1 - σ / Ω) * (1 - Ω / w) := hk ▸ mul_le_mul hh hρ' hρ (hh0.trans hh)
  have e : contactHeightCap b - (1 - σ / Ω) * (1 - Ω / w) =
      (Ω - Ω₀) * (1 / w - σ / (Ω * Ω₀)) := by
    unfold contactHeightCap
    change (1 - σ / Ω₀) * (1 - Ω₀ / w) - (1 - σ / Ω) * (1 - Ω / w) = _
    field_simp [Ω0.ne', w0.ne']
    ring
  have hc : σ / (Ω * Ω₀) ≤ 1 / w := by
    rw [div_le_div_iff₀ (mul_pos Ω0 (by norm_num)) w0, one_mul]
    have h1 := mul_le_mul_of_nonneg_right hΩ (show 0 ≤ Ω₀ by norm_num)
    have hw : w ≤ 721 / 1000 := by unfold w; linarith only [hb]
    linarith only [h1, hw]
  have hnon : 0 ≤ contactHeightCap b - (1 - σ / Ω) * (1 - Ω / w) := by
    rw [e]
    exact mul_nonneg (sub_nonneg.mpr hΩ) (sub_nonneg.mpr hc)
  exact first.trans (sub_nonneg.mp hnon)

/-- On the relevant interval the bridge term b times the height cap decreases. -/
theorem bridge_height_anti {b b₀ : ℝ} (hb₀ : 3 * σ ≤ b₀) (hle : b₀ ≤ b) (hb : b < 1) :
    b * contactHeightCap b ≤ b₀ * contactHeightCap b₀ := by
  have w0 : 0 < 1 - b := sub_pos.mpr hb
  have v0 : 0 < 1 - b₀ := sub_pos.mpr (hle.trans_lt hb)
  have e : b₀ * contactHeightCap b₀ - b * contactHeightCap b =
      (1 - σ / Ω₀) * (b - b₀) * (Ω₀ / ((1 - b) * (1 - b₀)) - 1) := by
    unfold contactHeightCap
    field_simp [w0.ne', v0.ne']
    ring
  have hp : (1 - b) * (1 - b₀) ≤ Ω₀ := by
    have h₁ : 1 - b₀ ≤ (721 / 1000 : ℝ) := by linarith only [hb₀]
    have h₂ : 1 - b ≤ (721 / 1000 : ℝ) := by linarith only [h₁, hle]
    have hh := mul_le_mul h₂ h₁ v0.le (by norm_num : (0 : ℝ) ≤ 721 / 1000)
    linarith only [hh]
  have h : 0 ≤ b₀ * contactHeightCap b₀ - b * contactHeightCap b := by
    rw [e]
    refine mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)) (sub_nonneg.mpr ?_)
    exact (one_le_div (mul_pos w0 v0)).mpr hp
  exact sub_nonneg.mp h

/-- A previously proved bottom bound improves the bound on the left
contact through the EBH clearance. -/
theorem bootstrap_left {b b₀ a a₀ l l₀ k : ℝ} (hb₀ : 3 * σ ≤ b₀) (hbb : b₀ ≤ b)
    (hb : b < 1) (hba : a ≤ a₀) (hl : 0 ≤ l) (hk : k ≤ contactHeightCap b)
    (hf : σ ≤ l * (a - b) + b * k) (hden : 0 < a₀ - b₀)
    (hnum : l₀ * (a₀ - b₀) + b₀ * contactHeightCap b₀ < σ) :
    l₀ ≤ l := by
  have h := bridge_height_anti hb₀ hbb hb
  have bb : 0 ≤ b := by linarith only [hb₀, hbb]
  have ha : a - b ≤ a₀ - b₀ := by linarith only [hba, hbb]
  have hmp := mul_le_mul_of_nonneg_left ha hl
  have hmk := mul_le_mul_of_nonneg_left hk bb
  by_contra! hn
  linarith only [h, hmp, hmk, hf, hnum, mul_lt_mul_of_pos_right hn hden]

/-- The left fan increases the bottom bound after each bootstrap. -/
theorem bootstrap_bottom {b l l₀ b₀ : ℝ} (h : 3 * σ ≤ b * (1 - l))
    (hb : 0 ≤ b) (hl : l₀ ≤ l) (hl₁ : l₀ < 1) (hf : b₀ * (1 - l₀) < 3 * σ) :
    b₀ ≤ b := by
  by_contra! hn
  have h1 := mul_le_mul_of_nonneg_left (show 1 - l ≤ 1 - l₀ by linarith only [hl]) hb
  have h2 := mul_lt_mul_of_pos_right hn (sub_pos.mpr hl₁)
  linarith only [h, h1, h2, hf]

/-- The central endpoint function decreases on the interval used in the box. -/
theorem central_ratio_anti {u v : ℝ} (hu : 3 / 4 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    centralRatio v ≤ centralRatio u := by
  have u2 : 0 < 2 - u := by linarith only [huv, hv]
  have v2 : 0 < 2 - v := by linarith only [hv]
  have hw : (2 - u) * (2 - v) ≤ (5 / 4) * (5 / 4) := by
    have h1 : 2 - u ≤ (5 / 4 : ℝ) := by linarith only [hu]
    have h2 : 2 - v ≤ (5 / 4 : ℝ) := by linarith only [h1, huv]
    exact mul_le_mul h1 h2 v2.le (by norm_num)
  have hm : 0 ≤ 2 * (u + v) - u * v - 2 := by linarith only [hw]
  unfold centralRatio
  rw [div_le_div_iff₀ v2 u2]
  have e : u * (1 - u) * (2 - v) - v * (1 - v) * (2 - u) =
      (v - u) * (2 * (u + v) - u * v - 2) := by ring
  exact sub_nonneg.mp (e ▸ mul_nonneg (sub_nonneg.mpr huv) hm)

private theorem too_large_contact {m n η : ℝ} (hm : 0 ≤ m) (hm₁ : m ≤ 1)
    (hn : 209 / 250 ≤ n) (hf : η ≤ m * (1 - n))
    (hη : 93 / 704 ≤ η) (hG : η ≤ centralRatio m) : False := by
  have upper : η ≤ (41 / 250) * m := by
    have hh := mul_le_mul_of_nonneg_left (show 1 - n ≤ 41 / 250 by linarith only [hn]) hm
    linarith only [hf, hh]
  have hl : (11625 / 14432 : ℝ) ≤ m := by linarith only [upper, hη]
  have h := central_ratio_anti (show (3 / 4 : ℝ) ≤ 11625 / 14432 by norm_num) hl hm₁
  have c : centralRatio (11625 / 14432) < (93 / 704 : ℝ) := by norm_num [centralRatio]
  linarith only [h, c, hη, hG]

/-- Both normalized contacts are bounded above by 0.836. -/
theorem contact_parameters_small {h β η : ℝ} (hh : 0 ≤ h) (hβ : 0 ≤ β)
    (hh₁ : h ≤ 1) (hβ₁ : β ≤ 1) (hη : 93 / 704 ≤ η)
    (hH : η ≤ h * (1 - β)) (hB : η ≤ β * (1 - h))
    (hG : η ≤ centralRatio (min h β)) : h < 209 / 250 ∧ β < 209 / 250 := by
  rcases le_total h β with hle | hle
  · rw [min_eq_left hle] at hG
    have h : β < 209 / 250 := lt_of_not_ge (fun hn => too_large_contact hh hh₁ hn hH hη hG)
    exact ⟨hle.trans_lt h, h⟩
  · rw [min_eq_right hle] at hG
    have h : h < 209 / 250 := lt_of_not_ge (fun hn => too_large_contact hβ hβ₁ hn hB hη hG)
    exact ⟨h, hle.trans_lt h⟩

/-- The central endpoint bound strengthens the physical horizontal cap. -/
theorem horizontal_contact_small {a b h β Ω : ℝ}
    (hb : 0 ≤ b) (hΩ : Ω₀ ≤ Ω) (hΩw : Ω ≤ 1 - b)
    (hh₁ : h < 1) (hβ₁ : β < 1) (hβ : 0 ≤ β)
    (ha : a ≤ b + h * (1 - b))
    (hη : 93 / 704 ≤ σ / Ω)
    (hB : σ ≤ β * (1 - h) * Ω)
    (hG : σ / Ω ≤ centralRatio (min h β)) : a < 177 / 200 := by
  let w := 1 - b
  let ε : ℝ := 23 / 200
  have w0 : 0 < w := lt_of_lt_of_le (by norm_num) (hΩ.trans hΩw)
  have Ω0 : 0 < Ω := lt_of_lt_of_le (by norm_num) hΩ
  have ε0 : 0 < ε := by unfold ε; norm_num
  by_contra! hn
  have hh : 1 - ε / w ≤ h := by
    rw [sub_le_iff_le_add]
    have hhw : (1 - h) * w ≤ ε := by
      unfold w ε
      linarith only [ha, hn]
    have h := (le_div_iff₀ w0).mpr hhw
    linarith only [h]
  have he : (1 - h) * w ≤ ε := by
    have h := mul_le_mul_of_nonneg_right hh w0.le
    have eq : (1 - ε / w) * w = w - ε := by rw [sub_mul, one_mul, div_mul_cancel₀ _ w0.ne']
    rw [eq] at h
    linarith only [h]
  have hB' : σ / ε ≤ β := by
    rw [div_le_iff₀ ε0]
    calc
      σ ≤ β * (1 - h) * Ω := hB
      _ ≤ β * (1 - h) * w := mul_le_mul_of_nonneg_left hΩw (mul_nonneg hβ (sub_nonneg.mpr hh₁.le))
      _ = β * ((1 - h) * w) := by ring
      _ ≤ β * ε := mul_le_mul_of_nonneg_left he hβ
  have hfirst : (3 / 4 : ℝ) ≤ 1 - ε / w := by
    have hd : ε / w ≤ 1 / 4 := by
      rw [div_le_iff₀ w0]
      unfold ε
      linarith only [show Ω₀ ≤ w from hΩ.trans hΩw]
    linarith only [hd]
  rcases le_total β h with hle | hle
  · rw [min_eq_right hle] at hG
    have he : (3 / 4 : ℝ) ≤ σ / ε := by unfold ε; norm_num
    have hg := central_ratio_anti he hB' hβ₁.le
    have hbad : centralRatio (σ / ε) < (93 / 704 : ℝ) := by norm_num [centralRatio, ε]
    linarith only [hG, hg, hbad, hη]
  · rw [min_eq_left hle] at hG
    have hSm : σ / w ≤ σ / Ω := div_le_div_of_nonneg_left (by norm_num) Ω0 hΩw
    have h := hSm.trans (hG.trans (central_ratio_anti hfirst hh hh₁.le))
    have hplus : 0 < w + ε := add_pos w0 ε0
    have eq : centralRatio (1 - ε / w) = ε * (w - ε) / (w * (w + ε)) := by
      unfold centralRatio
      have hd : 2 - (1 - ε / w) ≠ 0 := by
        have h := div_nonneg ε0.le w0.le
        linarith only [h]
      apply (div_eq_div_iff hd (mul_ne_zero w0.ne' hplus.ne')).2
      field_simp [w0.ne']
      ring
    rw [eq, div_le_div_iff₀ w0 (mul_pos w0 hplus)] at h
    have h' : σ * (w + ε) ≤ ε * (w - ε) := by
      apply le_of_mul_le_mul_right _ w0
      linarith only [h]
    unfold ε w at h'
    linarith only [h', hb]

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
