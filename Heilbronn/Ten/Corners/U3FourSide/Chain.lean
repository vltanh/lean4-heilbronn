module

public import Heilbronn.Common.Basic

/-!
# Exclusion of a single lower hull chain

Three consecutive ear determinants force the middle point to be more than
the available strip height from the endpoint chord.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3FourSide

local notation "σ" => ((93 : ℝ) / 1000)
local notation "r₀" => ((31 : ℝ) / 100)

private theorem chain_weight_bound {l r u v : ℝ}
    (hu : σ ≤ u) (hv : σ ≤ v) (hl : u + σ ≤ l) (hr : v + σ ≤ r)
    (hD : l + r ≤ 1) :
    (96 / 25 : ℝ) * (u * v) ≤ r * v + l * r + l * u := by
  have u0 : 0 < u := by linarith only [hu]
  have v0 : 0 < v := by linarith only [hv]
  have h₁ := mul_le_mul (show u ≤ l - σ by linarith only [hl])
    (show v ≤ r - σ by linarith only [hr]) v0.le
    (show 0 ≤ l - σ by linarith only [hl, hu])
  have h₂ := mul_nonneg (sub_nonneg.mpr hD) (show 0 ≤ l + r - 4 * σ by
    linarith only [hu, hv, hl, hr])
  have h₃ : (36 / 25 : ℝ) * (u * v) ≤ l * r := by
    nlinarith only [h₁, h₂, sq_nonneg (l - r), hD]
  let a := r * v
  let b := l * u
  let w := u * v
  have hw : 0 < w := mul_pos u0 v0
  have hab : (36 / 25 : ℝ) * w ^ 2 ≤ a * b := by
    have h := mul_le_mul_of_nonneg_right h₃ hw.le
    dsimp [a, b, w] at *
    linarith only [h]
  have hsum : (12 / 5 : ℝ) * w ≤ a + b := by
    by_contra! h
    have ha : 0 ≤ a := mul_nonneg (by linarith only [hr, hv]) v0.le
    have hb : 0 ≤ b := mul_nonneg (by linarith only [hl, hu]) u0.le
    have hsg : 0 < 12 / 5 * w + (a + b) := by linarith only [hw, ha, hb]
    nlinarith only [mul_pos (sub_pos.mpr h) hsg, sq_nonneg (a - b), hab]
  dsimp [a, b, w] at hsum
  linarith only [hsum, h₃]

/-- Three positive consecutive ear areas exclude one chain. -/
theorem positive_chain_false (V : Fin 5 → Point)
    (hY : ∀ i, 0 ≤ (V i).2 ∧ (V i).2 ≤ r₀)
    (hD : (V 4).1 - (V 0).1 ≤ 1)
    (hd₁ : σ ≤ (V 1).1 - (V 0).1) (hd₂ : σ ≤ (V 2).1 - (V 1).1)
    (hd₃ : σ ≤ (V 3).1 - (V 2).1) (hd₄ : σ ≤ (V 4).1 - (V 3).1)
    (ha : σ ≤ sarea (V 0) (V 1) (V 2))
    (hb : σ ≤ sarea (V 1) (V 2) (V 3))
    (hc : σ ≤ sarea (V 2) (V 3) (V 4)) : False := by
  let d := (V 4).1 - (V 0).1
  let l := (V 2).1 - (V 0).1
  let r := (V 4).1 - (V 2).1
  let u := (V 2).1 - (V 1).1
  let v := (V 3).1 - (V 2).1
  let f := r * (V 0).2 + l * (V 4).2 - d * (V 2).2
  have u0 : 0 < u := by dsimp [u]; linarith only [hd₂]
  have v0 : 0 < v := by dsimp [v]; linarith only [hd₃]
  have hl : u + σ ≤ l := by dsimp [u, l]; linarith only [hd₁]
  have hr : v + σ ≤ r := by dsimp [v, r]; linarith only [hd₄]
  have hD' : l + r = d := by unfold l r d; ring
  have hl0 : 0 ≤ l := by linarith only [hl, u0]
  have hr0 : 0 ≤ r := by linarith only [hr, v0]
  have hd0 : 0 ≤ d := by linarith only [hD', hl0, hr0]
  have hf : f ≤ r₀ := by
    dsimp [f]
    have hsum : r * r₀ + l * r₀ = d * r₀ := by rw [← add_mul, add_comm r l, hD']
    linarith only [mul_le_mul_of_nonneg_left (hY 0).2 hr0,
      mul_le_mul_of_nonneg_left (hY 4).2 hl0, mul_nonneg hd0 (hY 2).1,
      hsum, (show d ≤ 1 from hD)]
  have hi : u * v * f =
      r * v * sarea (V 0) (V 1) (V 2) +
        l * r * sarea (V 1) (V 2) (V 3) +
        l * u * sarea (V 2) (V 3) (V 4) := by
    unfold f d l r u v sarea
    ring
  have he := chain_weight_bound (show σ ≤ u from hd₂) (show σ ≤ v from hd₃) hl hr
    (hD' ▸ hD)
  have bound : ((96 / 25 : ℝ) * σ) * (u * v) ≤ r₀ * (u * v) := by
    linarith only [hi, mul_le_mul_of_nonneg_left ha (mul_nonneg hr0 v0.le),
      mul_le_mul_of_nonneg_left hb (mul_nonneg hl0 hr0),
      mul_le_mul_of_nonneg_left hc (mul_nonneg hl0 u0.le),
      mul_le_mul_of_nonneg_right hf (mul_nonneg u0.le v0.le),
      mul_le_mul_of_nonneg_left he (show 0 ≤ σ by norm_num)]
  have h := le_of_mul_le_mul_right bound (mul_pos u0 v0)
  norm_num at h

/-- The same contradiction holds for the opposite orientation of the chain. -/
theorem negative_chain_false (V : Fin 5 → Point)
    (hY : ∀ i, 0 ≤ (V i).2 ∧ (V i).2 ≤ r₀)
    (hD : (V 4).1 - (V 0).1 ≤ 1)
    (hd₁ : σ ≤ (V 1).1 - (V 0).1) (hd₂ : σ ≤ (V 2).1 - (V 1).1)
    (hd₃ : σ ≤ (V 3).1 - (V 2).1) (hd₄ : σ ≤ (V 4).1 - (V 3).1)
    (ha : σ ≤ -sarea (V 0) (V 1) (V 2))
    (hb : σ ≤ -sarea (V 1) (V 2) (V 3))
    (hc : σ ≤ -sarea (V 2) (V 3) (V 4)) : False := by
  let w (X : Point) : Point := (X.1, r₀ - X.2)
  have e (U V W : Point) : sarea (w U) (w V) (w W) = -sarea U V W := by
    unfold w sarea
    ring
  exact positive_chain_false (w ∘ V) (fun i => ⟨sub_nonneg.mpr (hY i).2, by
    change r₀ - (V i).2 ≤ r₀
    linarith only [(hY i).1]⟩) hD hd₁ hd₂ hd₃ hd₄
    (by simpa only [Function.comp_apply, e] using ha)
    (by simpa only [Function.comp_apply, e] using hb)
    (by simpa only [Function.comp_apply, e] using hc)

end Heilbronn.Ten.Corners.U3FourSide
