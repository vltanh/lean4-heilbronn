module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.CoreGeometry

/-!
# Parameters of the central supporting triangle
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

open Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)
local notation "t" => ((93 : ℝ) / 2000)

/-- The central endpoint-five bound as a function of the smaller contact parameter. -/
def centralRatio (a : ℝ) : ℝ := a * (1 - a) / (2 - a)

private theorem ratio_cap {h f η : ℝ} {X : Point} (hN : HSNormal h f X) (hη : 0 < η)
    (hm : η / 2 ≤ minTriangleArea (hsConfig h f X)) (hII : InCellII hsA hsE (hsH h) (hsF f) X) :
    η ≤ centralRatio (min h (1 - f)) := by
  obtain ⟨hw, -, -, -, hK, hNN, -, -, -, -, -⟩ := hsNormal_area_bounds hN hη hm
  have hh0 := hN.1
  have hh1 := hN.2.1
  let β := 1 - f
  have β0 : 0 < β := sub_pos.mpr hN.2.2.2.1
  rcases le_total β h with hle | hle
  · rw [min_eq_right hle]
    have hk := (inCellII_bound hN hη hm hII).1 hle
    change η ≤ β * f / (1 + f) at hk
    unfold centralRatio β
    convert hk using 1
    ring
  · rw [min_eq_left hle]
    have hKpos := hII.2.1
    have hNneg := hII.2.2
    rw [sarea_EHX] at hKpos
    rw [sarea_HFX] at hNneg
    rw [abs_of_pos hKpos] at hK
    rw [abs_of_neg hNneg] at hNN
    have hx : η * (2 - h) ≤ h * (1 - X.2) := by
      linarith only [hK, mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hh1.le)]
    have e1 := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hle)
    have e2 := mul_le_mul_of_nonneg_left hw (mul_nonneg hh0.le (sub_nonneg.mpr hh1.le))
    have hs : η + (1 - h) * (X.2 - X.1) + (β - h) * (1 - X.2) ≤ (1 - h) * β := by
      unfold β
      linarith only [hNN]
    have e3 := mul_le_mul_of_nonneg_left hs hh0.le
    have he : β * (η * (2 - h)) ≤ β * (h * (1 - h)) := by
      linarith only [e1, e2, e3]
    unfold centralRatio
    rw [le_div_iff₀ (by linarith only [hh1] : 0 < 2 - h)]
    exact le_of_mul_le_mul_left he β0

/-- Physical parameters of the two support contacts. -/
structure ContactParameters (b : ℝ) (R H F : Point) (h β : ℝ) : Prop where
  h_pos : 0 < h
  h_lt : h < 1
  beta_pos : 0 < β
  beta_lt : β < 1
  hx : H.1 = b + h * (R.1 - b)
  hy : H.2 = h * R.2
  fx : F.1 = R.1 + (1 - β) * (1 - R.1)
  fy : F.2 = 1 - β * (1 - R.2)
  h_area : σ ≤ h * (1 - β) * sarea ptC (ptB b) R
  beta_area : σ ≤ β * (1 - h) * sarea ptC (ptB b) R
  central : σ / sarea ptC (ptB b) R ≤ centralRatio (min h β)

private theorem normalized_II {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (Config : RightSupport P b r j k x R) :
    ∃ (a b₀ c d e g h₀ f₀ : ℝ),
      a * d - b₀ * c = 1 / sarea ptC (ptB b) R ∧
      affineMap a b₀ c d e g ptC = hsA ∧ affineMap a b₀ c d e g (ptB b) = hsE ∧
      affineMap a b₀ c d e g (P (r k)) = hsH h₀ ∧ affineMap a b₀ c d e g (P (r j)) = hsF f₀ ∧
      HSNormal h₀ f₀ (affineMap a b₀ c d e g (P (r x))) ∧
      σ / sarea ptC (ptB b) R / 2 ≤ minTriangleArea (hsConfig h₀ f₀ (affineMap a b₀ c d e g (P (r x)))) ∧
      InCellII hsA hsE (hsH h₀) (hsF f₀) (affineMap a b₀ c d e g (P (r x))) := by
  obtain ⟨a, b₀, c, d, e, g, h, f, hd, hA, hE, -, hH, hF, hN⟩ := exists_affineMap_hsNormal Config.frame
  let T := affineMap a b₀ c d e g
  let X := P (r x)
  let Ω := sarea ptC (ptB b) R
  let Q : Fin 5 → Point := ![ptC, ptB b, P (r k), P (r j), X]
  have Ω0 : 0 < Ω := Config.frame.1
  have eq : T ∘ Q = hsConfig h f (T X) := by
    funext i
    fin_cases i
    exacts [hA, hE, hH, hF, rfl]
  have hm : σ / Ω / 2 ≤ minTriangleArea (hsConfig h f (T X)) := by
    rw [← eq]
    unfold T
    rw [minTriangleArea_affineMap, hd, abs_of_pos (one_div_pos.mpr Ω0)]
    have hq : t ≤ minTriangleArea Q := right_min F Config.hbne.symm Config.fxne Config.hxne
    have hh := mul_le_mul_of_nonneg_left hq (one_div_pos.mpr Ω0).le
    linarith only [hh, show σ / Ω / 2 = (1 / Ω) * t by ring]
  have eL : sarea hsA (hsF f) (T X) < 0 := by
    rw [← hA, ← hF]
    unfold T
    rw [sarea_affineMap, hd, sarea_swap₁₂ (P (r j)) ptC]
    exact mul_neg_of_pos_of_neg (one_div_pos.mpr Ω0) (neg_neg_of_pos (right_cell_II F Config).1.2.2)
  have eK : 0 < sarea hsE (hsH h) (T X) := by
    rw [← hE, ← hH]
    unfold T
    rw [sarea_affineMap, hd]
    exact mul_pos (one_div_pos.mpr Ω0) (right_cell_II F Config).2.2.1
  have hcase := (hsNormal_five_cells hN (div_pos (by norm_num) Ω0) hm).1
  have actual : InCellII hsA hsE (hsH h) (hsF f) (T X) := by
    rcases hcase with h | h | h | h | h
    · exact (lt_asymm eL h.1).elim
    · exact h
    · exact (lt_asymm eK h.2.1).elim
    · exact (lt_asymm eL h.1).elim
    · exact (lt_asymm eL h.1).elim
  exact ⟨a, b₀, c, d, e, g, h, f, hd, hA, hE, hH, hF, hN, hm, actual⟩

/-- Both physical support contacts have the central parameters of the manuscript. -/
theorem contact_parameters {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (Config : RightSupport P b r j k x R) :
    ∃ h β, ContactParameters b R (P (r j)) (P (r k)) h β := by
  let H := P (r j)
  let K := P (r k)
  let C := ptC
  let B := ptB b
  let Ω := sarea C B R
  obtain ⟨c₁, β, hc₁, hβ, eβ, hK⟩ := Config.frame.2.1
  obtain ⟨c₂, h, hc₂, hh, eh, hH⟩ := Config.frame.2.2.1
  have hx : H.1 = b + h * (R.1 - b) := by
    change c₂ • B + h • R = H at hH
    rw [← hH]
    unfold B ptB
    change c₂ * b + h * R.1 = b + h * (R.1 - b)
    linear_combination b * eh
  have hy : H.2 = h * R.2 := by
    change c₂ • B + h • R = H at hH
    rw [← hH]
    unfold B ptB
    change c₂ * 0 + h * R.2 = h * R.2
    ring
  have kx : K.1 = R.1 + (1 - β) * (1 - R.1) := by
    change c₁ • C + β • R = K at hK
    rw [← hK]
    unfold C ptC
    change c₁ * 1 + β * R.1 = R.1 + (1 - β) * (1 - R.1)
    linear_combination eβ
  have ky : K.2 = 1 - β * (1 - R.2) := by
    change c₁ • C + β • R = K at hK
    rw [← hK]
    unfold C ptC
    change c₁ * 1 + β * R.2 = 1 - β * (1 - R.2)
    linear_combination eβ
  have h1 : h < 1 := by linarith only [hc₂, eh]
  have β1 : β < 1 := by linarith only [hc₁, eβ]
  have hi : sarea B H K = h * (1 - β) * Ω := by
    unfold Ω B C ptB ptC sarea
    rw [hx, hy, kx, ky]
    ring
  have hj : sarea C H K = β * (1 - h) * Ω := by
    unfold Ω C B ptC ptB sarea
    rw [hx, hy, kx, ky]
    ring
  have hσ₁ : σ ≤ h * (1 - β) * Ω := by
    have hp : 0 < sarea (P 3) H K := by
      rw [F.b_eq, show ptB b = B from rfl, hi]
      exact mul_pos (mul_pos hh (sub_pos.mpr β1)) Config.frame.1
    have ho := positive_clearance F.floor 3 (r j) (r k) hp
    rw [F.b_eq, show ptB b = B from rfl, hi] at ho
    exact ho
  have hσ₂ : σ ≤ β * (1 - h) * Ω := by
    have hp : 0 < sarea (P 1) H K := by
      rw [F.c_eq, show ptC = C from rfl, hj]
      exact mul_pos (mul_pos hβ (sub_pos.mpr h1)) Config.frame.1
    have ho := positive_clearance F.floor 1 (r j) (r k) hp
    rw [F.c_eq, show ptC = C from rfl, hj] at ho
    exact ho
  obtain ⟨a, b₀, c, d, e, g, h₀, f₀, hd, hA, hE, hK', hH', hN, hm, hII⟩ := normalized_II F Config
  have Harea : sarea ptC (ptB b) H = h * Ω := by
    rw [right_area]
    unfold Ω C B
    rw [right_area, hx, hy]
    ring
  have Karea : sarea ptC (ptB b) K = β * Ω := by
    rw [right_area]
    unfold Ω C B
    rw [right_area, kx, ky]
    ring
  have τ0 : Ω ≠ 0 := Config.frame.1.ne'
  have eh₀ : h = 1 - f₀ := by
    have eq := sarea_affineMap a b₀ c d e g ptC (ptB b) H
    change affineMap a b₀ c d e g H = hsF f₀ at hH'
    rw [hA, hE, hH', hd, Harea, show sarea hsA hsE (hsF f₀) = 1 - f₀ by
      unfold hsA hsE hsF sarea; ring] at eq
    change 1 - f₀ = (1 / Ω) * (h * Ω) at eq
    rw [show (1 / Ω) * (h * Ω) = h by field_simp [τ0]] at eq
    exact eq.symm
  have eβ₀ : β = h₀ := by
    have eq := sarea_affineMap a b₀ c d e g ptC (ptB b) K
    change affineMap a b₀ c d e g K = hsH h₀ at hK'
    rw [hA, hE, hK', hd, Karea, show sarea hsA hsE (hsH h₀) = h₀ by unfold hsA hsE hsH sarea; ring] at eq
    change h₀ = (1 / Ω) * (β * Ω) at eq
    rw [show (1 / Ω) * (β * Ω) = β by field_simp [τ0]] at eq
    exact eq.symm
  refine ⟨h, β, hh, h1, hβ, β1, hx, hy, kx, ky, hσ₁, hσ₂, ?_⟩
  have hc := ratio_cap hN (div_pos (by norm_num) Config.frame.1) hm hII
  rw [eh₀, eβ₀, min_comm]
  exact hc

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
