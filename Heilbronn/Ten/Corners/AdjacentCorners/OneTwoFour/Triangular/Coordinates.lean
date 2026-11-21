module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.MeshBounds

/-!
# Uniform coordinate consequences for the distributed right triangle
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular

open Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)
local notation "Γ" => ((11 + 3 * Real.sqrt 5) / 2)

variable {F : Frame}

structure Coordinates (F : Frame) : Prop where
  w_bounds : (177 / 20 : ℝ) * σ ≤ 1 - F.b ∧ 1 - F.b ≤ 1 - σ
  r_floor : F.b + (177 / 20 : ℝ) * σ ≤ (R F).1
  r_large : 1 - F.b < (R F).1
  r_height : (R F).2 < 1 / 10
  x_cap : (X F).1 ≤ 1 - σ
  y_x_cap : (Y F).1 ≤ 1 - 3 * σ
  z_x_cap : (Z F).1 ≤ 1 - 3 * σ
  x_y_floor : 3 * σ ≤ (1 - F.b) * (X F).2
  y_y_floor : σ ≤ (1 - F.b) * (Y F).2
  z_y_floor : 3 * σ ≤ (1 - F.b) * (Z F).2
  x_bound : F.b + (1 - F.b) * (X F).2 + 3 * σ ≤ (X F).1
  y_bound : F.b + (1 - F.b) * (Y F).2 + 3 * σ ≤ (Y F).1
  z_bound : F.b + (1 - F.b) * (Z F).2 + σ ≤ (Z F).1
  x_large : F.b + (157 / 20 : ℝ) * σ ≤ (X F).1
  y_height : (Y F).2 < 1 / 5
  z_large : (9 / 20 : ℝ) < (Z F).1

theorem upper_x (F : Frame) {U : Point} (hU : U ∈ unitSquare) :
    sarea (R F) F.C U ≤ 1 - U.1 := by
  have rv : 0 ≤ (R F).2 := (F.right_mem 0).2.2.1
  have rx : (R F).1 ≤ 1 := (F.right_mem 0).2.1
  rw [top_weighted]
  linarith only [mul_nonneg rv (sub_nonneg.mpr hU.2.1),
    mul_nonneg (sub_nonneg.mpr rx) (sub_nonneg.mpr hU.2.2.2)]

theorem lower_y (F : Frame) {i : Fin 4} :
    sarea F.B (R F) (F.right i) ≤ (1 - F.b) * (F.right i).2 := by
  have rv : 0 ≤ (R F).2 := (F.right_mem 0).2.2.1
  have rx : (R F).1 ≤ 1 := (F.right_mem 0).2.1
  rw [bottom_weighted]
  linarith only [mul_nonneg (sub_nonneg.mpr rx) (F.right_mem i).2.2.1,
    mul_nonneg rv (sub_nonneg.mpr (F.right_x i).le)]

theorem coordinates (M : Mesh F) : Coordinates F := by
  have A := area_bounds M
  have G := mul_le_mul_of_nonneg_right gamma_lower.le (by norm_num : 0 ≤ σ)
  have w : (177 / 20 : ℝ) * σ ≤ 1 - F.b := G.trans (A.outer.trans (outer_cap F))
  have h₀ := outer_formula F
  have rv : 0 ≤ (R F).2 := (F.right_mem 0).2.2.1
  have rv₁ : (R F).2 ≤ 1 := (F.right_mem 0).2.2.2
  have rx : (R F).1 ≤ 1 := (F.right_mem 0).2.1
  have wv := mul_nonneg (sub_nonneg.mpr F.bottom_lt.le) rv
  have p : F.b + (177 / 20 : ℝ) * σ ≤ (R F).1 := by linarith only [G, h₀, wv, A.outer]
  have big : 1 - F.b < (R F).1 := by linarith only [p, F.bottom_floor]
  have wle : 1 - F.b ≤ 1 - σ := by linarith only [F.bottom_floor]
  have vcap := mul_le_mul_of_nonneg_right wle (sub_nonneg.mpr rv₁)
  have vr : (R F).2 < 1 / 10 := by linarith only [h₀, G, A.outer, rx, vcap]
  have Xx := A.rc_x.trans (upper_x F (F.right_mem 1))
  have Yx := A.rc_y.trans (upper_x F (F.right_mem 2))
  have Zx := A.rc_z.trans (upper_x F (F.right_mem 3))
  have Xy := A.br_x.trans (lower_y F (i := 1))
  have Yy := A.br_y.trans (lower_y F (i := 2))
  have Zy := A.br_z.trans (lower_y F (i := 3))
  have Xb := A.cb_x
  have Yb := A.cb_y
  have Zb := A.cb_z
  rw [F.right_area] at Xb Yb Zb
  have Xg := A.capX
  rw [h₀, top_weighted] at Xg
  have e₁ := mul_nonneg rv (sub_nonneg.mpr (F.right_x 1).le)
  have e₂ := mul_nonneg (sub_nonneg.mpr rx) (F.right_mem 1).2.2.1
  change 0 ≤ (R F).2 * ((X F).1 - F.b) at e₁
  change 0 ≤ (1 - (R F).1) * (X F).2 at e₂
  have XX : F.b + (157 / 20 : ℝ) * σ ≤ (X F).1 := by linarith only [Xg, G, e₁, e₂]
  have Yg := A.capY
  rw [h₀, bottom_weighted] at Yg
  have ey : (Y F).2 ≤ 1 := (F.right_mem 2).2.2.2
  have ey' : (Y F).1 ≤ 1 := (F.right_mem 2).2.1
  have k := mul_nonneg rv (sub_nonneg.mpr ey')
  have capy := mul_le_mul_of_nonneg_right (show (R F).1 - F.b ≤ 1 - σ by
    linarith only [rx, F.bottom_floor]) (sub_nonneg.mpr ey)
  have hy : (Y F).2 < 1 / 5 := by linarith only [Yg, G, capy, k]
  change 3 * σ ≤ (1 - F.b) * (Z F).2 at Zy
  exact ⟨⟨w, wle⟩, p, big, vr, by linarith only [Xx], by linarith only [Yx], by linarith only [Zx],
    Xy, Yy, Zy, by linarith only [Xb], by linarith only [Yb], by linarith only [Zb], XX, hy,
    by linarith only [Zb, Zy, F.bottom_floor]⟩

theorem height_floor (F : Frame) {U : Point} {t : ℝ} (h : t ≤ (1 - F.b) * U.2)
    (hU : 0 ≤ U.2) : t / (1 - σ) ≤ U.2 := by
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - σ)]
  have h' := mul_le_mul_of_nonneg_right (show 1 - F.b ≤ 1 - σ by linarith only [F.bottom_floor]) hU
  linarith only [h, h']

theorem x_separates (M : Mesh F) : (Y F).1 < (X F).1 ∧ (Z F).1 < (X F).1 := by
  have q := coordinates M
  exact ⟨by linarith only [q.x_large, q.y_x_cap, F.bottom_floor],
    by linarith only [q.x_large, q.z_x_cap, F.bottom_floor]⟩

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular
