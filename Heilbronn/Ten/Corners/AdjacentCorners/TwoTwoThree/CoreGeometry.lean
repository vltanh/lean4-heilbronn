module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.EmptyFan

/-!
# The sidedness of the eight-point core

The left point is strictly above CE. The right support labels are below
it, fixing their signs against the line from E through the left point.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

open Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)

/-- The physical right support area is at least 271/500. -/
theorem right_area_large {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {h f x : Fin 3} {R : Point} (F : CaseData P b l p r) (H : RightSupport P b r h f x R) :
    (271 / 500 : ℝ) < sarea ptC (ptB b) R := by
  have hs : (141421 / 100000 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hk : kEnd < 8579 / 50000 := by unfold kEnd; linarith only [hs]
  have h := H.area_floor F
  by_contra! hn
  have hm := mul_le_mul hk.le hn H.frame.1.le (by norm_num : 0 ≤ (8579 / 50000 : ℝ))
  linarith only [h, hm]

/-- The upper bound on the short bottom leg from the support area. -/
theorem bottom_small {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {h f x : Fin 3} {R : Point} (F : CaseData P b l p r) (H : RightSupport P b r h f x R) :
    b < 229 / 500 := by linarith only [H.area_cap, right_area_large F H]

/-- The lower point inequalities in DBE, in doubled-area form. -/
theorem left_fan_bounds {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) :
    σ ≤ (1 - l) * (P p).1 ∧
      σ ≤ l * (P p).1 + b * (P p).2 - b * l ∧
      σ ≤ b * (1 - (P p).2) - (P p).1 := by
  have hP : InTriangle (P p) (P 0) (P 2) (P 3) := by
    rw [F.d_eq, F.e_eq, F.b_eq]
    exact left_is_triangle F
  have h1 := positive_clearance F.floor 0 2 p hP.1
  have h2 := positive_clearance F.floor 2 3 p hP.2.1
  have h3 := positive_clearance F.floor 3 0 p hP.2.2
  rw [F.d_eq, F.e_eq, show sarea ptD (ptE l) (P p) = (1 - l) * (P p).1 by unfold ptD ptE sarea; ring] at h1
  rw [F.e_eq, F.b_eq, show sarea (ptE l) (ptB b) (P p) =
    l * (P p).1 + b * (P p).2 - b * l by unfold ptE ptB sarea; ring] at h2
  rw [F.b_eq, F.d_eq, show sarea (ptB b) ptD (P p) = b * (1 - (P p).2) - (P p).1 by unfold ptB ptD sarea; ring] at h3
  exact ⟨h1, h2, h3⟩

private theorem ce_scalar {b q p y : ℝ} (hb : 0 < b) (hb₂ : b ≤ 23 / 50)
    (hq : 0 < q) (hq₁ : q ≤ 1) (hE : σ ≤ (1 - q) * p + b * y - b * (1 - q))
    (hD : σ ≤ b * (1 - y) - p) :
    1 - q + q * p - y < σ := by
  let B : ℝ := 23 / 50
  have bp : 0 < B := by unfold B; norm_num
  have d0 : 0 < b * q := mul_pos hb hq
  have dB : 0 < B * q := mul_pos bp hq
  have hp : p ≤ b - 2 * σ / q := by
    rw [le_sub_comm, div_le_iff₀ hq]
    linarith only [hE, hD]
  have hy : 1 - q + q * p - y ≤ (q + (1 - q) / b) * p - σ / b := by
    apply le_of_mul_le_mul_left _ hb
    have e : b * ((q + (1 - q) / b) * p - σ / b) = b * (q * p) + (1 - q) * p - σ := by
      have h1 : b * ((1 - q) / b) = 1 - q := mul_div_cancel₀ _ hb.ne'
      have h2 : b * (σ / b) = σ := mul_div_cancel₀ _ hb.ne'
      linear_combination p * h1 - h2
    rw [e]
    linarith only [hE]
  have hk : 0 ≤ q + (1 - q) / b := add_nonneg hq.le (div_nonneg (sub_nonneg.mpr hq₁) hb.le)
  have hN : 1 - q + q * p - y ≤ 1 - q + b * q - 2 * σ - σ * (2 - q) / (b * q) := by
    refine hy.trans ?_
    have hh := mul_le_mul_of_nonneg_left hp hk
    have eq : (q + (1 - q) / b) * (b - 2 * σ / q) - σ / b =
        1 - q + b * q - 2 * σ - σ * (2 - q) / (b * q) := by
      field_simp [hb.ne', hq.ne']
      ring
    linarith only [hh, eq]
  have ha := mul_le_mul_of_nonneg_right (show b ≤ B from hb₂) hq.le
  have he := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : 0 ≤ σ)
    (show 0 ≤ 2 - q by linarith only [hq₁])) d0 ha
  have hn : 1 - q + q * p - y ≤ 1 - q + B * q - 2 * σ - σ * (2 - q) / (B * q) := by
    exact hN.trans (sub_le_sub (sub_le_sub_right (add_le_add_right ha (1 - q)) _) he)
  let U := (1 - B) * q
  let V := 2 * σ / (B * q)
  have U0 : 0 ≤ U := mul_nonneg (by unfold B; norm_num) hq.le
  have V0 : 0 ≤ V := div_nonneg (by norm_num) dB.le
  have product : U * V = 2511 / 11500 := by
    unfold U V B
    field_simp [hq.ne']
    ring
  have hsum : 5843 / 5750 - σ < U + V := by
    by_contra! hh
    have hs := pow_le_pow_left₀ (add_nonneg U0 V0) hh 2
    nlinarith only [hs, sq_nonneg (U - V), product]
  have e : 1 - q + B * q - 2 * σ - σ * (2 - q) / (B * q) = 5843 / 5750 - (U + V) := by
    unfold U V B
    field_simp [hq.ne']
    ring
  linarith only [hn, e, hsum]

/-- The left point is above CE with actual triangle clearance. -/
theorem left_above_CE {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {h f x : Fin 3} {R : Point} (F : CaseData P b l p r) (H : RightSupport P b r h f x R) :
    σ ≤ sarea (ptE l) ptC (P p) := by
  let q := 1 - l
  have h := left_fan_bounds F
  have hE : σ ≤ (1 - q) * (P p).1 + b * (P p).2 - b * (1 - q) := by unfold q; linarith only [h.2.1]
  have hh := ce_scalar F.bottom_pos (show b ≤ 23 / 50 by linarith only [bottom_small F H])
    (sub_pos.mpr F.left_lt) (by linarith only [F.left_pos]) hE h.2.2
  have clearance := two_le_abs (area_of_le_min F.floor 2 1 p (by decide) F.left_ne.2.1.symm F.left_ne.2.2.1.symm)
  rw [F.e_eq, F.c_eq] at clearance
  have hfloor : σ ≤ |sarea (ptE l) ptC (P p)| := by linarith only [clearance]
  rcases le_abs'.mp hfloor with hbad | hgood
  · have e : sarea (ptE l) ptC (P p) = (P p).2 - l - q * (P p).1 := by unfold ptE ptC q sarea; ring
    linarith only [e, hbad, hh, show 1 - q = l by unfold q; ring]
  · exact hgood

/-- Every actual right label is below CE. -/
theorem right_below_CE {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (i : Fin 3) :
    sarea (ptE l) ptC (P (r i)) < 0 := by
  let X := P (r i)
  have h := right_ray_pos F i
  rw [right_area] at h
  have hxy : X.2 < X.1 := by linarith only [h, mul_nonneg F.bottom_pos.le (sub_nonneg.mpr (F.square (r i)).2.2.2)]
  have e : sarea (ptE l) ptC X = X.2 - X.1 - l * (1 - X.1) := by unfold ptE ptC sarea; ring
  rw [e]
  linarith only [hxy, mul_nonneg F.left_pos.le (sub_nonneg.mpr (F.square (r i)).2.1)]

/-- Above/below CE, together with the first coordinates, fixes the
orientation of the line through E and the left point. -/
theorem ep_right_negative {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {h f x : Fin 3} {R : Point} (F : CaseData P b l p r) (H : RightSupport P b r h f x R)
    (i : Fin 3) : sarea (ptE l) (P p) (P (r i)) < 0 := by
  let X := P (r i)
  let L := P p
  have hp := left_above_CE F H
  have hx := right_below_CE F i
  have e (W : Point) : sarea (ptE l) ptC W = W.2 - l - (1 - l) * W.1 := by unfold ptE ptC sarea; ring
  rw [e] at hp hx
  have hX0 : 0 < X.1 := F.bottom_pos.trans (right_horizontal F i)
  have e' : sarea (ptE l) L X =
      L.1 * (X.2 - l - (1 - l) * X.1) - X.1 * (L.2 - l - (1 - l) * L.1) := by unfold ptE sarea; ring
  rw [e']
  linarith only [mul_nonpos_of_nonneg_of_nonpos (F.square p).1 hx.le,
    mul_pos hX0 (show 0 < L.2 - l - (1 - l) * L.1 by linarith only [hp])]

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
