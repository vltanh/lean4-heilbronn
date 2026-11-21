module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.Setup

/-!
# Scalar side-hull bounds for (2, 2, 3)

These are the height estimate and the quartic from Sections 4–5 of
TYPE_II.md, and the empty-fan bound in Section 7.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

open Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)
local notation "t" => ((93 : ℝ) / 2000)

/-- The left point is inside DBE or has the height bound of a quadrilateral
left hull. -/
theorem left_hull {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) :
    InTriangle (P p) ptD (ptE l) (ptB b) ∨
      (4 * σ ≤ b ∧ (P p).2 ≤ 1 - 2 * Real.sqrt (σ / b)) := by
  classical
  let L := P p
  have eDE : sarea ptD (ptE l) L = (1 - l) * L.1 := by unfold ptD ptE sarea; ring
  have eEB : sarea (ptE l) (ptB b) L = l * L.1 + b * L.2 - b * l := by unfold ptE ptB sarea; ring
  have se0 : σ ≤ |sarea ptD (ptE l) L| := by
    have h := two_le_abs (area_of_le_min F.floor 0 2 p (by decide) F.left_ne.2.2.1.symm F.left_ne.1.symm)
    rw [F.d_eq, F.e_eq] at h
    linarith only [h]
  have hDL : σ ≤ (1 - l) * L.1 := by
    rw [eDE, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr F.left_lt.le) (F.square p).1)] at se0
    exact se0
  have hDB : sarea ptD (ptB b) L < 0 := (Finset.mem_filter.mp F.left_label).2
  have hBD : 0 < sarea (ptB b) ptD L := by rw [sarea_swap₁₂ ptD (ptB b)]; exact neg_pos.mpr hDB
  have he0 : σ ≤ |sarea (ptE l) (ptB b) L| := by
    have h := two_le_abs (area_of_le_min F.floor 2 3 p (by decide)
      F.left_ne.2.2.2.symm F.left_ne.2.2.1.symm)
    rw [F.e_eq, F.b_eq] at h
    linarith only [h]
  rcases le_abs'.mp he0 with h | h
  · rw [eEB] at h
    let x := Real.sqrt (σ / b)
    have hsq : x ^ 2 = σ / b := Real.sq_sqrt (div_nonneg (by norm_num) F.bottom_pos.le)
    have hx : 0 ≤ x := Real.sqrt_nonneg _
    have hq : 0 ≤ 1 - l := sub_nonneg.mpr F.left_lt.le
    have hr : x ^ 2 ≤ (1 - l) * (l - L.2) := by
      rw [hsq, div_le_iff₀ F.bottom_pos]
      have h1 := mul_le_mul_of_nonneg_left hDL F.left_pos.le
      have h2 := mul_le_mul_of_nonneg_right h hq
      linarith only [h1, h2]
    have hheight : L.2 ≤ 1 - 2 * x := by
      by_contra! hn
      have hj := mul_lt_mul_of_pos_left hn (sub_pos.mpr F.left_lt)
      nlinarith only [hr, hj, sq_nonneg (x - (1 - l))]
    have hxle : x ≤ 1 / 2 := by linarith only [hheight, (F.square p).2.2.1]
    have harea : 4 * σ ≤ b := by
      have hh := pow_le_pow_left₀ hx hxle 2
      rw [hsq, div_le_iff₀ F.bottom_pos] at hh
      linarith only [hh]
    exact Or.inr ⟨harea, hheight⟩
  · exact Or.inl ⟨by rw [eDE]; linarith only [hDL], by linarith only [h], hBD⟩

/-- A triangular left hull needs three actual triangle areas. -/
theorem left_triangle_floor {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (h : InTriangle (P p) ptD (ptE l) (ptB b)) :
    3 * σ ≤ b * (1 - l) := by
  have h' : InTriangle (P p) (P 0) (P 2) (P 3) := by rw [F.d_eq, F.e_eq, F.b_eq]; exact h
  have ha := positive_clearance F.floor 0 2 p h'.1
  have hb := positive_clearance F.floor 2 3 p h'.2.1
  have hc := positive_clearance F.floor 3 0 p h'.2.2
  have e := sarea_add_sarea_add_sarea (P 0) (P 2) (P 3) (P p)
  have e' : sarea (P 0) (P 2) (P 3) = b * (1 - l) := by rw [F.d_eq, F.e_eq, F.b_eq]; unfold ptD ptE ptB sarea; ring
  linarith only [ha, hb, hc, e, e']

/-- The lower-gap term in the quadrilateral-left estimate exceeds
one minus the doubled area threshold. -/
theorem quartic_gap {b : ℝ} (hb : 4 * σ ≤ b) (hb2 : b ≤ 1 / 2) :
    1 - σ < b * σ / (kEnd * (1 - b)) + 2 * (1 - b) * Real.sqrt (σ / b) := by
  have bp : 0 < b := by linarith only [hb]
  have b1 : 0 < 1 - b := by linarith only [hb2]
  let x := Real.sqrt (σ / b)
  have hsq : x ^ 2 = σ / b := Real.sq_sqrt (by positivity)
  have hs : b * x ^ 2 = σ := by rw [hsq, mul_div_cancel₀ _ bp.ne']
  have xlow : 43 / 100 < x := by
    dsimp [x]
    rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ bp]
    linarith only [hb2]
  have xhigh : x ≤ 1 / 2 := by
    dsimp [x]
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ bp]
    linarith only [hb]
  have x0 : 0 < x := by linarith only [xlow]
  have d0 : 0 < x ^ 2 - σ := by
    have ht := mul_lt_mul_of_pos_right (show b < 1 by linarith only [hb2]) (sq_pos_of_pos x0)
    linarith only [hs, ht]
  have inv : 1 / kEnd = 3 + 2 * Real.sqrt 2 := by
    rw [div_eq_iff kEnd_pos.ne']
    unfold kEnd
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have kin : (29 / 5 : ℝ) < 1 / kEnd := by rw [inv]; linarith only [sqrt_two_gt]
  have ea : b * σ / (kEnd * (1 - b)) = (1 / kEnd) * σ ^ 2 / (x ^ 2 - σ) := by
    apply (div_eq_div_iff (mul_ne_zero kEnd_pos.ne' b1.ne') d0.ne').2
    have he : (1 / kEnd) * σ ^ 2 * (kEnd * (1 - b)) = σ ^ 2 * (1 - b) := by
      calc
        _ = (1 / kEnd * kEnd) * (σ ^ 2 * (1 - b)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ kEnd_pos.ne', one_mul]
    rw [he]
    linear_combination σ * hs
  have eb : 2 * (1 - b) * x = 2 * x - 2 * σ / x := by
    apply (mul_right_cancel₀ x0.ne')
    rw [sub_mul, div_mul_cancel₀ _ x0.ne']
    linear_combination (-2) * hs
  have lower : (29 / 5 : ℝ) * σ ^ 2 / (x ^ 2 - σ) + 2 * x - 2 * σ / x <
      b * σ / (kEnd * (1 - b)) + 2 * (1 - b) * x := by
    rw [ea, eb]
    have h := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right kin (show 0 < σ ^ 2 by norm_num)) d0
    linarith only [h]
  apply lt_trans _ lower
  let G := 2 * x ^ 4 - (907 / 1000) * x ^ 3 - (93 / 250) * x ^ 2 +
    (42036 / 312500) * x + 8649 / 500000
  let z := x - 19 / 40
  have e : G = z ^ 2 * (2 * z ^ 2 + (2893 / 1000) * z + 41721 / 40000) +
      (982583 / 40000000) * z + 2989777 / 1600000000 := by unfold G z; ring
  have hl : -(9 / 200 : ℝ) < z := by unfold z; linarith only [xlow]
  have hbr : 0 ≤ 2 * z ^ 2 + (2893 / 1000) * z + 41721 / 40000 := by
    linarith only [hl, sq_nonneg z]
  have ht : 0 < G := by
    rw [e]
    linarith only [hl, mul_nonneg (sq_nonneg z) hbr]
  have eG : (((29 / 5 : ℝ) * σ ^ 2 / (x ^ 2 - σ) + 2 * x - 2 * σ / x) - (1 - σ)) *
      (x * (x ^ 2 - σ)) = G := by
    have ha : ((29 / 5 : ℝ) * σ ^ 2 / (x ^ 2 - σ)) * (x * (x ^ 2 - σ)) =
        (29 / 5 : ℝ) * σ ^ 2 * x := by
      calc
        _ = (((29 / 5 : ℝ) * σ ^ 2 / (x ^ 2 - σ)) * (x ^ 2 - σ)) * x := by ring
        _ = _ := by rw [div_mul_cancel₀ _ d0.ne']
    have hb : (2 * σ / x) * (x * (x ^ 2 - σ)) = 2 * σ * (x ^ 2 - σ) := by
      rw [← mul_assoc, div_mul_cancel₀ _ x0.ne']
    rw [sub_mul, sub_mul, add_mul, ha, hb]
    unfold G
    ring
  by_contra! hn
  have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) (mul_pos x0 d0).le
  linarith only [hh, ht, eG]


/-- The two-interior constant makes the wide right triangle incompatible
with the left triangular fan. -/
theorem wide_bridge_lt {b l : ℝ} {R H : Point} (hb : 0 < b) (hb2 : b ≤ 1 / 2)
    (hl : 0 ≤ l) (left : 3 * σ ≤ b * (1 - l)) (hR : R ∈ unitSquare)
    (hH : H ∈ unitSquare) (hHx : b ≤ H.1) (hHy : H.2 ≤ R.2)
    (right : Ktwo * σ ≤ R.1 - b - (1 - b) * R.2) :
    b * H.2 + l * (H.1 - b) < σ := by
  have sqrt3 : (173 / 100 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hb0 : 3 * σ ≤ b := by linarith only [left, mul_nonneg hb.le hl]
  have hb1 : 0 ≤ 1 - b := by linarith only [hb2]
  have wide : (69 / 100 : ℝ) ≤ (1 - b) * (1 - R.2) := by unfold Ktwo at right; linarith only [right, sqrt3, hR.2.1]
  have bcap : b ≤ 31 / 100 := by linarith only [wide, mul_nonneg hb1 hR.2.2.1]
  have lcap : l ≤ 1 / 10 := by
    by_contra! hn
    have k := mul_le_mul_of_nonneg_right (show (1 - l : ℝ) ≤ 9 / 10 by linarith only [hn]) hb.le
    linarith only [left, bcap, k, mul_pos (sub_pos.mpr hn) hb]
  have vcap : R.2 ≤ 31 / 721 := by
    have k := mul_le_mul_of_nonneg_right (show 1 - b ≤ 721 / 1000 by linarith only [hb0])
      (sub_nonneg.mpr hR.2.2.2)
    linarith only [k, wide]
  have k1 : b * H.2 ≤ (31 / 100) * (31 / 721) :=
    mul_le_mul bcap (hHy.trans vcap) hH.2.2.1 (by norm_num)
  have k2 : l * (H.1 - b) ≤ (1 / 10) * (721 / 1000) :=
    mul_le_mul lcap (by linarith only [hH.2.1, hb0]) (sub_nonneg.mpr hHx) (by norm_num)
  linarith only [k1, k2]

/-- The bottom support contact makes EBH an empty actual triangle. -/
theorem empty_bridge_lt {b l : ℝ} {H : Point} (hb : 0 < b) (hb2 : b ≤ 1 / 2)
    (hl : 0 ≤ l) (left : 3 * σ ≤ b * (1 - l))
    (hH : H ∈ unitSquare) (height : H.2 ≤ 1 - σ / (kEnd * (1 - b))) :
    b * H.2 + l * (H.1 - b) < 5563 / 25000 := by
  have w0 : 0 < 1 - b := by linarith only [hb2]
  have hl' : l ≤ 1 - 3 * σ / b := by
    rw [le_sub_comm, div_le_iff₀ hb]
    linarith only [left]
  let u := b / (kEnd * (1 - b))
  let v := 3 * (1 - b) / b
  have u0 : 0 ≤ u := div_nonneg hb.le (mul_nonneg kEnd_pos.le w0.le)
  have v0 : 0 ≤ v := div_nonneg (by positivity) hb.le
  have hp : u * v = 3 / kEnd := by
    unfold u v
    rw [div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero kEnd_pos.ne' w0.ne') hb.ne') kEnd_pos.ne').2
    ring
  have sq2 : (7071 / 5000 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hk : kEnd < 429 / 2500 := by unfold kEnd; linarith only [sq2]
  have hlarge : (209 / 50 : ℝ) ^ 2 < 3 / kEnd := by
    rw [lt_div_iff₀ kEnd_pos]
    have hh := mul_lt_mul_of_pos_left hk (show 0 < (209 / 50 : ℝ) ^ 2 by norm_num)
    linarith only [hh]
  have hu : (209 / 25 : ℝ) < u + v := by
    by_contra! hn
    have hsq := pow_le_pow_left₀ (add_nonneg u0 v0) hn 2
    nlinarith only [hsq, sq_nonneg (u - v), hp, hlarge]
  have cap : b * H.2 + l * (H.1 - b) ≤ 1 - σ * (u + v) := by
    have h1 := mul_le_mul_of_nonneg_left height hb.le
    have h2 := mul_le_mul_of_nonneg_left (show H.1 - b ≤ 1 - b by linarith only [hH.2.1]) hl
    have h3 := mul_le_mul_of_nonneg_right hl' w0.le
    have e : b * (1 - σ / (kEnd * (1 - b))) + (1 - 3 * σ / b) * (1 - b) =
        1 - σ * (u + v) := by unfold u v; ring
    linarith only [h1, h2, h3, e]
  linarith only [cap, mul_lt_mul_of_pos_left hu (show 0 < σ by norm_num)]

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
