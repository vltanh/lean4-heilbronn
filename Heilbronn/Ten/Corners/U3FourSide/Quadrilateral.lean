module

public import Heilbronn.Ten.Corners.U3Geometry

/-!
# The lower strip quadrilateral bound

For a quadrilateral with A and three horizontally ordered lower points,
the two possible cyclic orders give the doubled area estimate in
Sections 2 and 3 of U3_FOUR_ONE_SIDE.md.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3FourSide

local notation "σ" => ((93 : ℝ) / 1000)

/-- The maximum doubled area allowance for the two lower quadrilateral orders. -/
def stripQuadBound (r : ℝ) : ℝ := r * (2 - r - σ - σ / (1 - r))

/-- Three lower points with the inequalities used in the quadrilateral area bound. -/
structure StripTriple (r : ℝ) (U V W : Point) : Prop where
  stripU : 0 ≤ U.2 ∧ U.2 ≤ r
  stripV : 0 ≤ V.2 ∧ V.2 ≤ r
  stripW : 0 ≤ W.2 ∧ W.2 ≤ r
  clearanceU : U.2 + σ ≤ U.1
  clearanceV : V.2 + σ ≤ V.1
  clearanceW : W.2 + σ ≤ W.1
  orderUV : U.1 ≤ V.1
  orderVW : V.1 ≤ W.1
  right : W.1 ≤ 1
  pairB : σ ≤ sarea (0, 1) V W
  pairC : σ ≤ sarea (1, 1) V W

private theorem r_le_bound {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 31 / 100) :
    r ≤ stripQuadBound r := by
  have hp : 0 < 1 - r := by linarith only [hr1]
  have hb : σ / (1 - r) ≤ 1 / 5 := by rw [div_le_iff₀ hp]; linarith only [hr1]
  have hK : 1 ≤ 2 - r - σ - σ / (1 - r) := by linarith only [hb, hr1]
  unfold stripQuadBound
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hK hr

private theorem first_order_core {r : ℝ} (hr1 : r ≤ 31 / 100) {U V W : Point}
    (T : StripTriple r U V W) :
    |-(W.1 - U.1) * V.2 + V.1 * (W.2 - U.2)| ≤ stripQuadBound r := by
  have hr := T.stripU.1.trans T.stripU.2
  have max_ge_r := r_le_bound hr hr1
  have hvpos : 0 ≤ V.1 := by linarith only [T.clearanceV, T.stripV.1]
  have hdiff : 0 ≤ W.1 - U.1 := sub_nonneg.mpr (T.orderUV.trans T.orderVW)
  have hvmax := T.orderVW.trans T.right
  rcases le_total 0 (-(W.1 - U.1) * V.2 + V.1 * (W.2 - U.2)) with he | he
  · rw [abs_of_nonneg he]
    apply le_trans _ max_ge_r
    have := mul_le_mul_of_nonneg_right hvmax T.stripW.1
    linarith only [this, T.stripW.2, mul_nonneg hdiff T.stripV.1, mul_nonneg hvpos T.stripU.1]
  · rw [abs_of_nonpos he]
    rcases le_total U.2 W.2 with h | h
    · apply le_trans _ max_ge_r
      have hUx : 0 ≤ U.1 := by linarith only [T.clearanceU, T.stripU.1]
      have ht := mul_le_mul_of_nonneg_right (show W.1 - U.1 ≤ 1 by linarith only [T.right, hUx]) T.stripV.1
      linarith only [ht, T.stripV.2, mul_nonneg hvpos (sub_nonneg.mpr h)]
    · let d := 1 - W.2
      have d0 : 0 < d := by unfold d; linarith only [T.stripW.2, hr1]
      have e : sarea (0, 1) V W = W.1 * (1 - V.2) - V.1 * d := by unfold d sarea; ring
      have hX : V.1 ≤ (1 - V.2 - σ) / d := by
        rw [le_div_iff₀ d0]
        have hg := T.pairB
        rw [e] at hg
        linarith only [hg, mul_le_mul_of_nonneg_right T.right
          (show 0 ≤ 1 - V.2 by linarith only [T.stripV.2, hr1])]
      let a := (1 - V.2 - σ) / d
      have ha : 0 ≤ a := hvpos.trans hX
      have haV : 0 ≤ a - V.2 := by
        dsimp [a]
        have htmp : V.2 ≤ (1 - V.2 - σ) / d := by
          rw [le_div_iff₀ d0]
          unfold d
          linarith only [T.stripV.2, hr1, mul_nonneg T.stripV.1 T.stripW.1]
        exact sub_nonneg.mpr htmp
      have low : -(-(W.1 - U.1) * V.2 + V.1 * (W.2 - U.2)) ≤
          V.2 * (1 - σ - U.2) + a * (U.2 - W.2) := by
        linarith only [mul_le_mul_of_nonneg_right T.right T.stripV.1,
          mul_le_mul_of_nonneg_right T.clearanceU T.stripV.1,
          mul_le_mul_of_nonneg_right hX (sub_nonneg.mpr h)]
      have hR : V.2 * (1 - σ - U.2) + a * (U.2 - W.2) ≤
          V.2 * (1 - σ - r) + a * (r - W.2) := by
        linarith only [mul_nonneg haV (sub_nonneg.mpr T.stripU.2)]
      have hsmall : (r - W.2) / d ≤ r := by
        rw [div_le_iff₀ d0]
        unfold d
        linarith only [mul_nonneg (show 0 ≤ 1 - r by linarith only [hr1]) T.stripW.1]
      have hsum : V.2 * (1 - σ - r) + a * (r - W.2) ≤ 2 * r * (1 - r - σ) := by
        have h' : a * (r - W.2) = (1 - V.2 - σ) * ((r - W.2) / d) := by unfold a; ring
        rw [h']
        linarith only [mul_le_mul_of_nonneg_left hsmall
          (show 0 ≤ 1 - V.2 - σ by linarith only [T.stripV.2, hr1]),
          mul_le_mul_of_nonneg_right T.stripV.2 (show 0 ≤ 1 - 2 * r - σ by linarith only [hr1])]
      have eGap : stripQuadBound r - 2 * r * (1 - r - σ) =
          r ^ 2 * (1 - σ / (1 - r)) := by
        unfold stripQuadBound
        field_simp [ne_of_gt (show 0 < 1 - r by linarith only [hr1])]
        ring
      have nonGap : 0 ≤ stripQuadBound r - 2 * r * (1 - r - σ) := by
        rw [eGap]
        refine mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ?_)
        rw [div_le_one (show 0 < 1 - r by linarith only [hr1])]
        linarith only [hr1]
      exact (low.trans (hR.trans hsum)).trans (sub_nonneg.mp nonGap)

private theorem second_order_core {r : ℝ} (hr1 : r ≤ 31 / 100) {U V W : Point}
    (T : StripTriple r U V W) :
    |-(V.1 - U.1) * W.2 + W.1 * (V.2 - U.2)| ≤ stripQuadBound r := by
  have hr := T.stripU.1.trans T.stripU.2
  have max_ge_r := r_le_bound hr hr1
  have hwpos : 0 ≤ W.1 := by linarith only [T.clearanceW, T.stripW.1]
  rcases le_total 0 (-(V.1 - U.1) * W.2 + W.1 * (V.2 - U.2)) with he | he
  · rw [abs_of_nonneg he]
    apply le_trans _ max_ge_r
    linarith only [mul_le_mul_of_nonneg_right T.right T.stripV.1, T.stripV.2,
      mul_nonneg (sub_nonneg.mpr T.orderUV) T.stripW.1, mul_nonneg hwpos T.stripU.1]
  · rw [abs_of_nonpos he]
    let d := 1 - W.2
    let k := 1 - r
    have d0 : 0 < d := by unfold d; linarith only [T.stripW.2, hr1]
    have k0 : 0 < k := by unfold k; linarith only [hr1]
    have hc := T.pairC
    have e : sarea (1, 1) V W = (1 - V.1) * d - (1 - W.1) * (1 - V.2) := by
      unfold d sarea; ring
    rw [e] at hc
    have hV : V.1 ≤ 1 - σ / d := by
      have hdiv : σ / d ≤ 1 - V.1 := by
        rw [div_le_iff₀ d0]
        linarith only [hc, mul_nonneg (sub_nonneg.mpr T.right)
          (show 0 ≤ 1 - V.2 by linarith only [T.stripV.2, hr1])]
      linarith only [hdiv]
    have hfirst : -(-(V.1 - U.1) * W.2 + W.1 * (V.2 - U.2)) ≤
        (V.1 - r - σ) * W.2 + W.1 * (r - V.2) := by
      linarith only [mul_le_mul_of_nonneg_right T.clearanceU T.stripW.1,
        mul_le_mul_of_nonneg_right T.stripU.2 (show 0 ≤ W.1 - W.2 by linarith only [T.clearanceW])]
    have hbound : (V.1 - r - σ) * W.2 + W.1 * (r - V.2) ≤
        r + W.2 * (k - σ - σ / d) := by
      dsimp [k]
      linarith only [mul_le_mul_of_nonneg_right hV T.stripW.1,
        mul_le_mul_of_nonneg_right T.right (sub_nonneg.mpr T.stripV.2), T.stripV.1]
    have hlast : r + W.2 * (k - σ - σ / d) ≤ stripQuadBound r := by
      have hprod : k * k ≤ d * k :=
        mul_le_mul_of_nonneg_right (by dsimp [k, d]; linarith only [T.stripW.2]) k0.le
      have k69 : (69 / 100 : ℝ) ≤ k := by dsimp [k]; linarith only [hr1]
      have hk1 : 0 ≤ k - σ - σ / (d * k) := by
        have hquot : σ / (d * k) ≤ 1 / 5 := by
          rw [div_le_iff₀ (mul_pos d0 k0)]
          have hk2 : (69 / 100 : ℝ) * (69 / 100) ≤ k * k :=
            mul_le_mul k69 k69 (by norm_num) k0.le
          linarith only [hprod, hk2]
        linarith only [k69, hquot]
      have ident : stripQuadBound r - (r + W.2 * (k - σ - σ / d)) =
          (r - W.2) * (k - σ - σ / (d * k)) := by
        unfold stripQuadBound d k
        have hd : 1 - W.2 ≠ 0 := d0.ne'
        have hk : 1 - r ≠ 0 := k0.ne'
        field_simp [hd, hk]
        ring
      exact sub_nonneg.mp (ident ▸ mul_nonneg (sub_nonneg.mpr T.stripW.2) hk1)
    exact (hfirst.trans hbound).trans hlast

/-- The first cyclic order A,U,V,W obeys the strip quadrilateral bound. -/
theorem first_order_bound {r : ℝ} (hr : r ≤ 31 / 100) {U V W : Point} (T : StripTriple r U V W) :
    |sarea (0, 0) U V + sarea (0, 0) V W| ≤ stripQuadBound r := by
  have e : sarea (0, 0) U V + sarea (0, 0) V W =
      -(W.1 - U.1) * V.2 + V.1 * (W.2 - U.2) := by unfold sarea; ring
  rw [e]
  exact first_order_core hr T

/-- The second cyclic order A,U,W,V obeys the same strip quadrilateral bound. -/
theorem second_order_bound {r : ℝ} (hr : r ≤ 31 / 100) {U V W : Point} (T : StripTriple r U V W) :
    |sarea (0, 0) U W + sarea (0, 0) W V| ≤ stripQuadBound r := by
  have e : sarea (0, 0) U W + sarea (0, 0) W V =
      -(V.1 - U.1) * W.2 + W.1 * (V.2 - U.2) := by unfold sarea; ring
  rw [e]
  exact second_order_core hr T

/-- At the lower strip height, both orders violate the one-interior-point
quadrilateral lower bound. -/
theorem stripQuadBound_lt_one_inside :
    stripQuadBound (1 - U3.lowerAreaFloor) < 2 * (1 + Real.sqrt 2) * σ := by
  unfold stripQuadBound U3.lowerAreaFloor
  set v := Real.sqrt 3
  have h2 : v ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have v0 : 0 ≤ v := Real.sqrt_nonneg 3
  have pos : 1 - (1 - (4 + 2 * v) * σ) ≠ 0 := by linarith only [v0]
  have eq : (1 - (4 + 2 * v) * σ) *
        (2 - (1 - (4 + 2 * v) * σ) - σ - σ / (1 - (1 - (4 + 2 * v) * σ))) =
        -25947 / 125000 + 189457 / 500000 * v := by
    apply (mul_right_cancel₀ pos)
    rw [mul_assoc]
    have e : (2 - (1 - (4 + 2 * v) * σ) - σ - σ / (1 - (1 - (4 + 2 * v) * σ))) *
        (1 - (1 - (4 + 2 * v) * σ)) =
        (2 - (1 - (4 + 2 * v) * σ) - σ) * (1 - (1 - (4 + 2 * v) * σ)) - σ := by
      rw [sub_mul, div_mul_cancel₀ _ pos]
    rw [e]
    linear_combination (-804357 / 125000000 * v - 6616857 / 62500000) * h2
  rw [eq]
  have hv : v < 17321 / 10000 := by
    show Real.sqrt 3 < 17321 / 10000
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith only [hv, hsq]

end Heilbronn.Ten.Corners.U3FourSide
