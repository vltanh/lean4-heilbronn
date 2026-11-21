module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.MixedIGeometry

/-!
# Eliminating the contacts and bounding the six coordinates for I+II
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.MixedI

open Nine.TypeII (hsA hsE hsH hsF ptB ptC ptD ptE)
open Nine.OppositeCorners

local notation "σ" => ((93 : ℝ) / 1000)

variable {F : Frame} {S : Support F} {N : Normal S} (M : PhysicalPair N false)

theorem diagonal_gap : 2 * σ ≤ (1 - F.l) * (S.H.1 - M.P.1) := by
  have e := M.signed 2 4 6 (e_h_p M)
  have d := M.negative 0 4 6 (d_h_p M)
  change σ ≤ sarea F.E S.H M.P at e
  change sarea F.D S.H M.P ≤ -σ at d
  unfold Frame.D ptD sarea at d
  unfold Frame.E ptE sarea at e
  linarith only [e, d]

theorem right_gap : 2 * σ ≤ S.H.1 - M.P.1 := by
  have hp : 0 ≤ S.H.1 - M.P.1 := by
    by_contra! h
    linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr F.left_lt) h, diagonal_gap M]
  linarith only [diagonal_gap M, mul_nonneg F.left_pos.le hp]

theorem p_y_lower : (12 / 100 : ℝ) < M.P.2 := by
  have h := M.signed 3 4 6 (p_bhg M).1
  change σ ≤ sarea F.B S.H M.P at h
  unfold Frame.B ptB sarea at h
  have k := mul_nonneg ((F.right_mem (S.r 0)).2.2.1) (sub_nonneg.mpr (F.right_x M.p).le)
  have hy : 0 ≤ M.P.2 := (F.right_mem M.p).2.2.1
  have a := mul_le_mul_of_nonneg_right (show S.H.1 - F.b ≤ (758 / 1000 : ℝ) by
    linarith only [contact_x_upper M, N.bottom_large]) hy
  simp only [Support.H, PhysicalPair.P] at *
  linarith only [h, k, a]

theorem left_lower (M : PhysicalPair N false) : (11 / 100 : ℝ) < F.l := by
  have H := Normal.E_B_H_floor (S := S)
  unfold Frame.E Frame.B ptE ptB sarea at H
  have a := mul_le_mul_of_nonneg_left (show S.H.1 - F.b ≤ (758 / 1000 : ℝ) by
    linarith only [contact_x_upper M, N.bottom_large]) F.left_pos.le
  have b := mul_le_mul M.bottom_small.le (contact_height M).le (F.right_mem (S.r 0)).2.2.1
    (by norm_num)
  linarith only [H, a, b]

theorem left_upper (M : PhysicalPair N false) : F.l < 39 / 100 := by
  have k := mul_le_mul_of_nonneg_right M.bottom_small.le (sub_nonneg.mpr F.left_lt.le)
  linarith only [k, F.bq_floor]

def depth : ℝ := sarea F.C F.B M.P

theorem depth_lower : 3 * σ ≤ depth M := by
  have h := M.fan_floor 3 6 1 7 (q_bpc M)
  change 3 * σ ≤ sarea F.B M.P F.C at h
  rw [sarea_cycle F.C F.B M.P] at h
  exact h

theorem depth_gap : 2 * σ ≤ S.H.1 - F.b - depth M := by
  have a := M.signed 3 4 6 (p_cbh M).2.1
  have b := M.signed 4 1 6 (p_cbh M).2.2
  change σ ≤ sarea F.B S.H M.P at a
  change σ ≤ sarea S.H F.C M.P at b
  have e := sarea_add_sarea_add_sarea F.C F.B S.H M.P
  have right := F.right_area S.H
  have k := mul_nonneg (sub_nonneg.mpr F.bottom_lt.le) (F.right_mem (S.r 0)).2.2.1
  simp only [depth, Support.H] at *
  linarith only [a, b, e, right, k]

theorem depth_upper : depth M < 572 / 1000 := by
  linarith only [depth_gap M, contact_x_upper M, N.bottom_large]

theorem p_x_lower : (48 / 100 : ℝ) < M.P.1 := by
  have k := mul_le_mul (show (848 / 1000 : ℝ) ≤ 1 - F.b by linarith only [M.bottom_small])
    (p_y_lower M).le (by norm_num : 0 ≤ (12 / 100 : ℝ)) (sub_nonneg.mpr F.bottom_lt.le)
  have e := F.right_area M.P
  change depth M = _ at e
  linarith only [e, k, depth_lower M, N.bottom_large]

theorem epb : σ ≤ F.l * (M.P.1 - F.b) + F.b * M.P.2 := by
  have h : 0 < F.l * (M.P.1 - F.b) + F.b * M.P.2 :=
    add_pos_of_pos_of_nonneg (mul_pos F.left_pos (sub_pos.mpr (F.right_x M.p)))
      (mul_nonneg F.bottom_pos.le (F.right_mem M.p).2.2.1)
  have e : sarea F.E F.B M.P = F.l * (M.P.1 - F.b) + F.b * M.P.2 := by
    unfold Frame.E Frame.B ptE ptB sarea; ring
  exact e ▸ M.signed 2 3 6 (e ▸ h)

theorem ehp : σ ≤ S.H.1 * M.P.2 - F.l * (S.H.1 - M.P.1) := by
  have h := M.signed 2 4 6 (e_h_p M)
  change σ ≤ sarea F.E S.H M.P at h
  unfold Frame.E ptE sarea at h
  have k : 0 ≤ S.H.2 * M.P.1 := mul_nonneg (F.right_mem (S.r 0)).2.2.1 (F.right_mem M.p).1
  linarith only [h, k]

theorem py : σ ≤ M.P.1 * M.P.2 := by
  have a := mul_le_mul_of_nonneg_right (epb M) (show 0 ≤ S.H.1 - M.P.1 by linarith only [right_gap M])
  have b := mul_le_mul_of_nonneg_right (ehp M) (sub_nonneg.mpr (F.right_x M.p).le)
  have c : σ * (S.H.1 - F.b) ≤ M.P.1 * M.P.2 * (S.H.1 - F.b) := by
    simp only [PhysicalPair.P] at *
    linarith only [a, b]
  exact le_of_mul_le_mul_right c (by linarith only [contact_depth M])

/-- Eliminate the bottom support contact ordinate from the weighted area bound. -/
theorem weighted_flat : (S.H.1 - F.b) * σ ≤
    (S.H.1 - M.P.1 + (1 - S.H.1) * M.P.2) * (depth M - σ) := by
  let W := S.H.1 - F.b
  let U := S.H.1 - M.P.1 + (1 - S.H.1) * M.P.2
  let A := sarea F.C F.B S.H
  let C := sarea F.C M.P S.H
  have ea : A = W - (1 - F.b) * S.H.2 := F.right_area _
  have ec : C = U - (1 - M.P.1) * S.H.2 := by
    unfold C U Frame.C ptC sarea; ring
  have et := F.right_area M.P
  change depth M = _ at et
  have eq : A * U - W * C = S.H.2 * (1 - S.H.1) * depth M := by
    rw [ea, ec, et]
    unfold W U
    ring
  have e : W * C ≤ A * U := by
    have h := mul_nonneg (mul_nonneg (F.right_mem (S.r 0)).2.2.1
      (sub_nonneg.mpr (F.right_mem (S.r 0)).2.1)) (show 0 ≤ depth M by linarith only [depth_lower M])
    simp only [Support.H] at *
    linarith only [h, eq]
  have h := mul_le_mul_of_nonneg_left (weighted M) (show 0 ≤ W by unfold W; linarith only [contact_depth M])
  have k := mul_le_mul_of_nonneg_right e (show 0 ≤ depth M - σ by linarith only [depth_lower M])
  change W * (A * σ) ≤ W * (C * (depth M - σ)) at h
  have bound : W * σ * A ≤ U * (depth M - σ) * A := by linarith only [h, k]
  exact le_of_mul_le_mul_right bound (F.right_ccw (S.r 0))

/-- Eliminate the upper contact using the CHF anchor and the BPF fan edge. -/
theorem top_contact_flat : σ * (M.P.1 - F.b) ≤ (depth M - σ) * (1 - S.H.1) := by
  have hCHF : 0 < sarea F.C S.H S.G := by
    apply S.unmap_pos
    rw [N.Hmap, S.map_C, N.Gmap]
    have e : sarea (hsH N.h) hsE (hsF N.f) = (1 - N.h) * (1 - N.f) := by
      unfold hsH hsE hsF sarea; ring
    rw [e]
    exact mul_pos (sub_pos.mpr N.h1) (sub_pos.mpr N.f1)
  have hBPF : 0 < sarea F.B M.P S.G := by
    rw [← sarea_cycle F.B M.P S.G, ← sarea_cycle M.P S.G F.B]
    exact (p_bhg M).2.2
  have ch := M.signed 1 4 5 hCHF
  have bp := M.signed 3 6 5 hBPF
  change σ ≤ sarea F.C S.H S.G at ch
  change σ ≤ sarea F.B M.P S.G at bp
  have ech : sarea F.C S.H S.G =
      (1 - S.H.1) * (1 - S.G.2) - (1 - S.H.2) * (1 - S.G.1) := by
    unfold Frame.C ptC sarea; ring
  have ebp : sarea F.B M.P S.G = S.G.2 * (M.P.1 - F.b) - (S.G.1 - F.b) * M.P.2 := by
    unfold Frame.B ptB sarea; ring
  rw [ech] at ch
  rw [ebp] at bp
  have k := mul_le_mul_of_nonneg_right ch (sub_nonneg.mpr (F.right_x M.p).le)
  have d := mul_le_mul_of_nonneg_right bp (sub_nonneg.mpr (F.right_mem (S.r 0)).2.1)
  have a := F.right_area S.H
  have p := F.right_area M.P
  change depth M = _ at p
  have h := mul_le_mul_of_nonneg_left (show (1 - F.b) * M.P.2 ≤ M.P.1 - F.b by
    linarith only [p, depth_lower M]) (sub_nonneg.mpr (F.right_mem (S.r 0)).2.2.2)
  have j := mul_nonneg (F.right_ccw (S.r 0)).le (F.right_mem M.p).2.2.1
  have b : 0 ≤ (1 - S.H.2) * (M.P.1 - F.b) - (1 - S.H.1) * M.P.2 := by
    simp only [Support.H, PhysicalPair.P] at *
    rw [a] at j
    linarith only [h, j]
  have g := mul_nonneg (sub_nonneg.mpr (F.right_mem (S.r 1)).2.1) b
  simp only [Support.H, Support.G, PhysicalPair.P] at *
  rw [p]
  linarith only [k, d, g]

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.MixedI
