module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.SupportMap

/-!
# Contact coordinates and the uniform bottom bound
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour

open Nine.TypeII
open Nine.OppositeCorners (anchor_area_bounds min_anchor_le)

local notation "σ" => ((93 : ℝ) / 1000)

namespace Normal

variable {F : Frame} {S : Support F} (N : Normal S)

theorem lower_coords : S.H.1 = F.b + N.h * (S.apex.1 - F.b) ∧ S.H.2 = N.h * S.apex.2 := by
  constructor
  · have e := congrArg Prod.fst N.Hcoord
    simp [Frame.B, ptB] at e
    linarith only [e]
  · have e := congrArg Prod.snd N.Hcoord
    simpa [Frame.B, ptB] using e

theorem upper_coords : S.G.1 = S.apex.1 + N.f * (1 - S.apex.1) ∧
    S.G.2 = S.apex.2 + N.f * (1 - S.apex.2) := by
  constructor
  · have e := congrArg Prod.fst N.Gcoord
    simp [Frame.C, ptC] at e
    linarith only [e]
  · have e := congrArg Prod.snd N.Gcoord
    simp [Frame.C, ptC] at e
    linarith only [e]

theorem threshold_pos : 0 < S.normalized_threshold := div_pos (by norm_num) S.area_pos

theorem threshold_base : σ ≤ S.normalized_threshold := by
  unfold Support.normalized_threshold
  rw [le_div_iff₀ S.area_pos]
  have h : S.area ≤ 1 - F.b := S.cap
  linarith only [h, F.bottom_pos]

theorem h_cap : N.h ≤ 1 - σ := by
  have mf := N.floor.trans (min_anchor_le N.h N.f N.P N.Q).1
  obtain ⟨-, -, -, -, -, -, -, h⟩ := anchor_area_bounds N.h N.f S.normalized_threshold N.h0 N.h1 N.f0 N.f1
    (threshold_pos (S := S)) N.P N.Umem mf
  have u := mul_le_mul_of_nonneg_left (show 1 - N.f ≤ 1 by linarith only [N.f0])
    (sub_nonneg.mpr N.h1.le)
  linarith only [h, u, (threshold_base (S := S))]

theorem E_B_H_floor : σ ≤ sarea F.E F.B S.H := by
  let Label := Fin.natAdd 6 (S.r 0)
  have a : 0 < sarea F.E F.B S.H := by
    have e : sarea F.E F.B S.H = F.l * (S.H.1 - F.b) + F.b * S.H.2 := by
      unfold Frame.E Frame.B ptE ptB sarea
      ring
    rw [e]
    exact add_pos_of_pos_of_nonneg (mul_pos F.left_pos (sub_pos.mpr (F.right_x (S.r 0))))
      (mul_nonneg F.bottom_pos.le (F.right_mem (S.r 0)).2.2.1)
  have h := F.signed 2 3 Label (by rw [F.vertices_right]; exact a)
  rwa [F.vertices_right] at h

private def deltaBound (b : ℝ) : ℝ := 1 - σ * (1 - b) / b - 9 * b * σ / (1 - b)

private theorem deltaBound_le {b : ℝ} (hb : 0 < b) (hb' : b ≤ 103 / 1000) :
    deltaBound b ≤ deltaBound (103 / 1000) := by
  let a : ℝ := 103 / 1000
  have a0 : 0 < a := by norm_num [a]
  have aw : 0 < 1 - a := by norm_num [a]
  have bw : 0 < 1 - b := by linarith only [hb']
  have hprod : 9 * (a * b) ≤ (1 - a) * (1 - b) := by unfold a; linarith only [hb']
  have h : 0 ≤ 1 / (a * b) - 9 / ((1 - a) * (1 - b)) := by
    rw [sub_nonneg, div_le_div_iff₀ (mul_pos aw bw) (mul_pos a0 hb)]
    linarith only [hprod]
  have e : deltaBound a - deltaBound b =
      σ * (a - b) * (1 / (a * b) - 9 / ((1 - a) * (1 - b))) := by
    unfold deltaBound
    field_simp [hb.ne', a0.ne', aw.ne', bw.ne']
    ring
  exact sub_nonneg.mp (e.symm ▸ mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hb')) h)

/-- The physical bridge triangle gives a uniform strict lower bound on b. -/
theorem bottom_large (N : Normal S) : (103 / 1000 : ℝ) < F.b := by
  by_contra! hb
  let δ := F.l * (S.apex.1 - F.b) + F.b * S.apex.2
  have k := E_B_H_floor (S := S)
  have he : sarea F.E F.B S.H = N.h * δ := by
    have e : sarea F.E F.B S.H = F.l * (S.H.1 - F.b) + F.b * S.H.2 := by
      unfold Frame.E Frame.B ptE ptB sarea; ring
    rw [e, N.lower_coords.1, N.lower_coords.2]
    unfold δ
    ring
  rw [he] at k
  have δ0 : 0 ≤ δ := by
    by_contra! h
    linarith only [k, mul_neg_of_pos_of_neg N.h0 h]
  have x : S.apex.1 ≤ 1 := S.apex_square.2.1
  have v : S.apex.2 ≤ 1 - 9 * σ / (1 - F.b) := by
    have h := N.area_large
    change 9 * σ < sarea F.C F.B S.apex at h
    rw [F.right_area] at h
    rw [le_sub_comm, div_le_iff₀ (sub_pos.mpr F.bottom_lt)]
    linarith only [h, x]
  have lcap : F.l ≤ 1 - σ / F.b := by rw [le_sub_comm, div_le_iff₀ F.bottom_pos]; simpa only [mul_comm] using F.bq_floor
  have δle : δ ≤ deltaBound F.b := by
    have e₁ := mul_le_mul_of_nonneg_left (show S.apex.1 - F.b ≤ 1 - F.b by linarith only [x]) F.left_pos.le
    have e₂ := mul_le_mul_of_nonneg_right lcap (sub_nonneg.mpr F.bottom_lt.le)
    have e₃ := mul_le_mul_of_nonneg_left v F.bottom_pos.le
    unfold δ deltaBound
    have ep : (1 - σ / F.b) * (1 - F.b) + F.b * (1 - 9 * σ / (1 - F.b)) =
        1 - σ * (1 - F.b) / F.b - 9 * F.b * σ / (1 - F.b) := by ring
    linarith only [e₁, e₂, e₃, ep]
  have bound := mul_le_mul N.h_cap (δle.trans (deltaBound_le F.bottom_pos hb)) δ0 (by norm_num)
  norm_num [deltaBound] at bound
  linarith only [bound, k]

theorem threshold_large (N : Normal S) : 31 / 299 < S.normalized_threshold := by
  unfold Support.normalized_threshold
  rw [lt_div_iff₀ S.area_pos]
  have h : S.area ≤ 1 - F.b := S.cap
  linarith only [h, N.bottom_large]

end Normal

end Heilbronn.Ten.AdjacentCorners.OneTwoFour
