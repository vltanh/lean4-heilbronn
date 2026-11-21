module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.CentralMesh

/-!
# Actual anchor signs used by both right-hull configurations
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Nine.CornerFamilies (inTri_rot)
open Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)

variable {F : Frame}

theorem line_positive {A B C P U V : Point} (h : InTriangle P A B C)
    (a : 0 < sarea U V A) (b : 0 ≤ sarea U V B) (c : 0 ≤ sarea U V C) :
    0 < sarea U V P := by
  have e : sarea A B C * sarea U V P =
      sarea B C P * sarea U V A + sarea C A P * sarea U V B + sarea A B P * sarea U V C := by
    unfold sarea
    ring
  apply pos_of_mul_pos_right ?_ (inTri_pos h).le
  rw [e]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos h.2.1 a) (mul_nonneg h.2.2.le b))
    (mul_nonneg h.1.le c)

theorem de_area (F : Frame) (U : Point) : sarea F.D F.E U = (1 - F.l) * U.1 := by
  unfold Frame.D Frame.E ptD ptE sarea
  ring

theorem eb_area (F : Frame) (U : Point) : sarea F.E F.B U = F.l * (U.1 - F.b) + F.b * U.2 := by
  unfold Frame.E Frame.B ptE ptB sarea
  ring

theorem e_b_c_formula (F : Frame) : sarea F.E F.B F.C = F.b + F.l * (1 - F.b) := by
  rw [eb_area]
  unfold Frame.C ptC
  ring

theorem d_e_c_formula (F : Frame) : sarea F.D F.E F.C = 1 - F.l := by
  rw [de_area]
  unfold Frame.C ptC
  ring

theorem db_right (F : Frame) (j : Fin 3) : 0 < sarea F.D F.B (F.right j) := by
  have a := F.right_ccw j
  rw [F.right_area] at a
  rw [F.db_area]
  linarith only [a,(F.right_mem j).2.2.1]

theorem eb_right (F : Frame) (j : Fin 3) : 0 < sarea F.E F.B (F.right j) := by
  rw [eb_area]
  exact add_pos_of_pos_of_nonneg (mul_pos F.left_pos (sub_pos.mpr (F.right_x j)))
    (mul_nonneg F.bottom_pos.le (F.right_mem j).2.2.1)

theorem ec_right (F : Frame) (j : Fin 3) : sarea F.E F.C (F.right j) < 0 := by
  have area := F.right_ccw j
  rw [F.right_area] at area
  have h : 0 < (1 - F.b) * ((F.right j).1 - (F.right j).2) := by
    linarith only [area, mul_nonneg F.bottom_pos.le (sub_nonneg.mpr (F.right_mem j).2.1)]
  have e := pos_of_mul_pos_right h (sub_nonneg.mpr F.bottom_lt.le)
  have d := mul_nonneg F.left_pos.le (sub_nonneg.mpr (F.right_mem j).2.1)
  rw [F.ec_area]
  linarith only [e,d]

theorem de_center (F : Frame) (i : Fin 3) : 0 < sarea F.D F.E (F.center i) := by
  have a : 0 < sarea F.D F.B (F.center i) := (F.center_sign i).1
  rw [F.db_area] at a
  rw [de_area]
  exact mul_pos (sub_pos.mpr F.left_lt) (by
    linarith only [a, mul_nonneg F.bottom_pos.le (sub_nonneg.mpr (F.center_mem i).2.2.2)])

theorem eb_center (F : Frame) (i : Fin 3) : 0 < sarea F.E F.B (F.center i) := by
  have a : 0 < sarea F.D F.B (F.center i) := (F.center_sign i).1
  rw [F.db_area] at a
  rw [eb_area]
  have p := mul_pos F.left_pos a
  have b := mul_nonneg (mul_nonneg (sub_nonneg.mpr F.left_lt.le) F.bottom_pos.le) (F.center_mem i).2.2.1
  linarith only [p,b]

theorem br_center (F : Frame) (i j : Fin 3) : 0 < sarea F.B (F.right j) (F.center i) := by
  apply line_positive (show InTriangle (F.center i) F.D F.B F.C from F.center_sign i)
  · rw [sarea_cycle F.D F.B (F.right j)]
    exact db_right F j
  · rw [sarea_self₁₃]
  · rw [sarea_cycle F.C F.B (F.right j)]
    exact (F.right_ccw j).le

theorem rc_center (F : Frame) (i j : Fin 3) : 0 < sarea (F.right j) F.C (F.center i) := by
  apply line_positive (show InTriangle (F.center i) F.D F.B F.C from F.center_sign i)
  · rw [← sarea_cycle (F.right j) F.C F.D, F.top_area]
    have h := F.dc_actual (Fin.natAdd 7 j) (by
      intro e; have h := congrArg Fin.val e; simp at h) (by
      intro e; have h := congrArg Fin.val e; simp at h; omega)
    rw [F.vertices_right] at h
    exact sub_pos.mpr h
  · rw [← sarea_cycle (F.right j) F.C F.B]
    exact (F.right_ccw j).le
  · rw [sarea_self₂₃]

theorem center_above_ec (F : Frame) (i : Fin 3) (h : 0 < sarea F.E F.C (F.center i)) :
    InTriangle (F.center i) F.D F.E F.C :=
  ⟨de_center F i, h, (F.center_sign i).2.2⟩

theorem center_below_ec (F : Frame) (i : Fin 3) (h : sarea F.E F.C (F.center i) < 0) :
    InTriangle (F.center i) F.E F.B F.C :=
  ⟨eb_center F i, (F.center_sign i).2.1, by rw [sarea_swap₁₂]; exact neg_pos.mpr h⟩

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
