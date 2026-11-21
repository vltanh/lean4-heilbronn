module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.SideReduction

/-!
# The empty lower fan and its two surviving sectors
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

open Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)
local notation "t" => ((93 : ℝ) / 2000)

/-- The signed EBH area is strictly below three threshold triangles. -/
theorem bridge_area_lt {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {h f x : Fin 3} {R : Point} (F : CaseData P b l p r) (H : RightSupport P b r h f x R) :
    sarea (ptE l) (ptB b) (P (r h)) < 5563 / 25000 := by
  have hL := left_triangle_floor F (left_is_triangle F)
  have hh := empty_bridge_lt F.bottom_pos F.bottom_half F.left_pos.le hL
    (F.square (r h)) (H.contact_height F)
  have ee : sarea (ptE l) (ptB b) (P (r h)) =
      b * (P (r h)).2 + l * ((P (r h)).1 - b) := by unfold ptE ptB sarea; ring
  rwa [ee]

/-- An actual point inside EBH would subdivide it into three large enough triangles. -/
theorem bridge_empty {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {h f x : Fin 3} {R : Point} (F : CaseData P b l p r) (H : RightSupport P b r h f x R)
    (i : Fin 10) : ¬ InTriangle (P i) (ptE l) (ptB b) (P (r h)) := by
  intro hI
  have g : InTriangle (P i) (P 2) (P 3) (P (r h)) := by rw [F.e_eq, F.b_eq]; exact hI
  have h1 := positive_clearance F.floor 2 3 i g.1
  have h2 := positive_clearance F.floor 3 (r h) i g.2.1
  have h3 := positive_clearance F.floor (r h) 2 i g.2.2
  have e := sarea_add_sarea_add_sarea (P 2) (P 3) (P (r h)) (P i)
  have b := bridge_area_lt F H
  rw [← F.e_eq, ← F.b_eq] at b
  linarith only [h1, h2, h3, e, b]

private theorem de_positive {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (i : Fin 10) (hi0 : i ≠ 0) (hi2 : i ≠ 2) :
    0 < sarea ptD (ptE l) (P i) := by
  have n := sarea_ne_zero_of_min_pos (lt_of_lt_of_le (by norm_num) F.floor) 0 2 i (by decide)
    hi2.symm hi0.symm
  rw [F.d_eq, F.e_eq] at n
  have e : sarea ptD (ptE l) (P i) = (1 - l) * (P i).1 := by unfold ptD ptE sarea; ring
  apply lt_of_le_of_ne _ n.symm
  rw [e]
  exact mul_nonneg (sub_nonneg.mpr F.left_lt.le) (F.square i).1

private theorem eh_ne {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (h : Fin 3) (i : Fin 10) (hi : i ≠ 2) (hi' : i ≠ r h) :
    sarea (ptE l) (P (r h)) (P i) ≠ 0 := by
  rw [← F.e_eq]
  exact sarea_ne_zero_of_min_pos (lt_of_lt_of_le (by norm_num) F.floor) 2 (r h) i
    (F.right_ne h).2.2.1.symm hi'.symm hi.symm

/-- Positive EB and BH signs force the point above EH because EBH is empty. -/
theorem above_eh_of_bridge {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {h f x : Fin 3} {R : Point} (F : CaseData P b l p r) (H : RightSupport P b r h f x R)
    (i : Fin 10) (hi : i ≠ 2) (hi' : i ≠ r h)
    (hEB : 0 < sarea (ptE l) (ptB b) (P i)) (hBH : 0 < sarea (ptB b) (P (r h)) (P i)) :
    0 < sarea (ptE l) (P (r h)) (P i) := by
  rcases (eh_ne F h i hi hi').lt_or_gt with hn | hp
  · exfalso
    exact bridge_empty F H i ⟨hEB, hBH, by rw [sarea_swap₁₂ (ptE l) (P (r h))]; exact neg_pos.mpr hn⟩
  · exact hp

/-- The left additional point lies in DEH. -/
theorem left_inside_DEH {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {h f x : Fin 3} {R : Point} (F : CaseData P b l p r) (H : RightSupport P b r h f x R) :
    InTriangle (P p) ptD (ptE l) (P (r h)) := by
  classical
  let Q := P p
  let B := ptB b
  let G := P (r h)
  have hDB : sarea ptD B Q < 0 := (Finset.mem_filter.mp F.left_label).2
  have he : sarea ptD B Q = Q.1 - b * (1 - Q.2) := by unfold ptD B ptB sarea; ring
  have hQ : Q.1 < b * (1 - Q.2) := by rw [he] at hDB; linarith only [hDB]
  have hBQP : 0 < sarea B G Q := by
    have e : sarea B G Q = (G.1 - b) * Q.2 + (b - Q.1) * G.2 := by unfold B ptB sarea; ring
    have hQx : Q.1 ≤ b := by linarith only [hQ, mul_nonneg F.bottom_pos.le (F.square p).2.2.1]
    have nonneg : 0 ≤ sarea B G Q := by
      rw [e]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr (right_horizontal F h).le) (F.square p).2.2.1)
        (mul_nonneg (sub_nonneg.mpr hQx) (F.square (r h)).2.2.1)
    have hn : sarea B G Q ≠ 0 := by
      rw [show B = P 3 from F.b_eq.symm]
      exact sarea_ne_zero_of_min_pos (lt_of_lt_of_le (by norm_num) F.floor) 3 (r h) p
        (F.right_ne h).2.2.2.1.symm (F.right_ne h).2.2.2.2 (F.left_ne.2.2.2).symm
    exact lt_of_le_of_ne nonneg hn.symm
  refine ⟨de_positive F p F.left_ne.1 F.left_ne.2.2.1,
    above_eh_of_bridge F H p F.left_ne.2.2.1 (F.right_ne h).2.2.2.2.symm
      (left_is_triangle F).2.1 hBQP, ?_⟩
  have e : sarea G ptD Q = G.1 * (1 - Q.2) - (1 - G.2) * Q.1 := by unfold ptD sarea; ring
  rw [e]
  have u := mul_le_mul_of_nonneg_right (show 1 - G.2 ≤ 1 by linarith only [(F.square (r h)).2.2.1])
    (F.square p).1
  have v := mul_le_mul_of_nonneg_right (right_horizontal F h).le (sub_nonneg.mpr (F.square p).2.2.2)
  linarith only [hQ, u, v]

/-- The central right support point is above EH. -/
theorem right_above_EH {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {h f x : Fin 3} {R : Point} (F : CaseData P b l p r) (H : RightSupport P b r h f x R) :
    0 < sarea (ptE l) (P (r h)) (P (r x)) := by
  have e : sarea (ptE l) (ptB b) (P (r x)) =
      b * (P (r x)).2 + l * ((P (r x)).1 - b) := by unfold ptE ptB sarea; ring
  apply above_eh_of_bridge F H (r x) (F.right_ne x).2.2.1 (F.right_inj.ne H.hxne.symm) _ (right_cell_II F H).1.2.1
  rw [e]
  exact add_pos_of_nonneg_of_pos (mul_nonneg F.bottom_pos.le (F.square (r x)).2.2.1)
    (mul_pos F.left_pos (sub_pos.mpr (right_horizontal F x)))

/-- Clearing the affine barycentric denominator for a line determinant. -/
theorem line_identity (U V A B C Z : Point) :
    sarea A B C * sarea U V Z =
      sarea A B Z * sarea U V C + sarea B C Z * sarea U V A + sarea C A Z * sarea U V B := by
  unfold sarea
  ring

/-- A line is positive in a triangle if it is positive at one vertex
and nonnegative at both others. -/
theorem line_positive {U V A B C Z : Point} (hi : InTriangle Z A B C)
    (ha : 0 ≤ sarea U V A) (hb : 0 ≤ sarea U V B) (hc : 0 < sarea U V C) :
    0 < sarea U V Z := by
  have e := line_identity U V A B C Z
  by_contra! hn
  linarith only [e, mul_nonpos_of_nonneg_of_nonpos (inTri_pos hi).le hn,
    mul_pos hi.1 hc, mul_nonneg hi.2.1.le ha, mul_nonneg hi.2.2.le hb]

private theorem fan_placement {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (h : Fin 3) (i : Fin 10) (hi0 : i ≠ 0) (hi2 : i ≠ 2) (hih : i ≠ r h)
    (hEH : 0 < sarea (ptE l) (P (r h)) (P i)) (hHC : 0 < sarea (P (r h)) ptC (P i))
    (hCD : 0 < sarea ptC ptD (P i)) :
    InTriangle (P i) ptD (ptE l) (P (r h)) ∨ InTriangle (P i) ptD (P (r h)) ptC := by
  have nDH : sarea ptD (P (r h)) (P i) ≠ 0 := by
    rw [← F.d_eq]
    exact sarea_ne_zero_of_min_pos (lt_of_lt_of_le (by norm_num) F.floor) 0 (r h) i
      (F.right_ne h).1.symm hih.symm hi0.symm
  rcases nDH.lt_or_gt with hD | hD
  · exact Or.inl ⟨de_positive F i hi0 hi2, hEH, by rw [sarea_swap₁₂ ptD (P (r h))]; exact neg_pos.mpr hD⟩
  · exact Or.inr ⟨hD, hHC, hCD⟩

/-- The central labels lie in the two surviving sectors at the bottom
support contact. -/
theorem central_sectors {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {h f x : Fin 3} {R : Point} (F : CaseData P b l p r) (H : RightSupport P b r h f x R)
    (i : Fin 10) (hi : i ∈ centralLabels b P) :
    InTriangle (P i) ptD (ptE l) (P (r h)) ∨ InTriangle (P i) ptD (P (r h)) ptC := by
  classical
  let Z := P i
  let G := P (r h)
  let B := ptB b
  let E := ptE l
  obtain ⟨hi0, -, -⟩ := other_ne (Finset.mem_filter.mp hi).1
  have hc : InTriangle Z ptD B ptC := (Finset.mem_filter.mp hi).2
  have hi2 : i ≠ 2 := by
    rintro rfl
    exact lt_asymm hc.1 F.e_left
  have hih : i ≠ r h := by
    rintro rfl
    have hg := (Finset.mem_filter.mp (F.right_labels h)).2
    exact lt_asymm hc.2.1 hg
  have e1 : 0 ≤ sarea E B ptD := by
    have e : sarea E B ptD = b * (1 - l) := by unfold E B ptD ptE ptB sarea; ring
    rw [e]
    exact mul_nonneg F.bottom_pos.le (sub_nonneg.mpr F.left_lt.le)
  have e2 : 0 < sarea E B ptC := by
    have e : sarea E B ptC = b * (1 - l) + l := by unfold E B ptC ptE ptB sarea; ring
    rw [e]
    exact add_pos_of_nonneg_of_pos (mul_nonneg F.bottom_pos.le (sub_nonneg.mpr F.left_lt.le)) F.left_pos
  have e3 : 0 ≤ sarea B G ptD := by
    have e : sarea B G ptD = G.1 - b + b * G.2 := by unfold B ptB ptD sarea; ring
    rw [e]
    exact add_nonneg (sub_nonneg.mpr (right_horizontal F h).le)
      (mul_nonneg F.bottom_pos.le (F.square (r h)).2.2.1)
  have e4 : 0 < sarea B G ptC := by rw [sarea_cycle ptC B G]; exact right_ray_pos F h
  have e5 : 0 < sarea G ptC ptD := by
    have e : sarea G ptC ptD = 1 - G.2 := by unfold ptC ptD sarea; ring
    rw [e]
    have hh := H.contact_height F
    have hp := div_pos (by norm_num : 0 < σ) (mul_pos kEnd_pos (show 0 < 1 - b by linarith only [F.bottom_half]))
    linarith only [hh, hp]
  have e6 : 0 ≤ sarea G ptC B := by rw [sarea_cycle B G ptC]; exact e4.le
  have he : 0 < sarea E B Z := line_positive hc e1 (sarea_self₂₃ E B).ge e2
  have hbh : 0 < sarea B G Z := line_positive hc e3 (sarea_self₁₃ B G).ge e4
  have hh : 0 < sarea G ptC Z := line_positive (inTri_rot hc) e6 (sarea_self₂₃ G ptC).ge e5
  exact fan_placement F h i hi0 hi2 hih (above_eh_of_bridge F H i hi2 hih he hbh) hh hc.2.2

/-- The free right point also lies in the two surviving sectors. -/
theorem right_sectors {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {h f x : Fin 3} {R : Point} (F : CaseData P b l p r) (H : RightSupport P b r h f x R) :
    InTriangle (P (r x)) ptD (ptE l) (P (r h)) ∨ InTriangle (P (r x)) ptD (P (r h)) ptC := by
  have hcd : 0 < sarea ptC ptD (P (r x)) := by
    have e : sarea ptC ptD (P (r x)) = 1 - (P (r x)).2 := by unfold ptD ptC sarea; ring
    have n : sarea ptC ptD (P (r x)) ≠ 0 := by
      rw [← F.c_eq, ← F.d_eq]
      exact sarea_ne_zero_of_min_pos (lt_of_lt_of_le (by norm_num) F.floor) 1 0 (r x) (by decide)
        (F.right_ne x).1.symm (F.right_ne x).2.1.symm
    apply lt_of_le_of_ne _ n.symm
    rw [e]
    exact sub_nonneg.mpr (F.square _).2.2.2
  exact fan_placement F h (r x) (F.right_ne x).1 (F.right_ne x).2.2.1
    (F.right_inj.ne H.hxne.symm) (right_above_EH F H) (right_cell_II F H).1.2.2 hcd

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
