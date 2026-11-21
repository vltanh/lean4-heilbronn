module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.CentralSelection

/-!
# Common geometric clearances for the selected central point
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

open Nine.TypeII Nine.CornerFamilies

theorem central_ne_coreLabel {P : Fin 10 → Point} {b l : ℝ} {p y : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (hy : y ∈ centralLabels b P) (j k x : Fin 3) (i : Fin 8) :
    y ≠ coreLabels p r j k x i := by
  have hy' := central_ne F hy
  fin_cases i
  exacts [hy'.1, hy'.2.2.1, hy'.2.2.2.1, hy'.2.2.2.2.2 j, hy'.2.2.2.2.2 k,
    hy'.2.1, hy'.2.2.2.2.1, hy'.2.2.2.2.2 x]

theorem central_sarea_ne {P : Fin 10 → Point} {b l : ℝ} {p y : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R)
    (hy : y ∈ centralLabels b P) (i m : Fin 8) (him : i ≠ m) :
    sarea (vertices b l (P (r j)) (P (r k)) (P p) (P (r x)) i)
      (vertices b l (P (r j)) (P (r k)) (P p) (P (r x)) m) (P y) ≠ 0 := by
  rw [coreVertices_eq F, coreVertices_eq F]
  exact sarea_ne_zero_of_min_pos (lt_of_lt_of_le (by norm_num) F.floor) _ _ _
    ((coreLabels_injective F S).ne him) (central_ne_coreLabel F hy j k x m).symm
    (central_ne_coreLabel F hy j k x i).symm

/-- An oriented line cannot alternate signs on four strictly convex vertices in cyclic order. -/
theorem no_alternating_line {U V A B C D : Point}
    (habc : 0 < sarea A B C) (habd : 0 < sarea A B D)
    (hacd : 0 < sarea A C D) (hbcd : 0 < sarea B C D)
    (ha : 0 < sarea U V A) (hb : sarea U V B < 0)
    (hc : 0 < sarea U V C) (hd : sarea U V D < 0) : False := by
  have e := line_identity U V A B C D
  have hg : sarea C A D < 0 := by rw [sarea_swap₁₂]; exact neg_neg_of_pos hacd
  linarith only [e, mul_neg_of_pos_of_neg habc hd, mul_pos habd hc, mul_pos hbcd ha,
    mul_pos_of_neg_of_neg hg hb]

/-- The signs shared by every case of the central-point argument. -/
structure CentralSigns (b l : ℝ) (H F P X Y : Point) : Prop where
  inside : InTriangle Y ptD (ptB b) ptC
  de : 0 < sarea ptD (ptE l) Y
  eb : 0 < sarea (ptE l) (ptB b) Y
  eh : 0 < sarea (ptE l) H Y
  ef : 0 < sarea (ptE l) F Y
  bh : 0 < sarea (ptB b) H Y
  bf : 0 < sarea (ptB b) F Y
  hf : 0 < sarea H F Y
  hc : 0 < sarea H ptC Y
  fc : 0 < sarea F ptC Y
  dp : 0 < sarea ptD P Y
  bp : sarea (ptB b) P Y < 0
  hp : sarea H P Y < 0
  fp : sarea F P Y < 0
  bx : 0 < sarea (ptB b) X Y
  cx : sarea ptC X Y < 0

/-- The comparison of rays from E gives ECY positive whenever EPY is positive. -/
theorem central_above_EC_of_EP {P : Fin 10 → Point} {b l : ℝ} {p y : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R)
    (hEP : 0 < sarea (ptE l) (P p) (P y)) : 0 < sarea (ptE l) ptC (P y) := by
  have e : (P p).1 * sarea (ptE l) ptC (P y) =
      (P y).1 * sarea (ptE l) ptC (P p) + sarea (ptE l) (P p) (P y) := by
    unfold ptE ptC sarea
    ring
  by_contra! hn
  linarith only [e, hEP, mul_nonneg (F.square y).1
    ((by norm_num : (0 : ℝ) ≤ 93 / 1000).trans (left_above_CE F S)),
    mul_nonpos_of_nonneg_of_nonpos (F.square p).1 hn]

/-- The central point of negative FPY sign satisfies all common signs. -/
theorem central_signs {P : Fin 10 → Point} {b l : ℝ} {p y : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R)
    (hy : y ∈ centralLabels b P) (hFP : sarea (P (r k)) (P p) (P y) < 0) :
    CentralSigns b l (P (r j)) (P (r k)) (P p) (P (r x)) (P y) := by
  classical
  let D := ptD
  let E := ptE l
  let B := ptB b
  let C := ptC
  let H := P (r j)
  let K := P (r k)
  let L := P p
  let X := P (r x)
  let Y := P y
  have hull := anchors_convex F S
  have inC : InTriangle Y D B C := (Finset.mem_filter.mp hy).2
  have ne := central_ne F hy
  have hYx : 0 < Y.1 := by
    have e : sarea D B Y = Y.1 - b * (1 - Y.2) := by unfold D B ptB ptD sarea; ring
    linarith only [inC.1, e, mul_nonneg F.bottom_pos.le (sub_nonneg.mpr (F.square y).2.2.2)]
  have DE : 0 < sarea D E Y := by
    rw [show sarea D E Y = (1 - l) * Y.1 by unfold D E ptD ptE sarea; ring]
    exact mul_pos (sub_pos.mpr F.left_lt) hYx
  have EB : 0 < sarea E B Y := by
    have EBD : 0 ≤ sarea E B D := by
      rw [sarea_cycle]
      exact (hull 0 1 2 (by decide) (by decide)).le
    exact line_positive inC EBD (sarea_self₂₃ _ _).ge (hull 1 2 5 (by decide) (by decide))
  have BH : 0 < sarea B H Y := central_above_B_ray F hy j
  have BF : 0 < sarea B K Y := central_above_B_ray F hy k
  have EH : 0 < sarea E H Y := above_eh_of_bridge F S y ne.2.2.1 (ne.2.2.2.2.2 j) EB BH
  have HF : 0 < sarea H K Y := by
    have HD : 0 ≤ sarea H K D := by rw [sarea_cycle]; exact (hull 0 3 4 (by decide) (by decide)).le
    have HB : 0 ≤ sarea H K B := by rw [sarea_cycle]; exact (hull 2 3 4 (by decide) (by decide)).le
    exact line_positive inC HD HB (hull 3 4 5 (by decide) (by decide))
  have HC : 0 < sarea H C Y := by
    have HB : 0 ≤ sarea H C B := by rw [sarea_cycle]; exact (hull 2 3 5 (by decide) (by decide)).le
    have HD : 0 < sarea H C D := by rw [sarea_cycle]; exact hull 0 3 5 (by decide) (by decide)
    exact line_positive (inTri_rot inC) HB (sarea_self₂₃ _ _).ge HD
  have FC : 0 < sarea K C Y := by
    have KB : 0 ≤ sarea K C B := by rw [sarea_cycle]; exact (hull 2 4 5 (by decide) (by decide)).le
    have KD : 0 < sarea K C D := by rw [sarea_cycle]; exact hull 0 4 5 (by decide) (by decide)
    exact line_positive (inTri_rot inC) KB (sarea_self₂₃ _ _).ge KD
  have DP : 0 < sarea D L Y := by
    have ea : sarea D L Y = (1 - L.2) * Y.1 - L.1 * (1 - Y.2) := by unfold D ptD sarea; ring
    have eb : sarea D B Y = Y.1 - b * (1 - Y.2) := by unfold D B ptD ptB sarea; ring
    have hDb := inC.1
    rw [eb] at hDb
    rw [ea]
    have ht := mul_lt_mul_of_pos_left hDb (show 0 < 1 - L.2 by linarith only [(core_box F S).p_y.2])
    have hL := mul_le_mul_of_nonneg_right (left_coordinates F).le (sub_nonneg.mpr (F.square y).2.2.2)
    linarith only [ht, hL]
  have BP : sarea B L Y < 0 := central_below_BP F hy
  have HP : sarea H L Y < 0 := by
    have nz := central_sarea_ne F S hy 3 6 (by decide)
    change sarea H L Y ≠ 0 at nz
    rcases nz.lt_or_gt with hn | hp
    · exact hn
    · exfalso
      apply no_alternating_line (U := L) (V := Y) (A := D) (B := B) (C := H) (D := K)
        (hull 0 2 3 (by decide) (by decide)) (hull 0 2 4 (by decide) (by decide))
        (hull 0 3 4 (by decide) (by decide)) (hull 2 3 4 (by decide) (by decide))
      · rwa [sarea_cycle]
      · rwa [sarea_cycle]
      · rwa [sarea_cycle]
      · rwa [sarea_cycle]
  have BX : 0 < sarea B X Y := central_above_B_ray F hy x
  have CX : sarea C X Y < 0 := by
    have CD : sarea C X D ≤ 0 := by
      rw [show sarea C X D = X.2 - 1 by unfold C D ptC ptD sarea; ring]
      exact sub_nonpos.mpr (F.square (r x)).2.2.2
    have CB : sarea C X B < 0 := by
      rw [sarea_swap₂₃]
      exact neg_neg_of_pos (right_ray_pos F x)
    exact line_negative (inTri_rot (inTri_rot inC)) (sarea_self₁₃ _ _).le CD CB
  have EF : 0 < sarea E K Y := by
    have ep := central_sarea_ne F S hy 1 6 (by decide)
    change sarea E L Y ≠ 0 at ep
    rcases ep.lt_or_gt with en | ep
    · have ef := central_sarea_ne F S hy 1 4 (by decide)
      change sarea E K Y ≠ 0 at ef
      rcases ef.lt_or_gt with ef | ef
      · exfalso
        have hin : InTriangle Y E H K := ⟨EH, HF, by rw [sarea_swap₁₂]; exact neg_pos.mpr ef⟩
        have no := line_negative (U := L) (V := Y) hin
          (by rw [sarea_cycle]; exact en.le) (by rw [sarea_cycle]; exact HP.le)
          (by rw [sarea_cycle]; exact hFP)
        rw [sarea_self₂₃] at no
        exact (lt_irrefl _ no)
      · exact ef
    · have ec := central_above_EC_of_EP F S ep
      have e : sarea E K Y = K.1 * sarea E C Y + Y.1 * sarea E K C := by
        unfold E C ptE ptC sarea
        ring
      rw [e]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (F.square (r k)).1 ec.le)
        (mul_pos hYx (hull 1 4 5 (by decide) (by decide)))
  exact ⟨inC, DE, EB, EH, EF, BH, BF, HF, HC, FC, DP, BP, HP, hFP, BX, CX⟩

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
