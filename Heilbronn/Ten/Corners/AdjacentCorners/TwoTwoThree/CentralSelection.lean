module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.CorePlacement

/-!
# Selecting a central label in the (2, 2, 3) configuration
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

open Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)
local notation "t" => ((93 : ℝ) / 2000)

theorem two_subdivision_clearance {n : ℕ} {P : Fin n → Point} (h : t ≤ minTriangleArea P)
    (a b c x y : Fin n) (hx : InTriangle (P x) (P a) (P b) (P c))
    (hy : InTriangle (P y) (P a) (P b) (P c)) (hxy : x ≠ y) :
    (149 / 20 : ℝ) * σ ≤ sarea (P a) (P b) (P c) := by
  have ha : a ≠ b := by rintro rfl; exact (by simpa only [sarea_self₁₂, sarea_self₁₃, sarea_self₂₃] using hx.1 : (0 : ℝ) < 0).false
  have hb : a ≠ c := by rintro rfl; exact (by simpa only [sarea_self₁₂, sarea_self₁₃, sarea_self₂₃] using hx.2.2 : (0 : ℝ) < 0).false
  have hc : b ≠ c := by rintro rfl; exact (by simpa only [sarea_self₁₂, sarea_self₁₃, sarea_self₂₃] using hx.2.1 : (0 : ℝ) < 0).false
  have hax : a ≠ x := by rintro rfl; exact (by simpa only [sarea_self₁₂, sarea_self₁₃, sarea_self₂₃] using hx.1 : (0 : ℝ) < 0).false
  have hbx : b ≠ x := by rintro rfl; exact (by simpa only [sarea_self₁₂, sarea_self₁₃, sarea_self₂₃] using hx.1 : (0 : ℝ) < 0).false
  have hcx : c ≠ x := by rintro rfl; exact (by simpa only [sarea_self₁₂, sarea_self₁₃, sarea_self₂₃] using hx.2.1 : (0 : ℝ) < 0).false
  have hay : a ≠ y := by rintro rfl; exact (by simpa only [sarea_self₁₂, sarea_self₁₃, sarea_self₂₃] using hy.1 : (0 : ℝ) < 0).false
  have hby : b ≠ y := by rintro rfl; exact (by simpa only [sarea_self₁₂, sarea_self₁₃, sarea_self₂₃] using hy.1 : (0 : ℝ) < 0).false
  have hcy : c ≠ y := by rintro rfl; exact (by simpa only [sarea_self₁₂, sarea_self₁₃, sarea_self₂₃] using hy.2.1 : (0 : ℝ) < 0).false
  let q : Fin 5 → Fin n := ![a, b, c, x, y]
  have hq : Function.Injective q := by
    rw [← List.nodup_ofFn]
    simp [q, List.ofFn_succ, ha, hb, hc, hax, hbx, hcx, hay, hby, hcy, hxy]
  have hm : t ≤ minTriangleArea ![P a, P b, P c, P x, P y] :=
    min_sub h _ q (by decide) hq (by intro i; fin_cases i <;> rfl)
  have harea := twoInteriorPointLemma (P a) (P b) (P c) (P x) (P y) (Or.inl hx) (Or.inl hy) t
    (by norm_num) hm
  have hbound : (149 / 20 : ℝ) < 4 + 2 * Real.sqrt 3 := by
    have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have hn := Real.sqrt_nonneg (3 : ℝ)
    by_contra! hp
    have htProd := mul_nonneg (show 0 ≤ (69 / 40 : ℝ) - Real.sqrt 3 by linarith only [hp])
      (show 0 ≤ (69 / 40 : ℝ) + Real.sqrt 3 by linarith only [hn])
    nlinarith only [hr, htProd]
  rw [triangleArea_eq, abs_of_pos (inTri_pos hx)] at harea
  linarith only [harea, hbound]

theorem central_ne {P : Fin 10 → Point} {b l : ℝ} {p y : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (hy : y ∈ centralLabels b P) :
    y ≠ 0 ∧ y ≠ 1 ∧ y ≠ 2 ∧ y ≠ 3 ∧ y ≠ p ∧ (∀ i, y ≠ r i) := by
  classical
  obtain ⟨hOther, hY⟩ := Finset.mem_filter.mp hy
  obtain ⟨h0, h1, h3⟩ := other_ne hOther
  refine ⟨h0, h1, ?_, h3, ?_, ?_⟩
  · rintro rfl
    exact lt_asymm hY.1 F.e_left
  · rintro rfl
    exact lt_asymm hY.1 (Finset.mem_filter.mp F.left_label).2
  · intro i
    rintro rfl
    exact lt_asymm hY.2.1 (Finset.mem_filter.mp (F.right_labels i)).2

theorem line_negative {U V A B C Z : Point} (hi : InTriangle Z A B C)
    (ha : sarea U V A ≤ 0) (hb : sarea U V B ≤ 0) (hc : sarea U V C < 0) :
    sarea U V Z < 0 := by
  have h := line_positive (U := V) (V := U) hi
    (by rw [sarea_swap₁₂]; exact neg_nonneg.mpr ha)
    (by rw [sarea_swap₁₂]; exact neg_nonneg.mpr hb)
    (by rw [sarea_swap₁₂]; exact neg_pos.mpr hc)
  rw [sarea_swap₁₂, neg_pos] at h
  exact h

/-- The central point is on the positive side of a ray from B to a right label. -/
theorem central_above_B_ray {P : Fin 10 → Point} {b l : ℝ} {p y : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (hy : y ∈ centralLabels b P) (i : Fin 3) :
    0 < sarea (ptB b) (P (r i)) (P y) := by
  classical
  have e : sarea (ptB b) (P (r i)) ptD =
      (P (r i)).1 - b + b * (P (r i)).2 := by unfold ptB ptD sarea; ring
  have d : 0 ≤ sarea (ptB b) (P (r i)) ptD := by
    rw [e]
    linarith only [right_horizontal F i, mul_nonneg F.bottom_pos.le (F.square (r i)).2.2.1]
  have c : 0 < sarea (ptB b) (P (r i)) ptC := by
    rw [sarea_cycle]
    exact right_ray_pos F i
  exact line_positive (Finset.mem_filter.mp hy).2 d (sarea_self₁₃ _ _).ge c

/-- The central point is below the oriented BP ray. -/
theorem central_below_BP {P : Fin 10 → Point} {b l : ℝ} {p y : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (hy : y ∈ centralLabels b P) : sarea (ptB b) (P p) (P y) < 0 := by
  classical
  have d : sarea (ptB b) (P p) ptD < 0 := by
    rw [sarea_cycle]
    exact (Finset.mem_filter.mp F.left_label).2
  have e : sarea (ptB b) (P p) ptC =
      (P p).1 - b - (1 - b) * (P p).2 := by unfold ptB ptC sarea; ring
  have c : sarea (ptB b) (P p) ptC ≤ 0 := by
    rw [e]
    have hL := left_coordinates F
    linarith only [hL, (F.square p).2.2.1]
  exact line_negative (inTri_rot (Finset.mem_filter.mp hy).2) (sarea_self₁₃ _ _).le c d

/-- At least one of the two central labels has negative FPY sign. -/
theorem select_central {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R)
    (hc : (centralLabels b P).card = 2) :
    ∃ y ∈ centralLabels b P, sarea (P (r k)) (P p) (P y) < 0 := by
  classical
  obtain ⟨y, hy, z, hz, hn⟩ := Finset.one_lt_card.mp (show 1 < (centralLabels b P).card by omega)
  have neg (i : Fin 10) (hi : i ∈ centralLabels b P) :
      sarea (P (r k)) (P p) (P i) ≠ 0 := by
    have hi' := central_ne F hi
    exact sarea_ne_zero_of_min_pos (lt_of_lt_of_le (by norm_num) F.floor) (r k) p i
      (F.right_ne k).2.2.2.2 hi'.2.2.2.2.1.symm (hi'.2.2.2.2.2 k).symm
  rcases (neg y hy).lt_or_gt with hp | hp
  · exact ⟨y, hy, hp⟩
  rcases (neg z hz).lt_or_gt with hq | hq
  · exact ⟨z, hz, hq⟩
  exfalso
  have inside (i : Fin 10) (hi : i ∈ centralLabels b P) (h : 0 < sarea (P (r k)) (P p) (P i)) :
      InTriangle (P i) (P 3) (P (r k)) (P p) := by
    rw [F.b_eq]
    refine ⟨central_above_B_ray F hi k, h, ?_⟩
    rw [sarea_swap₁₂]
    exact neg_pos.mpr (central_below_BP F hi)
  have hf := two_subdivision_clearance F.floor 3 (r k) p y z (inside y hy hp) (inside z hz hq) hn
  let K := P (r k)
  let L := P p
  have hbox := core_box F S
  have e : sarea (ptB b) K L = (K.1 - b) * L.2 + K.2 * (b - L.1) := by unfold ptB sarea; ring
  rw [F.b_eq, e] at hf
  have g₁ : (K.1 - b) * L.2 ≤ (703 / 1000 : ℝ) * (581 / 1000) := by
    exact mul_le_mul (by linarith only [hbox.f_x.2, hbox.bottom.1]) hbox.p_y.2
      (F.square p).2.2.1 (by norm_num)
  have g₂ : K.2 * (b - L.1) ≤ (604 / 1000 : ℝ) * (359 / 1000) := by
    have h : 0 ≤ b - L.1 := by
      linarith only [left_coordinates F, mul_nonneg F.bottom_pos.le (F.square p).2.2.1]
    exact mul_le_mul hbox.f_y.2 (by linarith only [hbox.bottom.2, hbox.p_x.1]) h (by norm_num)
  linarith only [hf, g₁, g₂]

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
