module

public import Heilbronn.Ten.Hulls.QuadrilateralThree.Distribution

/-! Diagonal coordinates, sector inclusions, and the rational boxes of the four patterns. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.QuadrilateralThree

open Heilbronn.Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)
open Heilbronn.Nine.CornerFamilies (Distributed)

/-- A positive-clearance configuration in one of the four diagonal sector patterns. -/
structure Placement (p : Pattern) (z : ℕ → ℝ) (t : Threshold := .affine) : Prop where
  clearance : Clearance (config p z) t
  a_pos : 0 < z 0
  a_lt_one : z 0 < 1
  b_pos : 0 < z 1
  b_lt_one : z 1 < 1
  magnitude_pos : ∀ i, 2 ≤ i → i < 8 → 0 < z i
  padding : ∀ i, 8 ≤ i → z i = t.real
  P_in : InQuad (config p z 4) (config p z 0) (config p z 1) (config p z 2) (config p z 3)
  Q_in : InQuad (config p z 5) (config p z 0) (config p z 1) (config p z 2) (config p z 3)
  R_in : InQuad (config p z 6) (config p z 0) (config p z 1) (config p z 2) (config p z 3)
  square_distribution : t = .square → DistributedTriples (config p z)

section

variable {p : Pattern} {z : ℕ → ℝ} {t : Threshold}

local notation "V" => config p z
local notation "s" => t.real

theorem hull_determinants :
    sarea (V 0) (V 1) (V 2) = z 1 ∧ sarea (V 0) (V 1) (V 3) = z 0 ∧
    sarea (V 0) (V 2) (V 3) = 1 - z 1 ∧ sarea (V 1) (V 2) (V 3) = 1 - z 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [config, sarea]
  ring

theorem hull_area : 2 * quadArea (V 0) (V 1) (V 2) (V 3) = 1 := by
  unfold quadArea
  rw [hull_determinants.1, hull_determinants.2.2.1]
  ring

theorem Placement.hull_convex (h : Placement p z t) : ConvexQuad (V 0) (V 1) (V 2) (V 3) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hull_determinants (p := p) (z := z)
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [h₁, h.b_pos]
  · linarith only [h₄, h.a_lt_one]
  · rw [sarea_cycle (V 0) (V 2) (V 3)]; linarith only [h₃, h.b_lt_one]
  · rw [sarea_cycle, sarea_cycle]; linarith only [h₂, h.a_pos]

theorem ab_bounds (h : Placement p z t) : s ≤ z 0 ∧ z 0 ≤ 1 - s ∧ s ≤ z 1 ∧ z 1 ≤ 1 - s := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hull_determinants (p := p) (z := z)
  have le₁ := clearance_abs h.clearance 0 1 2 (by decide) (by decide) (by decide)
  have le₂ := clearance_abs h.clearance 0 1 3 (by decide) (by decide) (by decide)
  have le₃ := clearance_abs h.clearance 0 2 3 (by decide) (by decide) (by decide)
  have le₄ := clearance_abs h.clearance 1 2 3 (by decide) (by decide) (by decide)
  rw [h₁, abs_of_pos h.b_pos] at le₁
  rw [h₂, abs_of_pos h.a_pos] at le₂
  rw [h₃, abs_of_pos (sub_pos.mpr h.b_lt_one)] at le₃
  rw [h₄, abs_of_pos (sub_pos.mpr h.a_lt_one)] at le₄
  exact ⟨le₂, by linarith, le₁, by linarith⟩

/-- The diagonal triangle determinants are the actual vertical coordinate and the negative
horizontal coordinate, since both diagonal lengths in the affine coordinates equal one. -/
theorem diag_AC (i : Fin 7) : sarea (V 0) (V 2) (V i) = (V i).2 := by
  change sarea (-z 0, 0) (1 - z 0, 0) (V i) = _
  unfold sarea
  ring

theorem diag_BD (i : Fin 7) : sarea (V 1) (V 3) (V i) = -(V i).1 := by
  change sarea (0, -z 1) (0, 1 - z 1) (V i) = _
  unfold sarea
  ring

theorem in_ACD {i : Fin 7} (h : InQuad (V i) (V 0) (V 1) (V 2) (V 3)) (hy : 0 < (V i).2) :
    InTriangle (V i) (V 0) (V 2) (V 3) := by
  exact ⟨by rwa [diag_AC], h.2.2.1, h.2.2.2⟩

theorem in_ABC {i : Fin 7} (h : InQuad (V i) (V 0) (V 1) (V 2) (V 3)) (hy : (V i).2 < 0) :
    InTriangle (V i) (V 0) (V 1) (V 2) := by
  refine ⟨h.1, h.2.1, ?_⟩
  rwa [sarea_swap₁₂, diag_AC, neg_pos]

theorem in_BCD {i : Fin 7} (h : InQuad (V i) (V 0) (V 1) (V 2) (V 3)) (hx : 0 < (V i).1) :
    InTriangle (V i) (V 1) (V 2) (V 3) := by
  refine ⟨h.2.1, h.2.2.1, ?_⟩
  rwa [sarea_swap₁₂, diag_BD, neg_neg]

theorem in_ABD {i : Fin 7} (h : InQuad (V i) (V 0) (V 1) (V 2) (V 3)) (hx : (V i).1 < 0) :
    InTriangle (V i) (V 0) (V 1) (V 3) := by
  refine ⟨h.1, ?_, h.2.2.2⟩
  rwa [diag_BD, neg_pos]

private theorem magnitude_lower_pair (h : Placement p z t) (i : Fin 7)
    (hi₀ : i ≠ 0) (hi₁ : i ≠ 1) (hi₂ : i ≠ 2) (hi₃ : i ≠ 3) :
    s ≤ |(V i).1| ∧ s ≤ |(V i).2| := by
  have hx := clearance_abs h.clearance 1 3 i (by decide) hi₃.symm hi₁.symm
  have hy := clearance_abs h.clearance 0 2 i (by decide) hi₂.symm hi₀.symm
  rw [diag_BD, abs_neg] at hx
  rw [diag_AC] at hy
  exact ⟨hx, hy⟩

theorem magnitude_lower (h : Placement p z t) :
    s ≤ z 2 ∧ s ≤ z 3 ∧ s ≤ z 4 ∧ s ≤ z 5 ∧ s ≤ z 6 ∧ s ≤ z 7 := by
  have h₄ := magnitude_lower_pair h 4 (by decide) (by decide) (by decide) (by decide)
  have h₅ := magnitude_lower_pair h 5 (by decide) (by decide) (by decide) (by decide)
  have h₆ := magnitude_lower_pair h 6 (by decide) (by decide) (by decide) (by decide)
  have hx (i : ℕ) (hi₀ : 2 ≤ i) (hi₁ : i < 8) : |z i| = z i :=
    abs_of_pos (h.magnitude_pos i hi₀ hi₁)
  cases p <;> simp [config, negative, hx] at h₄ h₅ h₆ <;> exact ⟨h₄.1, h₄.2, h₅.1, h₅.2, h₆.1, h₆.2⟩

private theorem magnitude_upper_calc {M N x y : ℝ} (hM : 0 < M) (hM₁ : M ≤ 1 - s)
    (hN : 0 < N) (hN₁ : N ≤ 1 - s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : s ≤ N * M - N * x - M * y) : x ≤ 1 - 2 * s ∧ y ≤ 1 - 2 * s := by
  have hNx : s ≤ N * (M - x) := by nlinarith only [h, mul_nonneg hM.le hy]
  have hMy : s ≤ M * (N - y) := by nlinarith only [h, mul_nonneg hN.le hx]
  have ex : 0 ≤ M - x := le_of_lt (pos_of_mul_pos_right (by linarith only [hNx,t.real_pos]) hN.le)
  have ey : 0 ≤ N - y := le_of_lt (pos_of_mul_pos_right (by linarith only [hMy,t.real_pos]) hM.le)
  have nx := mul_le_mul_of_nonneg_right (show N ≤ 1 by linarith only [hN₁,t.real_pos]) ex
  have my := mul_le_mul_of_nonneg_right (show M ≤ 1 by linarith only [hM₁,t.real_pos]) ey
  exact ⟨by linarith only [nx, hNx, hM₁], by linarith only [my, hMy, hN₁]⟩

private theorem clearance_pos {P : Fin 7 → Point} (h : Clearance P t) (i j k : Fin 7)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hs : 0 < sarea (P i) (P j) (P k)) :
    s ≤ sarea (P i) (P j) (P k) := by
  simpa only [abs_of_pos hs] using clearance_abs h i j k hij hjk hik

/-- All six positive magnitudes are at most `1 - 2σ`. -/
theorem magnitude_upper (h : Placement p z t) :
    z 2 ≤ 1 - 2 * s ∧ z 3 ≤ 1 - 2 * s ∧ z 4 ≤ 1 - 2 * s ∧ z 5 ≤ 1 - 2 * s ∧
    z 6 ≤ 1 - 2 * s ∧ z 7 ≤ 1 - 2 * s := by
  obtain ⟨ha, ha', hb, hb'⟩ := ab_bounds h
  obtain ⟨hx, hy, hu, hv, hr, hw⟩ := magnitude_lower h
  have ha'' : 0 < 1 - z 0 := sub_pos.mpr h.a_lt_one
  have hb'' : 0 < 1 - z 1 := sub_pos.mpr h.b_lt_one
  have bound_pos_pos (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
      (ht : s ≤ sarea (V 2) (V 3) (x, y)) :=
    magnitude_upper_calc ha'' (by linarith only [ha]) hb'' (by linarith only [hb]) hx hy (by
      change s ≤ sarea (1 - z 0, 0) (0, 1 - z 1) (x, y) at ht
      unfold sarea at ht
      linarith only [ht])
  have bound_neg_pos (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
      (ht : s ≤ sarea (V 3) (V 0) (-x, y)) :=
    magnitude_upper_calc h.a_pos ha' hb'' (by linarith only [hb]) hx hy (by
      change s ≤ sarea (0, 1 - z 1) (-z 0, 0) (-x, y) at ht
      unfold sarea at ht
      linarith only [ht])
  have bound_neg_neg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
      (ht : s ≤ sarea (V 0) (V 1) (-x, -y)) :=
    magnitude_upper_calc h.a_pos ha' h.b_pos hb' hx hy (by
      change s ≤ sarea (-z 0, 0) (0, -z 1) (-x, -y) at ht
      unfold sarea at ht
      linarith only [ht])
  have bP := bound_pos_pos (z 2) (z 3) (by linarith only [hx,t.real_pos]) (by linarith only [hy,t.real_pos])
    (clearance_pos h.clearance 2 3 4 (by decide) (by decide) (by decide) h.P_in.2.2.1)
  suffices hQR : (z 4 ≤ 1 - 2 * s ∧ z 5 ≤ 1 - 2 * s) ∧ (z 6 ≤ 1 - 2 * s ∧ z 7 ≤ 1 - 2 * s) from
    ⟨bP.1, bP.2, hQR.1.1, hQR.1.2, hQR.2.1, hQR.2.2⟩
  have hu₀ : 0 ≤ z 4 := by linarith only [hu,t.real_pos]
  have hv₀ : 0 ≤ z 5 := by linarith only [hv,t.real_pos]
  have hr₀ : 0 ≤ z 6 := by linarith only [hr,t.real_pos]
  have hw₀ : 0 ≤ z 7 := by linarith only [hw,t.real_pos]
  cases p
  · exact ⟨bound_pos_pos _ _ hu₀ hv₀ (clearance_pos h.clearance 2 3 5 (by decide) (by decide) (by decide) h.Q_in.2.2.1),
      bound_pos_pos _ _ hr₀ hw₀ (clearance_pos h.clearance 2 3 6 (by decide) (by decide) (by decide) h.R_in.2.2.1)⟩
  · exact ⟨bound_pos_pos _ _ hu₀ hv₀ (clearance_pos h.clearance 2 3 5 (by decide) (by decide) (by decide) h.Q_in.2.2.1),
      bound_neg_pos _ _ hr₀ hw₀ (clearance_pos h.clearance 3 0 6 (by decide) (by decide) (by decide) h.R_in.2.2.2)⟩
  · exact ⟨bound_pos_pos _ _ hu₀ hv₀ (clearance_pos h.clearance 2 3 5 (by decide) (by decide) (by decide) h.Q_in.2.2.1),
      bound_neg_neg _ _ hr₀ hw₀ (clearance_pos h.clearance 0 1 6 (by decide) (by decide) (by decide) h.R_in.1)⟩
  · exact ⟨bound_neg_pos _ _ hu₀ hv₀ (clearance_pos h.clearance 3 0 5 (by decide) (by decide) (by decide) h.Q_in.2.2.2),
      bound_neg_neg _ _ hr₀ hw₀ (clearance_pos h.clearance 0 1 6 (by decide) (by decide) (by decide) h.R_in.1)⟩

/-- The three points belong to the full diagonal half-triangles indicated by the signs of their
coordinates. These membership facts give the extra restrictions on the diagonal offsets. -/
theorem Placement.box (h : Placement p z t) : ∀ i, (low p i t : ℝ) ≤ z i ∧ z i ≤ (high p i t : ℝ) := by
  obtain ⟨ha, ha', hb, hb'⟩ := ab_bounds h
  obtain ⟨hx, hy, hu, hv, hr, hw⟩ := magnitude_lower h
  obtain ⟨hx', hy', hu', hv', hr', hw'⟩ := magnitude_upper h
  have h4x : 0 < (V 4).1 := h.magnitude_pos 2 (by decide) (by decide)
  have h4y : 0 < (V 4).2 := h.magnitude_pos 3 (by decide) (by decide)
  have h5x : 0 < z 4 := h.magnitude_pos 4 (by decide) (by decide)
  have h5y : 0 < (V 5).2 := h.magnitude_pos 5 (by decide) (by decide)
  have h6x : 0 < z 6 := h.magnitude_pos 6 (by decide) (by decide)
  have h6y : 0 < z 7 := h.magnitude_pos 7 (by decide) (by decide)
  have hP_upper := in_ACD h.P_in h4y
  have hQ_upper := in_ACD h.Q_in h5y
  have hP_right := in_BCD h.P_in h4x
  have hab : (low p 0 t : ℝ) ≤ z 0 ∧ z 0 ≤ (high p 0 t : ℝ) ∧
      (low p 1 t : ℝ) ≤ z 1 ∧ z 1 ≤ (high p 1 t : ℝ) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hull_determinants (p := p) (z := z)
    cases p
    · have hR_upper := in_ACD h.R_in h6y
      have hQ_right := in_BCD h.Q_in h5x
      have hR_right := in_BCD h.R_in h6x
      have tA := three_triangle_cost h.clearance 1 2 3 4 5 6 (by decide) hP_right hQ_right hR_right
      have tB := three_triangle_cost h.clearance 0 2 3 4 5 6 (by decide) hP_upper hQ_upper hR_upper
      norm_num [low, high, Rat.cast_mul, Rat.cast_sub, J]
      refine ⟨ha, ?_, hb, ?_⟩
      · linarith only [tA, h₄]
      · linarith only [tB, h₃]
    · have hR_upper := in_ACD h.R_in h6y
      have hQ_right := in_BCD h.Q_in h5x
      have hR_left := in_ABD h.R_in (show -z 6 < 0 by linarith only [h6x])
      have tA := two_triangle_cost h.clearance 1 2 3 4 5 (by decide) hP_right hQ_right
      have tA' := one_triangle_cost h.clearance 0 1 3 6 (by decide) hR_left
      have tB := three_triangle_cost h.clearance 0 2 3 4 5 6 (by decide) hP_upper hQ_upper hR_upper
      norm_num [low, high, Rat.cast_mul, Rat.cast_sub, J, K]
      refine ⟨?_, ?_, hb, ?_⟩
      · linarith only [tA', h₂]
      · linarith only [tA, h₄]
      · linarith only [tB, h₃]
    · have hQ_right := in_BCD h.Q_in h5x
      have hR_left := in_ABD h.R_in (show -z 6 < 0 by linarith only [h6x])
      have hR_lower := in_ABC h.R_in (show -z 7 < 0 by linarith only [h6y])
      have tA := two_triangle_cost h.clearance 1 2 3 4 5 (by decide) hP_right hQ_right
      have tA' := one_triangle_cost h.clearance 0 1 3 6 (by decide) hR_left
      have tB := two_triangle_cost h.clearance 0 2 3 4 5 (by decide) hP_upper hQ_upper
      have tB' := one_triangle_cost h.clearance 0 1 2 6 (by decide) hR_lower
      norm_num [low, high, Rat.cast_mul, Rat.cast_sub, K]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linarith only [tA', h₂]
      · linarith only [tA, h₄]
      · linarith only [tB', h₁]
      · linarith only [tB, h₃]
    · have hQ_left := in_ABD h.Q_in (show -z 4 < 0 by linarith only [h5x])
      have hR_left := in_ABD h.R_in (show -z 6 < 0 by linarith only [h6x])
      have hR_lower := in_ABC h.R_in (show -z 7 < 0 by linarith only [h6y])
      have tA := one_triangle_cost h.clearance 1 2 3 4 (by decide) hP_right
      have tA' := two_triangle_cost h.clearance 0 1 3 5 6 (by decide) hQ_left hR_left
      have tB := two_triangle_cost h.clearance 0 2 3 4 5 (by decide) hP_upper hQ_upper
      have tB' := one_triangle_cost h.clearance 0 1 2 6 (by decide) hR_lower
      norm_num [low, high, Rat.cast_mul, Rat.cast_sub, K]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linarith only [tA', h₂]
      · linarith only [tA, h₄]
      · linarith only [tB', h₁]
      · linarith only [tB, h₃]
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
  · exact ⟨hab.1, hab.2.1⟩
  · exact ⟨hab.2.2.1, hab.2.2.2⟩
  · norm_num [low, high, Rat.cast_mul, Rat.cast_sub]; exact ⟨hx, by linarith only [hx']⟩
  · norm_num [low, high, Rat.cast_mul, Rat.cast_sub]; exact ⟨hy, by linarith only [hy']⟩
  · norm_num [low, high, Rat.cast_mul, Rat.cast_sub]; exact ⟨hu, by linarith only [hu']⟩
  · norm_num [low, high, Rat.cast_mul, Rat.cast_sub]; exact ⟨hv, by linarith only [hv']⟩
  · norm_num [low, high, Rat.cast_mul, Rat.cast_sub]; exact ⟨hr, by linarith only [hr']⟩
  · norm_num [low, high, Rat.cast_mul, Rat.cast_sub]; exact ⟨hw, by linarith only [hw']⟩
  · rw [h.padding _ (by omega)]
    norm_num [low, high, Rat.cast_mul, Rat.cast_sub, t.real_pos.le]
    cases t <;> norm_num [Threshold.real]

/-- The triple above the horizontal diagonal is distributed; any clustered labeling would
contradict the stronger triangle bound inside the area-one quadrilateral. -/
theorem Placement.distributed (h : Placement p z t) (hr : 0 < (V 6).2) :
    Distributed (V 0) (V 2) (V 3) (V 4) (V 5) (V 6) := by
  have hx := in_ACD h.P_in (h.magnitude_pos 3 (by decide) (by decide))
  have hy := in_ACD h.Q_in (h.magnitude_pos 5 (by decide) (by decide))
  have hz := in_ACD h.R_in hr
  cases t
  ·
    by_contra hn
    have ht := ClusteredTriangle.minTriangleArea_lt_of_clustered
      (Or.inl hx) (Or.inl hy) (Or.inl hz) hn
    have hm : (93 / 2000 : ℝ) ≤ minTriangleArea ![V 0, V 2, V 3, V 4, V 5, V 6] :=
      min_sub h.clearance _ ![0, 2, 3, 4, 5, 6] (by decide) (by decide)
        (by intro j; fin_cases j <;> rfl)
    have hdet := (hull_determinants (p := p) (z := z)).2.2.1
    rw [triangleArea_eq, hdet, abs_of_pos (sub_pos.mpr h.b_lt_one)] at ht
    linarith only [ht, hm, h.b_pos]
  · exact h.square_distribution rfl 0 2 3 4 5 6 (by decide) (Or.inl hx) (Or.inl hy) (Or.inl hz)

end
end Heilbronn.Ten.QuadrilateralThree
