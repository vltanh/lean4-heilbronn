module

public import Heilbronn.Ten.SixBoundary.SupportCells

/-!
# Triangle costs for the lower support placements

The central placement has two occupied anchor triangles. In the mixed
placement the shared occupied triangle, the occupied lower ear, and
the opposite empty ear give a stronger floor on the diagonal container.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary

open Normalization

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point}

private def s : ℝ := 93 / 1000
private def K : ℝ := 149 / 20

private theorem s_pos : 0 < s := by norm_num [s]

private theorem two_lower_triangle_cost
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (u v w : Fin 10) (hu : u.val < 6) (hv : v.val < 6) (hw : w.val < 6)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {i j : Fin 4} (hij : i ≠ j)
    (hi : InTriangle (X i) (sixConfig a h b c e f X u) (sixConfig a h b c e f X v)
      (sixConfig a h b c e f X w))
    (hj : InTriangle (X j) (sixConfig a h b c e f X u) (sixConfig a h b c e f X v)
      (sixConfig a h b c e f X w)) :
    K * s ≤ sarea (sixConfig a h b c e f X u) (sixConfig a h b c e f X v)
      (sixConfig a h b c e f X w) := by
  let P := sixConfig a h b c e f X
  have hm : 93 / 2000 ≤ minTriangleArea ![P u, P v, P w, X i, X j] :=
    min_selected (m := 3) (n := 2) (by decide) hmin ![u, v, w] ![i, j]
      (by intro l; fin_cases l <;> assumption)
      (by rw [← List.nodup_ofFn]; simp [List.ofFn_succ, huv, huw, hvw])
      (by rw [← List.nodup_ofFn]; simp [List.ofFn_succ, hij]) _ (by
        rw [Fin.forall_fin_add]
        constructor
        · intro l
          rw [Fin.append_left]
          fin_cases l <;> rfl
        · intro l
          rw [Fin.append_right, Function.comp_apply, sixConfig_freeIndex]
          fin_cases l <;> rfl)
  have hb := twoInteriorPointLemma _ _ _ _ _ (Or.inl hi) (Or.inl hj)
    (93 / 2000) (by norm_num) hm
  rw [triangleArea_eq, abs_of_pos (inTri_pos hi)] at hb
  have hg : (69 / 40 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  unfold K s
  linarith only [hb, hg]

private theorem one_lower_triangle_cost
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (u v w : Fin 10) (hu : u.val < 6) (hv : v.val < 6) (hw : w.val < 6)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {i : Fin 4}
    (hi : InTriangle (X i) (sixConfig a h b c e f X u) (sixConfig a h b c e f X v)
      (sixConfig a h b c e f X w)) :
    3 * s ≤ sarea (sixConfig a h b c e f X u) (sixConfig a h b c e f X v)
      (sixConfig a h b c e f X w) := by
  have h₁ := anchor_free_area_ge hmin u v huv hu hv i
  have h₂ := anchor_free_area_ge hmin v w hvw hv hw i
  have h₃ := anchor_free_area_ge hmin w u huw.symm hw hu i
  rw [abs_of_pos hi.1] at h₁
  rw [abs_of_pos hi.2.1] at h₂
  rw [abs_of_pos hi.2.2] at h₃
  unfold s
  linarith only [h₁, h₂, h₃, sarea_add_sarea_add_sarea
    (sixConfig a h b c e f X u) (sixConfig a h b c e f X v)
    (sixConfig a h b c e f X w) (X i)]

/-- The area costs of the two actual triangles occupied by a central lower pair. -/
theorem central_support_costs
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j : Fin 4} (hij : i ≠ j)
    (hi : InLowerSupportCell a h b c (X i) .II) (hj : InLowerSupportCell a h b c (X j) .II) :
    (149 / 20) * (93 / 1000) ≤ c * (h - a) ∧ (149 / 20) * (93 / 1000) ≤ h * (c - b) := by
  have h₁ := two_lower_triangle_cost hmin 1 0 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hij hi.2 hj.2
  have h₂ := two_lower_triangle_cost hmin 1 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hij hi.1 hj.1
  change K * s ≤ sarea (0, h) (0, a) (c, 0) at h₁
  change K * s ≤ sarea (0, h) (b, 0) (c, 0) at h₂
  simp only [K, s, sarea] at h₁ h₂
  exact ⟨by nlinarith only [h₁], by nlinarith only [h₂]⟩

/-- The costs of the shared triangle and the occupied lower ear of a mixed pair. -/
theorem mixed_support_costs
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j : Fin 4} (hij : i ≠ j)
    (hi : InLowerSupportCell a h b c (X i) .I) (hj : InLowerSupportCell a h b c (X j) .II) :
    (149 / 20) * (93 / 1000) ≤ c * (h - a) ∧ 3 * (93 / 1000) ≤ b * (h - a) := by
  have h₁ := two_lower_triangle_cost hmin 1 0 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hij hi.2 hj.2
  have h₂ := one_lower_triangle_cost hmin 1 0 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hi.1
  change K * s ≤ sarea (0, h) (0, a) (c, 0) at h₁
  change 3 * s ≤ sarea (0, h) (0, a) (b, 0) at h₂
  simp only [K, s, sarea] at h₁ h₂
  exact ⟨by nlinarith only [h₁], by nlinarith only [h₂]⟩

/-- The mixed placement forces the refined doubled area of the diagonal container. -/
theorem mixed_support_area (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j : Fin 4} (hij : i ≠ j)
    (hLi : InCell a h b c e f (X i) .lower) (hLj : InCell a h b c e f (X j) .lower)
    (hi : InLowerSupportCell a h b c (X i) .I) (hj : InLowerSupportCell a h b c (X j) .II) :
    1510413 / 1780000 ≤ h * c := by
  have hfloor := lower_pair_area hA hmin hij hLi hLj
  obtain ⟨hk, ht⟩ := mixed_support_costs hmin hij hi hj
  obtain ⟨ha, hah, hh, hb, hbc, hc, _, _, _, _⟩ := hA
  have hh0 := ha.trans hah
  have hc0 := hb.trans hbc
  have hprod := mul_pos hh0 hc0
  have hprod1 : h * c ≤ 1 := by
    simpa using mul_le_mul hh.le hc.le hc0.le zero_le_one
  have he : s ≤ a * (c - b) := by
    have habc := two_le_abs (area_of_le_min hmin 0 2 3 (by decide) (by decide) (by decide))
    change 2 * (93 / 2000) ≤ |sarea (0, a) (b, 0) (c, 0)| at habc
    rw [show sarea (0, a) (b, 0) (c, 0) = a * (c - b) by unfold sarea; ring,
      abs_of_pos (mul_pos ha (sub_pos.mpr hbc))] at habc
    unfold s
    linarith only [habc]
  let H := 1 - a / h
  let F := b / c
  let t := s / (h * c)
  have hH : 0 < H := sub_pos.mpr (div_lt_one hh0 |>.mpr hah)
  have hH1 : H < 1 := sub_lt_self _ (div_pos ha hh0)
  have tpos : 0 < t := div_pos s_pos hprod
  have tlo : s ≤ t := (le_div_iff₀ hprod).mpr (by
    simpa using mul_le_mul_of_nonneg_left hprod1 s_pos.le)
  have thi : t ≤ 7 / 64 := (div_le_iff₀ hprod).mpr (by unfold s; linarith only [hfloor])
  have hK : K * t ≤ H := by
    change K * (s / (h * c)) ≤ 1 - a / h
    rw [← mul_div_assoc, div_le_iff₀ hprod]
    have h : (1 - a / h) * (h * c) = c * (h - a) := by field_simp
    rw [h]
    exact hk
  have h3 : 3 * t ≤ H * F := by
    change 3 * (s / (h * c)) ≤ (1 - a / h) * (b / c)
    rw [← mul_div_assoc, div_le_iff₀ hprod]
    have h : (1 - a / h) * (b / c) * (h * c) = b * (h - a) := by field_simp
    rw [h]
    exact ht
  have h1 : t ≤ (1 - H) * (1 - F) := by
    change s / (h * c) ≤ (1 - (1 - a / h)) * (1 - b / c)
    rw [div_le_iff₀ hprod]
    have h : (1 - (1 - a / h)) * (1 - b / c) * (h * c) = a * (c - b) := by field_simp; ring
    rw [h]
    exact he
  have hG : 0 ≤ H * (1 - H) - t * (3 - 2 * H) := by
    nlinarith only [mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr hH1.le),
      mul_le_mul_of_nonneg_right h1 hH.le]
  have hmon : 0 ≤ H + K * t - 1 - 2 * t := by
    have hm : (69 / 100 : ℝ) ≤ K * t := by unfold K s at *; linarith only [tlo]
    linarith only [hm, hK, thi]
  have hGt : 0 ≤ (K * t) * (1 - K * t) - t * (3 - 2 * (K * t)) := by
    nlinarith only [hG, mul_nonneg (sub_nonneg.mpr hK) hmon]
  have htu : t ≤ 1780 / 16241 := by
    by_contra! hbnd
    have hbad := mul_pos tpos (sub_pos.mpr hbnd)
    unfold K at hGt
    nlinarith only [hGt, hbad]
  have hbnd := (div_le_iff₀ hprod).mp htu
  unfold s at hbnd
  linarith only [hbnd]

end

end Heilbronn.Ten.SixBoundary
