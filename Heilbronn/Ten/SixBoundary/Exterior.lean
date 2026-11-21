module

public import Heilbronn.Ten.Hulls.EndpointCapacity

public import Heilbronn.Ten.SixBoundary.Capacity

/-!
# Exterior caps at six contacts

The four-, five-, and six-point endpoint bounds give the first
exterior counts from `N6_EXTERIOR_CUTS.md`. Transposition exchanges
the two side caps.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary

open Normalization
open Nine.SixBoundary (transpose)
open Nine.TypeII (fourPoint_pos fourPointEndpointLemma
  endpointTriangleTheorem kEnd)

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point}

private theorem anchor_area_ge
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (i j k : Fin 10) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hs : 0 ≤ sarea (sixConfig a h b c e f X i) (sixConfig a h b c e f X j)
      (sixConfig a h b c e f X k)) :
    93 / 1000 ≤ sarea (sixConfig a h b c e f X i) (sixConfig a h b c e f X j)
      (sixConfig a h b c e f X k) := by
  have hu := two_le_abs (area_of_le_min hmin i j k hij hjk hik)
  rw [abs_of_nonneg hs] at hu
  linarith only [hu]

/-- The lower anchor ears give lower bounds for `a,b` and the upper ears give upper
bounds for `e,f`. -/
theorem exterior_anchor_bounds (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X)) :
    93 / 1000 ≤ a ∧ 93 / 1000 ≤ b ∧ e ≤ 1 - 93 / 1000 ∧ f ≤ 1 - 93 / 1000 := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, hae, heh, hbf, hfc⟩ := hA
  have he := ha.trans_le hae
  have hf := hb.trans_le hbf
  have he1 := heh.trans_lt hh
  have hf1 := hfc.trans_lt hc
  have hABC : 93 / 1000 ≤ sarea (0, a) (b, 0) (c, 0) :=
    anchor_area_ge hmin 0 2 3 (by decide) (by decide) (by decide) (by
      change 0 ≤ sarea (0, a) (b, 0) (c, 0)
      unfold sarea
      nlinarith only [mul_pos ha (sub_pos.mpr hbc)])
  have hABH : 93 / 1000 ≤ sarea (0, a) (b, 0) (0, h) :=
    anchor_area_ge hmin 0 2 1 (by decide) (by decide) (by decide) (by
      change 0 ≤ sarea (0, a) (b, 0) (0, h)
      unfold sarea
      nlinarith only [mul_pos hb (sub_pos.mpr hah)])
  have hCEF : 93 / 1000 ≤ sarea (c, 0) (1, e) (f, 1) :=
    anchor_area_ge hmin 3 4 5 (by decide) (by decide) (by decide) (by
      change 0 ≤ sarea (c, 0) (1, e) (f, 1)
      unfold sarea
      nlinarith only [mul_nonneg he.le (sub_nonneg.mpr hfc), hc])
  have hEFH : 93 / 1000 ≤ sarea (1, e) (f, 1) (0, h) :=
    anchor_area_ge hmin 4 5 1 (by decide) (by decide) (by decide) (by
      change 0 ≤ sarea (1, e) (f, 1) (0, h)
      unfold sarea
      nlinarith only [mul_nonneg hf.le (sub_nonneg.mpr heh), hh])
  unfold sarea at hABC hABH hCEF hEFH
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith only [hABC, mul_pos ha (show 0 < 1 - c + b by linarith)]
  · nlinarith only [hABH, mul_pos hb (show 0 < 1 - h + a by linarith)]
  · nlinarith only [hEFH, mul_nonneg (sub_nonneg.mpr hf1.le) (sub_nonneg.mpr heh)]
  · nlinarith only [hCEF, mul_nonneg (sub_nonneg.mpr he1.le) (sub_nonneg.mpr hfc)]

/-- The top exterior cap cannot contain all four free points. -/
theorem not_all_top (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hT : ∀ i, InCell a h b c e f (X i) .top) : False := by
  obtain ⟨ha, hb, _, _⟩ := exterior_anchor_bounds hA hmin
  obtain ⟨_, _, hh, _, _, hc, hae, heh, hbf, hfc⟩ := hA
  have he1 := heh.trans_lt hh
  have hf1 := hfc.trans_lt hc
  have hdet : sarea (f, 1) (1, e) (1, 1) = (1 - e) * (1 - f) := by unfold sarea; ring
  have hd : 0 < sarea (f, 1) (1, e) (1, 1) := by
    rw [hdet]
    exact mul_pos (sub_pos.mpr he1) (sub_pos.mpr hf1)
  have hu : sarea (f, 1) (1, e) (1, 1) ≤ (1 - 93 / 1000) ^ 2 := by
    rw [hdet, pow_two]
    exact mul_le_mul (sub_le_sub_left (ha.trans hae) _) (sub_le_sub_left (hb.trans hbf) _)
      (sub_nonneg.mpr hf1.le) (by norm_num)
  have hm : 93 / 2000 ≤ minTriangleArea ![(f, 1), (1, e), X 0, X 1, X 2, X 3] :=
    min_selected (m := 2) (n := 4) (by decide) hmin ![5, 4] id
      (by decide) (by decide) Function.injective_id _ (by intro i; fin_cases i <;> rfl)
  exact endpoint_six_small hd hu
    (mem_convexHull_of_inTriangle (hT 0 : InTriangle (X 0) (f, 1) (1, e) (1, 1)))
    (mem_convexHull_of_inTriangle (hT 1 : InTriangle (X 1) (f, 1) (1, e) (1, 1)))
    (mem_convexHull_of_inTriangle (hT 2 : InTriangle (X 2) (f, 1) (1, e) (1, 1)))
    (mem_convexHull_of_inTriangle (hT 3 : InTriangle (X 3) (f, 1) (1, e) (1, 1))) hm

private theorem left_container {Y : Point}
    (hA : NAnchors a h b c e f) (hY : InCell a h b c e f Y .left) :
    Y ∈ convexHull ℝ ({(0, a), (f, 1), (0, 1)} : Set Point) := by
  obtain ⟨_, hah, hh, hb, _, _, _, _, hbf, _⟩ := hA
  have hf := hb.trans_le hbf
  have hd : 0 < sarea (0, a) (f, 1) (0, 1) := by
    unfold sarea
    nlinarith only [mul_pos hf (sub_pos.mpr (hah.trans hh))]
  have hH : (0, h) ∈ convexHull ℝ ({(0, a), (f, 1), (0, 1)} : Set Point) :=
    mem_convexHull_of_sarea hd
      (by unfold sarea; nlinarith only [mul_pos hf (sub_pos.mpr hh)])
      (by simp [sarea])
      (by unfold sarea; nlinarith only [mul_pos hf (sub_pos.mpr hah)])
  have hs : ({(0, h), (f, 1), (0, 1)} : Set Point) ⊆
      convexHull ℝ ({(0, a), (f, 1), (0, 1)} : Set Point) := by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact hH
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)
  exact convexHull_min hs (convex_convexHull ℝ _)
    (mem_convexHull_of_inTriangle (hY : InTriangle Y (0, h) (f, 1) (0, 1)))

/-- Three free points in the left cap, together with `A,H,F`, would violate the
six-point endpoint bound in the larger virtual triangle. -/
theorem not_three_left (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : InCell a h b c e f (X i) .left) (hj : InCell a h b c e f (X j) .left)
    (hk : InCell a h b c e f (X k) .left) : False := by
  obtain ⟨ha, _, _, hf1⟩ := exterior_anchor_bounds hA hmin
  have hA' := hA
  obtain ⟨_, hah, hh, hb, _, _, _, _, hbf, _⟩ := hA
  have hf := hb.trans_le hbf
  have hd : 0 < sarea (0, a) (f, 1) (0, 1) := by
    unfold sarea
    nlinarith only [mul_pos hf (sub_pos.mpr (hah.trans hh))]
  have hu : sarea (0, a) (f, 1) (0, 1) ≤ (1 - 93 / 1000) ^ 2 := by
    rw [show sarea (0, a) (f, 1) (0, 1) = f * (1 - a) by unfold sarea; ring, pow_two]
    exact mul_le_mul hf1 (sub_le_sub_left ha _) (sub_nonneg.mpr (hah.trans hh).le) (by norm_num)
  have hH : (0, h) ∈ convexHull ℝ ({(0, a), (f, 1), (0, 1)} : Set Point) :=
    mem_convexHull_of_sarea hd
      (by unfold sarea; nlinarith only [mul_pos hf (sub_pos.mpr hh)])
      (by simp [sarea])
      (by unfold sarea; nlinarith only [mul_pos hf (sub_pos.mpr hah)])
  have hinj : Function.Injective ![i, j, k] := by
    rw [← List.nodup_ofFn]
    simp [List.ofFn_succ, hij, hik, hjk]
  have hm : 93 / 2000 ≤ minTriangleArea ![(0, a), (f, 1), (0, h), X i, X j, X k] :=
    min_selected (m := 3) (n := 3) (by decide) hmin ![0, 5, 1] ![i, j, k]
      (by decide) (by decide) hinj _ (by
        rw [Fin.forall_fin_add]
        constructor
        · intro l
          rw [Fin.append_left]
          fin_cases l <;> rfl
        · intro l
          rw [Fin.append_right, Function.comp_apply, sixConfig_freeIndex]
          fin_cases l <;> rfl)
  exact endpoint_six_small hd hu hH
    (left_container hA' hi) (left_container hA' hj) (left_container hA' hk) hm

/-- The right cap also has at most two free points. -/
theorem not_three_right (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : InCell a h b c e f (X i) .right) (hj : InCell a h b c e f (X j) .right)
    (hk : InCell a h b c e f (X k) .right) : False := by
  have hm : 93 / 2000 ≤ minTriangleArea (sixConfig b c a h f e (transpose ∘ X)) := by
    rw [minTriangleArea_transpose]
    exact hmin
  exact not_three_left (anchors_transpose hA) hm hij hik hjk
    (inCell_transpose hi) (inCell_transpose hj) (inCell_transpose hk)

/-- Two points in the left cap require three times the doubled minimum area. -/
theorem left_pair_area (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j : Fin 4} (hij : i ≠ j)
    (hi : InCell a h b c e f (X i) .left) (hj : InCell a h b c e f (X j) .left) :
    3 * (93 / 1000) ≤ f * (1 - h) := by
  obtain ⟨_, _, hh, hb, _, _, _, _, hbf, _⟩ := hA
  have hd : 0 < sarea (0, h) (f, 1) (0, 1) := by
    unfold sarea
    nlinarith only [mul_pos (hb.trans_le hbf) (sub_pos.mpr hh)]
  have hinj : Function.Injective ![i, j] := by
    rw [← List.nodup_ofFn]
    simp [List.ofFn_succ, hij]
  have hm : 93 / 2000 ≤ minTriangleArea ![(0, h), (f, 1), X i, X j] :=
    min_selected (m := 2) (n := 2) (by decide) hmin ![1, 5] ![i, j]
      (by decide) (by decide) hinj _ (by
        rw [Fin.forall_fin_add]
        constructor
        · intro l
          rw [Fin.append_left]
          fin_cases l <;> rfl
        · intro l
          rw [Fin.append_right, Function.comp_apply, sixConfig_freeIndex]
          fin_cases l <;> rfl)
  have hu := (fourPoint_pos hd
    (mem_convexHull_of_inTriangle (hi : InTriangle (X i) (0, h) (f, 1) (0, 1)))
    (mem_convexHull_of_inTriangle (hj : InTriangle (X j) (0, h) (f, 1) (0, 1)))).1
  rw [triangleArea_eq, abs_of_pos hd] at hu
  unfold sarea at hu
  nlinarith only [hm, hu]

/-- Two free points in each side cap would require incompatible cap areas. -/
theorem not_two_in_each_side (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l)
    (hi : InCell a h b c e f (X i) .right) (hj : InCell a h b c e f (X j) .right)
    (hk : InCell a h b c e f (X k) .left) (hl : InCell a h b c e f (X l) .left) : False := by
  have hm : 93 / 2000 ≤ minTriangleArea (sixConfig b c a h f e (transpose ∘ X)) := by
    rw [minTriangleArea_transpose]
    exact hmin
  have hR := left_pair_area (anchors_transpose hA) hm hij (inCell_transpose hi) (inCell_transpose hj)
  have hL := left_pair_area hA hmin hkl hk hl
  obtain ⟨ha, _, _, hb, _, _, hae, heh, hbf, hfc⟩ := hA
  have hR' := hR.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hfc _) (ha.trans_le hae).le)
  have hL' := hL.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left heh _) (hb.trans_le hbf).le)
  rcases le_total e f with hle | hle
  · have hkey := hR'.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hle _) (ha.trans_le hae).le)
    nlinarith only [hkey, sq_nonneg (e - 1 / 2)]
  · have hkey := hL'.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hle _) (hb.trans_le hbf).le)
    nlinarith only [hkey, sq_nonneg (f - 1 / 2)]

private theorem nonpos_in_triangle {U V A B C Y : Point}
    (hY : Y ∈ convexHull ℝ ({A, B, C} : Set Point))
    (hA : sarea U V A ≤ 0) (hB : sarea U V B ≤ 0) (hC : sarea U V C ≤ 0) :
    sarea U V Y ≤ 0 := by
  obtain ⟨r, t, u, hr, ht, hu, hsum, rfl⟩ := exists_bary_of_mem_convexHull hY
  change sarea U V (r • A + t • B + u • C) ≤ 0
  have haff : sarea U V (r • A + t • B + u • C) =
      r * sarea U V A + t * sarea U V B + u * sarea U V C := by
    simp only [sarea, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination
      ((V.1 - U.1) * U.2 - (V.2 - U.2) * U.1) * hsum
  rw [haff]
  exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hr hA)
    (mul_nonpos_of_nonneg_of_nonpos ht hB)) (mul_nonpos_of_nonneg_of_nonpos hu hC)

private theorem not_triangularHull_of_quad {A B C D : Point}
    (hABC : 0 < sarea A B C) (hBCD : 0 < sarea B C D)
    (hADB : sarea A D B < 0) (hADC : sarea A D C < 0) :
    ¬ Nine.TypeII.TriangularHull ![A, D, B, C] := by
  have sep : ∀ m : Fin 4, ∃ U V : Point, 0 < sarea U V (![A, D, B, C] m) ∧
      ∀ i : Fin 4, i ≠ m → sarea U V (![A, D, B, C] i) ≤ 0 := by
    intro m
    fin_cases m
    · refine ⟨B, D, ?_, fun i hi => ?_⟩
      · change 0 < sarea B D A
        unfold sarea at *
        nlinarith only [hADB]
      · fin_cases i <;> simp [sarea_self₁₃, sarea_self₂₃] at hi ⊢
        unfold sarea at *
        nlinarith only [hBCD]
    · refine ⟨A, C, ?_, fun i hi => ?_⟩
      · change 0 < sarea A C D
        unfold sarea at *
        nlinarith only [hADC]
      · fin_cases i <;> simp [sarea_self₁₃, sarea_self₂₃] at hi ⊢
        unfold sarea at *
        nlinarith only [hABC]
    · refine ⟨C, A, ?_, fun i hi => ?_⟩
      · change 0 < sarea C A B
        unfold sarea at *
        nlinarith only [hABC]
      · fin_cases i <;> simp [sarea_self₁₃, sarea_self₂₃] at hi ⊢
        unfold sarea at *
        nlinarith only [hADC]
    · refine ⟨D, B, ?_, fun i hi => ?_⟩
      · change 0 < sarea D B C
        unfold sarea at *
        nlinarith only [hBCD]
      · fin_cases i <;> simp [sarea_self₁₃, sarea_self₂₃] at hi ⊢
        unfold sarea at *
        nlinarith only [hADB]
  have hex : ∀ i j k : Fin 4, ∃ m : Fin 4, m ≠ i ∧ m ≠ j ∧ m ≠ k := by decide
  rintro ⟨i, j, k, hall⟩
  obtain ⟨m, hmi, hmj, hmk⟩ := hex i j k
  obtain ⟨U, V, hpos, hle⟩ := sep m
  exact (not_lt_of_ge
    (nonpos_in_triangle (hall m) (hle i hmi.symm) (hle j hmj.symm) (hle k hmk.symm))) hpos

/-- The four actual points in the right endpoint support triangle require doubled area `4s`. -/
theorem one_right_area_closed (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i : Fin 4} (hY : X i ∈ unitSquare)
    (hi : sarea (c, 0) (1, e) (X i) < 0) :
    4 * (93 / 1000) ≤ e * (1 - b) := by
  have hspan := (free_span_clearance_closed hA hmin i hY).2
  obtain ⟨ha, _, _, hb, hbc, hc, hae, _, _, _⟩ := hA
  let Y := X i
  have he := ha.trans_le hae
  have hb1 := hbc.trans hc
  have hCEneg : sarea (c, 0) (1, e) Y < 0 := hi
  have hxy : (1 - c) * Y.2 < e * (Y.1 - c) := by simpa [sarea] using hCEneg
  have hy : Y.2 < e := by
    have hq := hxy.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right hY.2.1 c) he.le)
    exact lt_of_mul_lt_mul_left (by simpa [mul_comm e (1 - c)] using hq) (by linarith only [hc])
  have hEBY : 0 < sarea (1, e) (b, 0) Y := by
    unfold sarea
    nlinarith only [hxy, mul_pos (sub_pos.mpr hbc) (sub_pos.mpr hy)]
  have hy0 : 0 < Y.2 :=
    pos_of_mul_pos_right ((by norm_num : (0 : ℝ) < 93 / 1000).trans_le
      hspan) (sub_nonneg.mpr hbc.le)
  have hBCY : 0 < sarea (b, 0) (c, 0) Y := by
    unfold sarea
    nlinarith only [mul_pos (sub_pos.mpr hbc) hy0]
  have hDBX : sarea (b, 0) (1, e) (c, 0) < 0 := by
    unfold sarea
    nlinarith only [mul_pos he (sub_pos.mpr hbc)]
  have hCYE : 0 < sarea (c, 0) Y (1, e) := by
    rw [sarea_swap₂₃]
    exact neg_pos.mpr hCEneg
  have hBEY : sarea (b, 0) (1, e) Y < 0 := by
    rw [sarea_swap₁₂]
    exact neg_neg_of_pos hEBY
  have ht := not_triangularHull_of_quad hBCY hCYE hDBX hBEY
  have hm : 93 / 2000 ≤ minTriangleArea ![(b, 0), (1, e), (c, 0), Y] :=
    min_selected (m := 3) (n := 1) (by decide) hmin ![2, 4, 3] ![i]
      (by decide) (by decide) (Function.injective_of_subsingleton _) _ (by
        rw [Fin.forall_fin_add]
        constructor
        · intro j
          rw [Fin.append_left]
          fin_cases j <;> rfl
        · intro j
          rw [Fin.append_right, Function.comp_apply, sixConfig_freeIndex]
          fin_cases j
          rfl)
  have hd : 0 < sarea (b, 0) (1, 0) (1, e) := by
    unfold sarea
    nlinarith only [mul_pos (sub_pos.mpr hb1) he]
  have hC : (c, 0) ∈ convexHull ℝ ({(b, 0), (1, 0), (1, e)} : Set Point) :=
    mem_convexHull_of_sarea hd
      (by unfold sarea; nlinarith only [mul_pos he (sub_pos.mpr hc)])
      (by unfold sarea; nlinarith only [mul_pos he (sub_pos.mpr hbc)])
      (by simp [sarea])
  have hK : Y ∈ convexHull ℝ ({(b, 0), (1, 0), (1, e)} : Set Point) :=
    mem_convexHull_of_sarea hd
      (by unfold sarea; nlinarith only [mul_nonneg he.le (sub_nonneg.mpr hY.2.1)])
      hEBY.le (by unfold sarea; nlinarith only [mul_pos (sub_pos.mpr hb1) hy0])
  have hs : ({(b, 0), (1, 0), (1, e)} : Set Point) = {(b, 0), (1, e), (1, 0)} := by
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hs] at hC hK
  have hu := (fourPointEndpointLemma (b, 0) (1, e) (1, 0) (c, 0) Y
    hC hK).2 ht
  rw [triangleArea_swap₂₃, triangleArea_eq, abs_of_pos hd] at hu
  unfold sarea at hu
  nlinarith only [hm, hu]

private theorem one_right_area (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i : Fin 4} (hY : InOpenSquare (X i)) (hi : InCell a h b c e f (X i) .right) :
    4 * (93 / 1000) ≤ e * (1 - b) :=
  one_right_area_closed hA hmin ⟨hY.1.le, hY.2.1.le, hY.2.2.1.le, hY.2.2.2.le⟩ (by
    rw [sarea_swap₁₂]
    exact neg_lt_zero.mpr hi.1)

private theorem top_triple_area (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : InCell a h b c e f (X i) .top) (hj : InCell a h b c e f (X j) .top)
    (hk : InCell a h b c e f (X k) .top) : (29 / 5) * (93 / 1000) ≤ (1 - e) * (1 - f) := by
  obtain ⟨_, _, hh, _, _, hc, _, heh, _, hfc⟩ := hA
  have hd : 0 < sarea (f, 1) (1, e) (1, 1) := by
    unfold sarea
    nlinarith only [mul_pos (sub_pos.mpr (heh.trans_lt hh)) (sub_pos.mpr (hfc.trans_lt hc))]
  have hinj : Function.Injective ![i, j, k] := by
    rw [← List.nodup_ofFn]
    simp [List.ofFn_succ, hij, hik, hjk]
  have hm : 93 / 2000 ≤ minTriangleArea ![(f, 1), (1, e), X i, X j, X k] :=
    min_selected (m := 2) (n := 3) (by decide) hmin ![5, 4] ![i, j, k]
      (by decide) (by decide) hinj _ (by
        rw [Fin.forall_fin_add]
        constructor
        · intro l
          rw [Fin.append_left]
          fin_cases l <;> rfl
        · intro l
          rw [Fin.append_right, Function.comp_apply, sixConfig_freeIndex]
          fin_cases l <;> rfl)
  have hu := endpointTriangleTheorem (f, 1) (1, e) (1, 1) (X i) (X j) (X k)
    (mem_convexHull_of_inTriangle (hi : InTriangle (X i) (f, 1) (1, e) (1, 1)))
    (mem_convexHull_of_inTriangle (hj : InTriangle (X j) (f, 1) (1, e) (1, 1)))
    (mem_convexHull_of_inTriangle (hk : InTriangle (X k) (f, 1) (1, e) (1, 1)))
  have hroot : (41 / 29 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hkey : kEnd ≤ (5 / 29 : ℝ) := by unfold kEnd; linarith only [hroot]
  have hq := hm.trans (hu.trans (mul_le_mul_of_nonneg_right hkey (triangleArea_nonneg _ _ _)))
  rw [triangleArea_eq, abs_of_pos hd] at hq
  unfold sarea at hq
  nlinarith only [hq]

/-- Three free points in the top cap rule out a free point in the right cap. -/
theorem not_three_top_and_right (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : InCell a h b c e f (X i) .top) (hj : InCell a h b c e f (X j) .top)
    (hk : InCell a h b c e f (X k) .top) (hY : InOpenSquare (X l))
    (hl : InCell a h b c e f (X l) .right) : False := by
  have ht := top_triple_area hA hmin hij hik hjk hi hj hk
  have hr := one_right_area hA hmin hY hl
  obtain ⟨_, hb, _, _⟩ := exterior_anchor_bounds hA hmin
  obtain ⟨_, _, hh, _, _, _, _, heh, hbf, _⟩ := hA
  nlinarith only [ht, hr, hb, mul_nonneg (sub_nonneg.mpr hbf) (sub_nonneg.mpr (heh.trans_lt hh).le)]

/-- Three free points in the top cap rule out a free point in the left cap. -/
theorem not_three_top_and_left (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : InCell a h b c e f (X i) .top) (hj : InCell a h b c e f (X j) .top)
    (hk : InCell a h b c e f (X k) .top) (hY : InOpenSquare (X l))
    (hl : InCell a h b c e f (X l) .left) : False := by
  have hm : 93 / 2000 ≤ minTriangleArea (sixConfig b c a h f e (transpose ∘ X)) := by
    rw [minTriangleArea_transpose]
    exact hmin
  have hsq : InOpenSquare ((transpose ∘ X) l) := ⟨hY.2.2.1, hY.2.2.2, hY.1, hY.2.1⟩
  exact not_three_top_and_right (anchors_transpose hA) hm hij hik hjk
    (inCell_transpose hi) (inCell_transpose hj) (inCell_transpose hk) hsq
    (inCell_transpose hl)

end

end Heilbronn.Ten.SixBoundary
