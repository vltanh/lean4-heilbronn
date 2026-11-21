module

public import Heilbronn.Ten.SixBoundary.Catalogue

/-!
# Two points in a side cap

The line through the right contact and the outer cap point meets the
bottom side beyond the other bottom contacts. The resulting support
triangle has its fifth point in cell I of the anchored half-square.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary

open Normalization
open Nine.SixBoundary (transpose)
open Nine.TypeII (IsSupportTriangle exists_affineMap_hsNormal hsConfig hsA hsH hsE hsF
  InCellI hsNormal_five_cells inCellI_bound Ktwo Ktwo_pos fourPointEndpointLemma)

/-- A competitive point on the positive side of the first support chord lies
in support cell I, which gives the two strict containments and the area cost. -/
theorem support_cellI {U V W H F Y : Point}
    (hS : IsSupportTriangle U V W H F Y) (harea : sarea U V W ≤ 1)
    (hmin : 93 / 2000 ≤ minTriangleArea ![U, V, H, F, Y])
    (hleft : 0 < sarea U F Y) :
    InTriangle Y U F H ∧ InTriangle Y U V H ∧
      (4 + 2 * Real.sqrt 3) * (93 / 1000) ≤ sarea U V W := by
  obtain ⟨m₁, m₂, m₃, m₄, e₁, e₂, h₀, f₀, hdet, hU, hV, -, hH, hF, hN⟩ :=
    exists_affineMap_hsNormal hS
  let φ := affineMap m₁ m₂ m₃ m₄ e₁ e₂
  let d := m₁ * m₄ - m₂ * m₃
  have hd : 0 < d := by
    change 0 < m₁ * m₄ - m₂ * m₃
    rw [hdet]
    exact div_pos one_pos hS.1
  have hs : 0 < (93 / 1000 : ℝ) * d := mul_pos (by norm_num) hd
  have hd1 : 1 ≤ d := by
    change 1 ≤ m₁ * m₄ - m₂ * m₃
    rw [hdet, le_div_iff₀ hS.1, one_mul]
    exact harea
  have heq : hsConfig h₀ f₀ (φ Y) = φ ∘ ![U, V, H, F, Y] := by
    funext i
    fin_cases i
    · exact hU.symm
    · exact hV.symm
    · exact hH.symm
    · exact hF.symm
    · rfl
  have hm : (93 / 1000) * d / 2 ≤ minTriangleArea (hsConfig h₀ f₀ (φ Y)) := by
    rw [heq]
    change (93 / 1000) * d / 2 ≤
      minTriangleArea (affineMap m₁ m₂ m₃ m₄ e₁ e₂ ∘ ![U, V, H, F, Y])
    rw [minTriangleArea_affineMap]
    change (93 / 1000) * d / 2 ≤ |d| * minTriangleArea ![U, V, H, F, Y]
    rw [abs_of_pos hd]
    nlinarith only [mul_le_mul_of_nonneg_left hmin hd.le]
  have ht : (93 / 2000) ≤ minTriangleArea (hsConfig h₀ f₀ (φ Y)) := by
    nlinarith only [hm, hd1]
  have hmap (A B C : Point) : sarea (φ A) (φ B) (φ C) = d * sarea A B C :=
    sarea_affineMap _ _ _ _ _ _ _ _ _
  have hline : 0 < sarea hsA (hsF f₀) (φ Y) := by
    rw [← hU, ← hF]
    exact (hmap U F Y).symm ▸ mul_pos hd hleft
  have hc : InCellI hsA hsE (hsH h₀) (hsF f₀) (φ Y) := by
    have hh := Endpoint.three_cells_cover hN.1 hN.2.1 hN.2.2.1 hN.2.2.2.1 hN.2.2.2.2 ht
    rcases hh with hI | hII | hIII
    · exact hI
    · exact ((not_lt_of_ge hline.le) hII.1).elim
    · exact ((not_lt_of_ge hline.le) hIII.1).elim
  obtain ⟨⟨ha₁, ha₂, ha₃⟩, ⟨hb₁, hb₂, hb₃⟩⟩ := (hsNormal_five_cells hN hs hm).2.1 hc
  have back {A B C : Point} (hp : 0 < sarea (φ A) (φ B) (φ C)) :
      0 < sarea A B C := by
    rw [hmap] at hp
    exact pos_of_mul_pos_right hp hd.le
  rw [← hU, ← hF] at ha₁
  rw [← hF, ← hH] at ha₂
  rw [← hH, ← hU] at ha₃
  rw [← hU, ← hV] at hb₁
  rw [← hV, ← hH] at hb₂
  rw [← hH, ← hU] at hb₃
  refine ⟨⟨back ha₁, back ha₂, back ha₃⟩, ⟨back hb₁, back hb₂, back hb₃⟩, ?_⟩
  have hk := (inCellI_bound hN hs hm hc).2
  change (93 / 1000) * (m₁ * m₄ - m₂ * m₃) ≤ 1 / Ktwo at hk
  rw [hdet, le_div_iff₀ Ktwo_pos] at hk
  unfold Ktwo at hk
  rw [show (93 / 1000 : ℝ) * (1 / sarea U V W) * (4 + 2 * Real.sqrt 3) =
    ((4 + 2 * Real.sqrt 3) * (93 / 1000)) / sarea U V W by ring, div_le_one hS.1] at hk
  exact hk

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point}

/-- The right cap is also outside the longer chord BE. -/
theorem right_cap_coordinates_closed {Y : Point} (hA : NAnchors a h b c e f)
    (hY : Y ∈ unitSquare) (hr : sarea (c,0) (1,e) Y < 0) :
    sarea (c, 0) (1, e) Y < 0 ∧ Y.2 < e ∧ sarea (b, 0) (1, e) Y < 0 := by
  obtain ⟨ha, _, _, _, hbc, hc, hae, _, _, _⟩ := hA
  have he := ha.trans_le hae
  have hce : sarea (c, 0) (1, e) Y < 0 := hr
  have hxy : (1 - c) * Y.2 < e * (Y.1 - c) := by simpa [sarea] using hce
  have hy : Y.2 < e := by
    have hq := hxy.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right hY.2.1 c) he.le)
    exact lt_of_mul_lt_mul_left (by simpa only [mul_comm e (1 - c)] using hq) (by linarith only [hc])
  refine ⟨hce, hy, ?_⟩
  unfold sarea
  nlinarith only [hxy, mul_pos (sub_pos.mpr hbc) (sub_pos.mpr hy)]

private theorem right_support {Y Z : Point} (hA : NAnchors a h b c e f)
    (hY : Y ∈ unitSquare) (hZ : Z ∈ unitSquare) (hy0 : 0 < Y.2) (hz0 : 0 < Z.2)
    (hy : sarea (c,0) (1,e) Y < 0) (hz : sarea (c,0) (1,e) Z < 0)
    (hdir : sarea (1, e) Y Z < 0) :
    ∃ p : ℝ, IsSupportTriangle (1, e) (b, 0) (p, 0) Y (c, 0) Z ∧ b < p ∧ p ≤ 1 := by
  have ⟨hCE, hyE, _⟩ := right_cap_coordinates_closed hA hY hy
  have ⟨_, _, hBE⟩ := right_cap_coordinates_closed hA hZ hz
  obtain ⟨ha, _, _, _, hbc, _, hae, _, _, _⟩ := hA
  have he := ha.trans_le hae
  have hey := sub_pos.mpr hyE
  let p := 1 - e * (1 - Y.1) / (e - Y.2)
  have hpc : c < p := by
    change c < 1 - e * (1 - Y.1) / (e - Y.2)
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hey]
    unfold sarea at hCE
    nlinarith only [hCE]
  have hp1 : p ≤ 1 := sub_le_self _ (div_nonneg (mul_nonneg he.le (sub_nonneg.mpr hY.2.1)) hey.le)
  have hpb := hbc.trans hpc
  have hd : 0 < sarea (1, e) (b, 0) (p, 0) := by
    unfold sarea
    nlinarith only [mul_pos he (sub_pos.mpr hpb)]
  refine ⟨p, ⟨hd, ?_, ?_, ?_⟩, hpb, hp1⟩
  · refine ⟨Y.2 / e, (e - Y.2) / e, div_pos hy0 he, div_pos hey he,
      by field_simp; ring, ?_⟩
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, p]
      field_simp
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      ring
  · refine ⟨(p - c) / (p - b), (c - b) / (p - b), div_pos (sub_pos.mpr hpc) (sub_pos.mpr hpb),
      div_pos (sub_pos.mpr hbc) (sub_pos.mpr hpb), by field_simp; ring, ?_⟩
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp
      ring
    · simp
  · have hPEZ : sarea (p, 0) (1, e) Z * (e - Y.2) = -sarea (1, e) Y Z * e := by
      simp only [sarea, p]
      field_simp
      ring
    refine mem_convexHull_of_sarea hd ?_ ?_ ?_
    · unfold sarea
      nlinarith only [mul_pos (sub_pos.mpr hpb) hz0]
    · have hq : 0 < sarea (p, 0) (1, e) Z * (e - Y.2) := by
        rw [hPEZ]
        exact mul_pos (neg_pos.mpr hdir) he
      exact (pos_of_mul_pos_left hq hey.le).le
    · rw [sarea_swap₁₂]
      linarith only [hBE]

private theorem signed_area_ge {n : ℕ} {P : Fin n → Point}
    (hmin : 93 / 2000 ≤ minTriangleArea P)
    (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hpos : 0 < sarea (P i) (P j) (P k)) :
    93 / 1000 ≤ sarea (P i) (P j) (P k) := by
  have hs := two_le_abs (area_of_le_min hmin i j k hij hjk hik)
  rw [abs_of_pos hpos] at hs
  linarith only [hs]

private theorem right_pair_ordered (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j : Fin 4} (hij : i ≠ j) (hX : X i ∈ unitSquare) (hY : X j ∈ unitSquare)
    (hi : sarea (c,0) (1,e) (X i) < 0) (hj : sarea (c,0) (1,e) (X j) < 0)
    (hdir : sarea (1, e) (X i) (X j) < 0) :
    InTriangle (X j) (1, e) (c, 0) (X i) ∧
      InTriangle (X j) (1, e) (b, 0) (X i) ∧
      3 * (93 / 1000) ≤ sarea (1, e) (c, 0) (X i) ∧
      (4 + 2 * Real.sqrt 3) * (93 / 1000) ≤ e * (1 - b) ∧
      (93 / 1000) * (1 + 2 * c - 3 * b) ≤ e * (c - b) * (1 - c) := by
  have ⟨ha, _, hh, hb, hbc, hc, hae, heh, _, _⟩ := hA
  have ypos (k : Fin 4) (hk : X k ∈ unitSquare) : 0 < (X k).2 :=
    pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 93/1000).trans_le
      (free_span_clearance_closed hA hmin k hk).2) (sub_nonneg.mpr hbc.le)
  obtain ⟨p, hp, hpb, hp1⟩ := right_support hA hX hY (ypos i hX) (ypos j hY) hi hj hdir
  have he := ha.trans_le hae
  have he1 := heh.trans_lt hh
  have hS : sarea (1, e) (b, 0) (p, 0) = e * (p - b) := by unfold sarea; ring
  have hu : sarea (1, e) (b, 0) (p, 0) ≤ e * (1 - b) := by
    rw [hS]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hp1 b) he.le
  have hu1 : sarea (1, e) (b, 0) (p, 0) ≤ 1 :=
    hu.trans (by nlinarith only [he1, mul_nonneg he.le hb.le])
  have hleft : 0 < sarea (1, e) (c, 0) (X j) := by
    rw [sarea_swap₁₂]
    exact neg_pos.mpr hj
  have hinj : Function.Injective ![i, j] := by
    rw [← List.nodup_ofFn]
    simp [List.ofFn_succ, hij]
  have hm₀ : 93 / 2000 ≤ minTriangleArea ![(1, e), (b, 0), (c, 0), X i, X j] :=
    min_selected (m := 3) (n := 2) (by decide) hmin ![4, 2, 3] ![i, j]
      (by decide) (by decide) hinj _ (by
        rw [Fin.forall_fin_add]
        constructor
        · intro l
          rw [Fin.append_left]
          fin_cases l <;> rfl
        · intro l
          rw [Fin.append_right, Function.comp_apply, sixConfig_freeIndex]
          fin_cases l <;> rfl)
  let Q : Fin 5 → Point := ![(1, e), (b, 0), X i, (c, 0), X j]
  have hrel : Q = ![(1, e), (b, 0), (c, 0), X i, X j] ∘ Equiv.swap (2 : Fin 5) 3 := by
    funext l
    fin_cases l <;> rfl
  have hm : 93 / 2000 ≤ minTriangleArea Q := by
    rw [hrel, minTriangleArea_comp_perm]
    exact hm₀
  obtain ⟨hC, hB, hcost⟩ := support_cellI hp hu1 hm hleft
  have h₁ := signed_area_ge hm 0 3 4 (by decide) (by decide) (by decide) hC.1
  have h₂ := signed_area_ge hm 3 2 4 (by decide) (by decide) (by decide) hC.2.1
  have h₃ := signed_area_ge hm 2 0 4 (by decide) (by decide) (by decide) hC.2.2
  change 93 / 1000 ≤ sarea (1, e) (c, 0) (X j) at h₁
  change 93 / 1000 ≤ sarea (c, 0) (X i) (X j) at h₂
  change 93 / 1000 ≤ sarea (X i) (1, e) (X j) at h₃
  have hcap : 3 * (93 / 1000) ≤ sarea (1, e) (c, 0) (X i) := by
    have hs := sarea_add_sarea_add_sarea (1, e) (c, 0) (X i) (X j)
    linarith only [hs, h₁, h₂, h₃]
  have hBC : 0 < sarea (b, 0) (c, 0) (X i) := by
    unfold sarea
    nlinarith only [mul_pos (sub_pos.mpr hbc) (ypos i hX)]
  have hb' := signed_area_ge hm 1 3 2 (by decide) (by decide) (by decide) hBC
  change 93 / 1000 ≤ sarea (b, 0) (c, 0) (X i) at hb'
  refine ⟨hC, hB, hcap, hcost.trans hu, ?_⟩
  unfold sarea at hcap hb'
  have hz := mul_le_mul_of_nonneg_right hcap (sub_nonneg.mpr hbc.le)
  have hz' := mul_le_mul_of_nonneg_right hb' (sub_nonneg.mpr hc.le)
  have hx := mul_le_mul_of_nonneg_left (sub_le_sub_right hX.2.1 c)
    (mul_nonneg he.le (sub_nonneg.mpr hbc.le))
  nlinarith only [hz, hz', hx]

/-- A right-cap pair is nested in an actual triangle and incurs the stronger
support-area cost. -/
theorem right_pair_closed (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j : Fin 4} (hij : i ≠ j) (hX : X i ∈ unitSquare) (hY : X j ∈ unitSquare)
    (hi : sarea (c,0) (1,e) (X i) < 0) (hj : sarea (c,0) (1,e) (X j) < 0) :
    ∃ u v : Fin 4, ((u = i ∧ v = j) ∨ (u = j ∧ v = i)) ∧
      InTriangle (X v) (1, e) (c, 0) (X u) ∧
      InTriangle (X v) (1, e) (b, 0) (X u) ∧
      3 * (93 / 1000) ≤ sarea (1, e) (c, 0) (X u) ∧
      (4 + 2 * Real.sqrt 3) * (93 / 1000) ≤ e * (1 - b) ∧
      (93 / 1000) * (1 + 2 * c - 3 * b) ≤ e * (c - b) * (1 - c) := by
  have hne := sarea_ne_zero_of_min_pos ((by norm_num : (0 : ℝ) < 93 / 2000).trans_le hmin)
    4 (freeIndex i) (freeIndex j) (freeIndex_ne_anchor i (by decide)).symm
    (freeIndex_injective.ne hij) (freeIndex_ne_anchor j (by decide)).symm
  rw [sixConfig_freeIndex, sixConfig_freeIndex] at hne
  change sarea (1, e) (X i) (X j) ≠ 0 at hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨i, j, Or.inl ⟨rfl, rfl⟩, right_pair_ordered hA hmin hij hX hY hi hj hlt⟩
  · refine ⟨j, i, Or.inr ⟨rfl, rfl⟩, right_pair_ordered hA hmin hij.symm hY hX hj hi ?_⟩
    rw [sarea_swap₂₃]
    exact neg_neg_of_pos hgt

/-- A right-cap pair is nested in an actual triangle and incurs the stronger
support-area cost. -/
theorem right_pair (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j : Fin 4} (hij : i ≠ j) (hX : InOpenSquare (X i)) (hY : InOpenSquare (X j))
    (hi : InCell a h b c e f (X i) .right) (hj : InCell a h b c e f (X j) .right) :
    ∃ u v : Fin 4, ((u = i ∧ v = j) ∨ (u = j ∧ v = i)) ∧
      InTriangle (X v) (1, e) (c, 0) (X u) ∧
      InTriangle (X v) (1, e) (b, 0) (X u) ∧
      3 * (93 / 1000) ≤ sarea (1, e) (c, 0) (X u) ∧
      (4 + 2 * Real.sqrt 3) * (93 / 1000) ≤ e * (1 - b) ∧
      (93 / 1000) * (1 + 2 * c - 3 * b) ≤ e * (c - b) * (1 - c) :=
  right_pair_closed hA hmin hij ⟨hX.1.le,hX.2.1.le,hX.2.2.1.le,hX.2.2.2.le⟩
    ⟨hY.1.le,hY.2.1.le,hY.2.2.1.le,hY.2.2.2.le⟩
    (by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr hi.1)
    (by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr hj.1)

private theorem top_pair_area (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j : Fin 4} (hij : i ≠ j)
    (hi : InCell a h b c e f (X i) .top) (hj : InCell a h b c e f (X j) .top) :
    3 * (93 / 1000) ≤ (1 - e) * (1 - f) := by
  obtain ⟨_, _, hh, _, _, hc, _, heh, _, hfc⟩ := hA
  have hd : 0 < sarea (f, 1) (1, e) (1, 1) := by
    unfold sarea
    nlinarith only [mul_pos (sub_pos.mpr (heh.trans_lt hh)) (sub_pos.mpr (hfc.trans_lt hc))]
  have hinj : Function.Injective ![i, j] := by
    rw [← List.nodup_ofFn]
    simp [List.ofFn_succ, hij]
  have hm : 93 / 2000 ≤ minTriangleArea ![(f, 1), (1, e), X i, X j] :=
    min_selected (m := 2) (n := 2) (by decide) hmin ![5, 4] ![i, j]
      (by decide) (by decide) hinj _ (by
        rw [Fin.forall_fin_add]
        constructor
        · intro l
          rw [Fin.append_left]
          fin_cases l <;> rfl
        · intro l
          rw [Fin.append_right, Function.comp_apply, sixConfig_freeIndex]
          fin_cases l <;> rfl)
  have hu := (fourPointEndpointLemma (f, 1) (1, e) (1, 1) (X i) (X j)
    (mem_convexHull_of_inTriangle (hi : InTriangle (X i) (f, 1) (1, e) (1, 1)))
    (mem_convexHull_of_inTriangle (hj : InTriangle (X j) (f, 1) (1, e) (1, 1)))).1
  rw [triangleArea_eq, abs_of_pos hd] at hu
  unfold sarea at hu
  nlinarith only [hm, hu]

/-- The support cost of a right pair excludes a simultaneous top pair. -/
theorem not_two_right_two_top (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l)
    (hX : InOpenSquare (X i)) (hY : InOpenSquare (X j))
    (hi : InCell a h b c e f (X i) .right) (hj : InCell a h b c e f (X j) .right)
    (hk : InCell a h b c e f (X k) .top) (hl : InCell a h b c e f (X l) .top) : False := by
  obtain ⟨_, _, _, _, _, _, hr, _⟩ := right_pair hA hmin hij hX hY hi hj
  have ht := top_pair_area hA hmin hkl hk hl
  have hb := (exterior_anchor_bounds hA hmin).2.1
  obtain ⟨_, _, hh, _, _, _, _, heh, hbf, _⟩ := hA
  have hroot : (69 / 40 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  nlinarith only [hr, ht, hb, hroot,
    mul_nonneg (sub_nonneg.mpr hbf) (sub_nonneg.mpr (heh.trans_lt hh).le)]

/-- Transposition gives the exclusion for a left pair and a top pair. -/
theorem not_two_left_two_top (hA : NAnchors a h b c e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l)
    (hX : InOpenSquare (X i)) (hY : InOpenSquare (X j))
    (hi : InCell a h b c e f (X i) .left) (hj : InCell a h b c e f (X j) .left)
    (hk : InCell a h b c e f (X k) .top) (hl : InCell a h b c e f (X l) .top) : False := by
  have hm : 93 / 2000 ≤ minTriangleArea (sixConfig b c a h f e (transpose ∘ X)) := by
    rw [minTriangleArea_transpose]
    exact hmin
  exact not_two_right_two_top (anchors_transpose hA) hm hij hkl
    ⟨hX.2.2.1, hX.2.2.2, hX.1, hX.2.1⟩ ⟨hY.2.2.1, hY.2.2.2, hY.1, hY.2.1⟩
    (inCell_transpose hi) (inCell_transpose hj) (inCell_transpose hk) (inCell_transpose hl)

end

end Heilbronn.Ten.SixBoundary
