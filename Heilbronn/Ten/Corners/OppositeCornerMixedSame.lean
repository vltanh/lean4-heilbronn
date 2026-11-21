module

public import Heilbronn.Ten.Corners.OppositeCornerNoncentralCuts
public import Heilbronn.Ten.Corners.OppositeCornerSymmetries

/-!
# Mixed halves toward the same corner

Section 5 of both `n10/hand/C2_MIXED.md` and
`n10/hand/C2_NONCENTRAL_CUT.md`. Both noncentral points lie in the
corner triangle. Every orientation of their joining line is excluded
by the noncentral cut, a fan bound, or containment in that triangle.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OppositeCorners

open Nine.OppositeCorners

private abbrev σ : ℝ := 93 / 1000

/-- In the upper half of C2, the second point paired with a cell-I point
lies in cell II. The selected six points inherit the minimum-area bound. -/
theorem upper_mate_of_cellI {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC : IsC2 (c2Config h b d f W X Y Z))
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    {i : Fin 10} (hi : i ∈ upper (c2Config h b d f W X Y Z))
    (hI : CellI h f (c2Config h b d f W X Y Z i)) :
    let P := c2Config h b d f W X Y Z
    ∃ j, i ≠ j ∧ j ∈ upper P ∧ P i ∈ halfSquare ∧ P j ∈ halfSquare ∧ CellII h f (P j) ∧
      93 / 2000 ≤ minTriangleArea (halfSquareConfig h f (P i) (P j)) := by
  classical
  dsimp only
  let P := c2Config h b d f W X Y Z
  obtain ⟨j, k, hjk, hj, hk, hjS, hkS, hmJK⟩ := c2_upper_pair hC hm
  have he : ({j, k} : Finset (Fin 10)) = upper P := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro l hl
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hl : l = j ∨ l = k)
        with rfl | rfl
      · exact hj
      · exact hk
    · rw [(diagonal_balance hC hm).1, Finset.card_pair hjk]
  have hi' : i = j ∨ i = k := by
    rw [← he] at hi
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
  obtain ⟨hd, hdh, hh, hf, hfb, hb⟩ := hA
  have hcases := central_mate h f (hd.trans_le hdh) hh hf (hfb.trans_lt hb)
    (P j) (P k) hjS hkS hmJK
  rcases hi' with rfl | rfl
  · refine ⟨k, hjk, hk, hjS, hkS, ?_, hmJK⟩
    exact hcases.resolve_left fun h => h.1.asymm hI.1
  · refine ⟨j, hjk.symm, hj, hkS, hjS, ?_, by rwa [min_swap]⟩
    exact hcases.resolve_right fun h => h.1.asymm hI.1

private theorem noncentral_pair_in_corner_false {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC : IsC2 (c2Config h b d f W X Y Z))
    (hh₁ : h ≤ 89 / 100) (hb₁ : b ≤ 89 / 100)
    (hm : σ / 2 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    {i j : Fin 10} (hi : 6 ≤ i.val) (hj : 6 ≤ j.val) (hij : i ≠ j)
    (hiU : (c2Config h b d f W X Y Z i).1 < (c2Config h b d f W X Y Z i).2)
    (hjL : (c2Config h b d f W X Y Z j).2 < (c2Config h b d f W X Y Z j).1)
    (hiI : CellI h f (c2Config h b d f W X Y Z i))
    (hjI : CellI b d (swapPt (c2Config h b d f W X Y Z j)))
    (hiT : InTriangle (c2Config h b d f W X Y Z i) (0, 0) (b, 0) (0, h))
    (hjT : InTriangle (c2Config h b d f W X Y Z j) (0, 0) (b, 0) (0, h)) : False := by
  let S := c2Config h b d f W X Y Z
  let P := S i
  let Q := S j
  have hP := square_of_isC2 hC i
  have hQ := square_of_isC2 hC j
  obtain ⟨hd, hdh, hh, hf, hfb, hb⟩ := hA
  have h₀ := hd.trans_le hdh
  have b₀ := hf.trans_le hfb
  have d₁ := hdh.trans_lt hh
  have f₁ := hfb.trans_lt hb
  have s_pos : 0 < σ := by norm_num
  have absAnchor (a b : Fin 10) (ha : a.val < 6) (hb : b.val < 6) (hab : a ≠ b)
      (k : Fin 10) (hk : 6 ≤ k.val) : σ ≤ |sarea (S a) (S b) (S k)| :=
    abs_sarea_ge hm a b k hab (by rintro rfl; omega) (by rintro rfl; omega)
  have absPair (a : Fin 10) (ha : a.val < 6) : σ ≤ |sarea (S a) P Q| :=
    abs_sarea_ge hm a i j (by rintro rfl; omega) hij (by rintro rfl; omega)
  have hX : σ ≤ h * P.1 := by
    have hAbs : σ ≤ |sarea (0, 0) (0, h) P| := absAnchor 0 2 (by decide) (by decide) (by decide) i hi
    have he : sarea (0, 0) (0, h) P = -(h * P.1) := by simp [sarea]
    rw [he, abs_neg, abs_of_nonneg (mul_nonneg h₀.le hP.1)] at hAbs
    exact hAbs
  have hV : σ ≤ b * Q.2 := by
    have h : σ ≤ |sarea (0, 0) (b, 0) Q| := absAnchor 0 3 (by decide) (by decide) (by decide) j hj
    have he : sarea (0, 0) (b, 0) Q = b * Q.2 := by simp [sarea]
    rw [he, abs_of_nonneg (mul_nonneg b₀.le hQ.2.2.1)] at h
    exact h
  have hFP : σ ≤ f * P.2 - P.1 := by
    have h : σ ≤ |sarea (0, 0) (f, 1) P| := absAnchor 0 5 (by decide) (by decide) (by decide) i hi
    simpa [sarea] using ge_of_abs_ge h hiI.1.le
  have hDQ : σ ≤ d * Q.1 - Q.2 := by
    have h : σ ≤ |sarea (0, 0) (1, d) Q| := absAnchor 0 4 (by decide) (by decide) (by decide) j hj
    have he : sarea (0, 0) (1, d) Q = -lineL d (swapPt Q) := by simp only [lineL, swapPt, sarea]; ring
    rw [he, abs_neg, abs_of_pos hjI.1] at h
    simpa [lineL, swapPt, sarea] using h
  have hHF : σ ≤ (1 - h) * (1 - f) := by
    have hAbs : σ ≤ |sarea (1, 1) (0, h) (f, 1)| := abs_sarea_ge hm 1 2 5
    have he : sarea (1, 1) (0, h) (f, 1) = -((1 - h) * (1 - f)) := by unfold sarea; ring
    rwa [he, abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hh.le) (sub_nonneg.mpr f₁.le))] at hAbs
  have hBD : σ ≤ (1 - b) * (1 - d) := by
    have h : σ ≤ |sarea (1, 1) (b, 0) (1, d)| := abs_sarea_ge hm 1 3 4
    have he : sarea (1, 1) (b, 0) (1, d) = (1 - b) * (1 - d) := by unfold sarea; ring
    rwa [he, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr d₁.le))] at h
  have hPx : 0 < P.1 := pos_of_mul_pos_right (s_pos.trans_le hX) h₀.le
  have hAN : sarea (0, 0) P Q < 0 := by
    have h₁ := mul_lt_mul_of_pos_left hjL hPx
    have h₂ := mul_le_mul_of_nonneg_right hiU.le (hQ.2.2.1.trans hjL.le)
    unfold sarea
    nlinarith only [h₁, h₂]
  have aH : σ ≤ |sarea (0, h) P Q| := absPair 2 (by decide)
  have aB : σ ≤ |sarea (b, 0) P Q| := absPair 3 (by decide)
  have hpa : σ ≤ |sarea (b, 0) (0, h) P| := absAnchor 3 2 (by decide) (by decide) (by decide) i hi
  have hqa : σ ≤ |sarea (b, 0) (0, h) Q| := absAnchor 3 2 (by decide) (by decide) (by decide) j hj
  have hPB : h * b - h * P.1 - b * P.2 < 3 * σ := by
    have hh' := noncentral_lower_fan_bound (u := P.2) (v := P.1) b₀ h₀ hb₁ hh hf.le hP.2.2.1 hHF hX hFP
    dsimp [σ]
    nlinarith only [hh']
  have hQB : h * b - h * Q.1 - b * Q.2 < 3 * σ :=
    noncentral_lower_fan_bound h₀ b₀ hh₁ hb hd.le hQ.1 hBD hV hDQ
  rcases lt_or_gt_of_ne (ne_zero_of_abs_ge s_pos aH) with hH | hH <;>
    rcases lt_or_gt_of_ne (ne_zero_of_abs_ge s_pos aB) with hB | hB
  · have he : sarea (b, 0) (0, h) P * sarea (0, 0) P Q +
        sarea (0, h) (0, 0) P * sarea (b, 0) P Q +
        sarea (0, 0) (b, 0) P * sarea (0, h) P Q = 0 := by unfold sarea; ring
    nlinarith only [he, mul_neg_of_pos_of_neg hiT.2.1 hAN,
      mul_neg_of_pos_of_neg hiT.2.2 hB, mul_neg_of_pos_of_neg hiT.1 hH]
  · have h1 : 0 < sarea (0, h) Q P := by rw [sarea_swap₂₃]; exact neg_pos.mpr hH
    have h2 : 0 < sarea Q (b, 0) P := by rw [← sarea_cycle]; exact hB
    have ha1 : σ ≤ |sarea (0, h) Q P| := by rwa [sarea_swap₂₃, abs_neg]
    have ha2 : σ ≤ |sarea Q (b, 0) P| := by rwa [← sarea_cycle]
    have hfan := three_le_of_inTriangle ⟨h1, h2, hiT.2.1⟩ ha1 ha2 hpa
    unfold sarea at hfan
    nlinarith only [hfan, hQB]
  · have h1 : 0 < sarea P (b, 0) Q := by rw [sarea_swap₁₂]; exact neg_pos.mpr hB
    have ha1 : σ ≤ |sarea P (b, 0) Q| := by rwa [sarea_swap₁₂, abs_neg]
    have hfan := three_le_of_inTriangle ⟨hjT.2.1, hH, h1⟩ hqa aH ha1
    unfold sarea at hfan
    nlinarith only [hfan, hPB]
  · have hH' := ge_of_abs_ge aH hH.le
    have hB' := ge_of_abs_ge aB hB.le
    unfold sarea at hH' hB'
    dsimp [σ] at hH' hB'
    exact noncentral_cut_false (x := P.1) (y := P.2) (u := Q.1) (v := Q.2) h₀ b₀ hh₁ hb₁ hf hd f₁ d₁ hP.1 hP.2.2.1 hQ.1 hQ.2.2.1 hiU hjL
      hHF hBD hX hV hFP hDQ (by nlinarith only [hH']) (by nlinarith only [hB'])

/-- Two mixed halves cannot both have their noncentral point toward A. -/
theorem mixed_same_A_excluded {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC : IsC2 (c2Config h b d f W X Y Z))
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    (hu : ∃ i ∈ upper (c2Config h b d f W X Y Z), CellI h f (c2Config h b d f W X Y Z i))
    (hl : ∃ j ∈ lower (c2Config h b d f W X Y Z), CellI b d (swapPt (c2Config h b d f W X Y Z j))) :
    False := by
  let P := c2Config h b d f W X Y Z
  let T := c2Config b h f d (transposeC2.apply W) (transposeC2.apply X)
    (transposeC2.apply Y) (transposeC2.apply Z)
  obtain ⟨i, hiU, hiI⟩ := hu
  obtain ⟨j, hjL, hjI⟩ := hl
  obtain ⟨hi, hiD⟩ : 6 ≤ i.val ∧ (P i).1 < (P i).2 := by simpa [upper] using hiU
  obtain ⟨hj, hjD⟩ : 6 ≤ j.val ∧ (P j).2 < (P j).1 := by simpa [lower] using hjL
  have hij : i ≠ j := by rintro rfl; exact hiD.asymm hjD
  obtain ⟨hAT, hCT, hET, _⟩ := transpose_setting hA hC
  have eJ : T j = transposeC2.apply (P j) := transpose_free hj
  have hTm : 93 / 2000 ≤ minTriangleArea T := by rw [show minTriangleArea T = minTriangleArea P from hET]; exact hm
  have hjT : j ∈ upper T := by
    simpa [upper, eJ, transposeC2, SquareSymmetry.apply] using And.intro hj hjD
  have hjI' : CellI b d (T j) := by rw [eJ]; exact hjI
  obtain ⟨k, _, _, hiS, hkS, hkII, hmTop⟩ := upper_mate_of_cellI hA hC hm hiU hiI
  obtain ⟨l, _, _, hjS, hlS, hlII, hmBottom⟩ := upper_mate_of_cellI hAT hCT hTm hjT hjI'
  obtain ⟨hH, hB, _, _⟩ := c2_contact_bounds hA hC hm
  have hm' : σ / 2 ≤ minTriangleArea P := by dsimp [σ]; linarith only [hm]
  have hTm' : σ / 2 ≤ minTriangleArea T := by dsimp [σ]; linarith only [hTm]
  obtain ⟨hd, hdh, hh, hf, hfb, hb⟩ := hA
  have h₀ := hd.trans_le hdh
  have b₀ := hf.trans_le hfb
  have d₁ := hdh.trans_lt hh
  have f₁ := hfb.trans_lt hb
  have hhA := (mixed_half_offsets h₀ hh hf f₁ hH.le hiS hkS hmTop hiI hkII).1
  have hbA := (mixed_half_offsets b₀ hb hd d₁ hB.le hjS hlS hmBottom hjI' hlII).1
  obtain ⟨_, _, hi₂, hi₃, _, _⟩ := free_ne_anchors hi
  obtain ⟨_, _, hj₂, hj₃, _, _⟩ := free_ne_anchors hj
  have hiHB : σ ≤ |sarea (b, 0) (0, h) (P i)| :=
    abs_sarea_ge hm' 3 2 i (by decide) hi₂.symm hi₃.symm
  have hjHB : σ ≤ |sarea (h, 0) (0, b) (T j)| :=
    abs_sarea_ge hTm' 3 2 j (by decide) hj₂.symm hj₃.symm
  have hiTri := mixed_noncentral_in_AHB h₀ hh hf f₁ hH.le hbA hB.le hiS hkS hmTop hiI hkII hiHB
  have hjTri := mixed_noncentral_in_AHB b₀ hb hd d₁ hB.le hhA hH.le hjS hlS hmBottom hjI' hlII hjHB
  change InTriangle (T j) (0, 0) (h, 0) (0, b) at hjTri
  rw [eJ] at hjTri
  have ht := transpose_corner hjTri
  exact noncentral_pair_in_corner_false ⟨hd, hdh, hh, hf, hfb, hb⟩ hC hH.le hB.le hm'
    hi hj hij hiD hjD hiI hjI hiTri ht

/-- Two mixed halves also cannot both have their noncentral point toward E. -/
theorem mixed_same_E_excluded {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC : IsC2 (c2Config h b d f W X Y Z))
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    (hu : ∃ i ∈ upper (c2Config h b d f W X Y Z), CellIII h f (c2Config h b d f W X Y Z i))
    (hl : ∃ j ∈ lower (c2Config h b d f W X Y Z), CellIII b d (swapPt (c2Config h b d f W X Y Z j))) :
    False := by
  let P := c2Config h b d f W X Y Z
  let T := c2Config (1 - d) (1 - f) (1 - h) (1 - b) (halfTurnC2.apply W)
    (halfTurnC2.apply X) (halfTurnC2.apply Y) (halfTurnC2.apply Z)
  obtain ⟨i, hiU, hiIII⟩ := hu
  obtain ⟨j, hjL, hjIII⟩ := hl
  obtain ⟨hi, hiD⟩ : 6 ≤ i.val ∧ (P i).1 < (P i).2 := by simpa [upper] using hiU
  obtain ⟨hj, hjD⟩ : 6 ≤ j.val ∧ (P j).2 < (P j).1 := by simpa [lower] using hjL
  obtain ⟨hAT, hCT, hET, _⟩ := half_turn_setting hA hC
  have ei : T i = halfTurnC2.apply (P i) := half_turn_free hi
  have ej : T j = halfTurnC2.apply (P j) := half_turn_free hj
  have hTi : i ∈ lower T := by
    have h : 1 - (P i).2 < 1 - (P i).1 := by linarith only [hiD]
    simpa [lower, ei, halfTurnC2, SquareSymmetry.apply] using And.intro hi h
  have hTj : j ∈ upper T := by
    have h : 1 - (P j).1 < 1 - (P j).2 := by linarith only [hjD]
    simpa [upper, ej, halfTurnC2, SquareSymmetry.apply] using And.intro hj h
  have hTii : CellI (1 - f) (1 - h) (swapPt (T i)) := by
    rw [ei]
    exact (rho_symmetry h f (P i) (P i) (P i)).2.2.2.2.2.1.1 hiIII
  have hTji : CellI (1 - d) (1 - b) (T j) := by
    rw [ej]
    exact (rho_symmetry b d (swapPt (P j)) (P j) (P j)).2.2.2.2.2.1.1 hjIII
  exact mixed_same_A_excluded hAT hCT (by rwa [hET]) ⟨j, hTj, hTji⟩ ⟨i, hTi, hTii⟩

end Heilbronn.Ten.OppositeCorners
