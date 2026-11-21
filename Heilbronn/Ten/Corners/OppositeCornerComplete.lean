module

public import Heilbronn.Ten.Corners.OppositeCornerCentral
public import Heilbronn.Ten.Corners.OppositeCornerMixedOpposite
public import Heilbronn.Ten.Construction.Parameters

/-!
# Exclusion of two occupied opposite corners

Section 10 of `n10/hand/OPPOSITE_CORNERS.md`. Each diagonal half is
central or mixed toward one occupied corner. The verified central,
mixed/central, and two mixed/mixed exclusions exhaust that list.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OppositeCorners

open Nine.OppositeCorners

private theorem upper_cell_cover {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC : IsC2 (c2Config h b d f W X Y Z))
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    {i : Fin 10} (hi : i ∈ upper (c2Config h b d f W X Y Z)) :
    let P := c2Config h b d f W X Y Z i
    CellI h f P ∨ CellII h f P ∨ CellIII h f P := by
  dsimp only
  let S := c2Config h b d f W X Y Z
  obtain ⟨hiF, hiT⟩ : 6 ≤ i.val ∧ (S i).1 < (S i).2 := by simpa [upper] using hi
  obtain ⟨hi₀, hi₁, hi₂, _, _, hi₅⟩ := free_ne_anchors hiF
  have hsub : 93 / 2000 ≤ minTriangleArea (anchorConfig h f (S i)) :=
    hm.trans (Heilbronn.Nine.OppositeCorners.min_sub S 0 1 2 5 i
      (injective_five (by decide) (by decide) (by decide) hi₀.symm (by decide)
        (by decide) hi₁.symm (by decide) hi₂.symm hi₅.symm))
  have hX := square_of_isC2 hC i
  have hhalf : S i ∈ halfSquare := ⟨hX.1, hiT.le, hX.2.2.2⟩
  obtain ⟨hd, hdh, hh, hf, hfb, hb⟩ := hA
  exact Endpoint.three_cells_cover (hd.trans_le hdh) hh hf (hfb.trans_lt hb) hhalf hsub

private theorem lower_cell_cover {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC : IsC2 (c2Config h b d f W X Y Z))
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    {i : Fin 10} (hi : i ∈ lower (c2Config h b d f W X Y Z)) :
    let P := swapPt (c2Config h b d f W X Y Z i)
    CellI b d P ∨ CellII b d P ∨ CellIII b d P := by
  dsimp only
  let P := c2Config h b d f W X Y Z
  let T := c2Config b h f d (transposeC2.apply W) (transposeC2.apply X)
    (transposeC2.apply Y) (transposeC2.apply Z)
  obtain ⟨hiF, hiT⟩ : 6 ≤ i.val ∧ (P i).2 < (P i).1 := by simpa [lower] using hi
  obtain ⟨hAT, hCT, hET, _⟩ := transpose_setting hA hC
  have e : T i = transposeC2.apply (P i) := transpose_free hiF
  have hi' : i ∈ upper T := by
    simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [e]
    exact ⟨hiF, hiT⟩
  have hmT : 93 / 2000 ≤ minTriangleArea T := by rwa [show minTriangleArea T = minTriangleArea P from hET]
  have h := upper_cell_cover hAT hCT hmT hi'
  change CellI b d (T i) ∨ CellII b d (T i) ∨ CellIII b d (T i) at h
  rw [e] at h
  exact h

/-- A normalized ten-point configuration with two occupied opposite
corners has minimum area strictly below the working threshold. -/
theorem minTriangleArea_lt_threshold_of_isC2 {P : Fin 10 → Point} (hC : IsC2 P) :
    minTriangleArea P < 93 / 2000 := by
  by_contra! hm
  classical
  have hData := hC
  obtain ⟨h, b, d, f, W, X, Y, Z, hA, _, _, _, _, _, _, rfl⟩ := hData
  let S := c2Config h b d f W X Y Z
  by_cases hu : ∀ i ∈ upper S, CellII h f (S i)
  · by_cases hl : ∀ i ∈ lower S, CellII b d (swapPt (S i))
    · apply all_central_excluded hA hC hm
      intro i hi
      obtain ⟨hi₀, hi₁, _, _, _, _⟩ := free_ne_anchors hi
      have hm' : (93 / 1000 : ℝ) / 2 ≤ minTriangleArea S := by linarith only [hm]
      have ha : 93 / 1000 ≤ |sarea (0, 0) (1, 1) (S i)| :=
        abs_sarea_ge hm' 0 1 i (by decide) hi₁.symm hi₀.symm
      have hne : (S i).2 - (S i).1 ≠ 0 := by
        apply ne_zero_of_abs_ge (show (0 : ℝ) < 93 / 1000 by norm_num)
        simpa [sarea] using ha
      rcases lt_or_gt_of_ne (sub_ne_zero.mp hne) with h | h
      · exact Or.inr ⟨h, hl i (by simpa [lower] using And.intro hi h)⟩
      · exact Or.inl ⟨h, hu i (by simpa [upper] using And.intro hi h)⟩
    · push Not at hl
      obtain ⟨i, hi, h⟩ := hl
      have hcase := lower_cell_cover hA hC hm hi
      have h' : CellI b d (swapPt (S i)) ∨ CellIII b d (swapPt (S i)) := by tauto
      exact mixed_central_excluded hA hC hm (Or.inr ⟨hu, ⟨i, hi, h'⟩⟩)
  · push Not at hu
    obtain ⟨i, hi, hno⟩ := hu
    have hcase := upper_cell_cover hA hC hm hi
    have hi' : CellI h f (S i) ∨ CellIII h f (S i) := by tauto
    by_cases hl : ∀ j ∈ lower S, CellII b d (swapPt (S j))
    · exact mixed_central_excluded hA hC hm (Or.inl ⟨⟨i, hi, hi'⟩, hl⟩)
    · push Not at hl
      obtain ⟨j, hj, hjno⟩ := hl
      have hjcase := lower_cell_cover hA hC hm hj
      have hj' : CellI b d (swapPt (S j)) ∨ CellIII b d (swapPt (S j)) := by tauto
      rcases hi' with hI | hIII <;> rcases hj' with jI | jIII
      · exact mixed_same_A_excluded hA hC hm ⟨i, hi, hI⟩ ⟨j, hj, jI⟩
      · exact mixed_opposite_excluded hA hC hm (Or.inl ⟨⟨i, hi, hI⟩, ⟨j, hj, jIII⟩⟩)
      · exact mixed_opposite_excluded hA hC hm (Or.inr ⟨⟨i, hi, hIII⟩, ⟨j, hj, jI⟩⟩)
      · exact mixed_same_E_excluded hA hC hm ⟨i, hi, hIII⟩ ⟨j, hj, jIII⟩

/-- A normalized C2 configuration cannot attain the ten-point optimum. -/
theorem minTriangleArea_lt_Astar_of_isC2 {P : Fin 10 → Point} (hC : IsC2 P) :
    minTriangleArea P < Astar :=
  (minTriangleArea_lt_threshold_of_isC2 hC).trans threshold_lt_Astar

end Heilbronn.Ten.OppositeCorners
