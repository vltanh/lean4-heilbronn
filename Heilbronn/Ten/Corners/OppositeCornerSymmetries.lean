module

public import Heilbronn.Ten.Corners.OppositeCornerSeparation

/-!
# Square symmetries of the opposite-corner setting

Transposition exchanges the two diagonal halves. The half-turn
exchanges the occupied corners and preserves central membership in
the respective half-squares.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OppositeCorners

open Nine.OppositeCorners
open Normalization (Occupied occupied_comp_perm_iff not_occupied_symm)

private def transposePerm : Equiv.Perm (Fin 10) :=
  Equiv.ofBijective ![0, 1, 3, 2, 5, 4, 6, 7, 8, 9] (by decide)

private def halfTurnPerm : Equiv.Perm (Fin 10) :=
  Equiv.ofBijective ![1, 0, 4, 5, 2, 3, 6, 7, 8, 9] (by decide)

/-- Reflection across the occupied diagonal. -/
def transposeC2 : SquareSymmetry := ⟨true, false, false⟩

/-- Rotation by a half-turn about the square center. -/
def halfTurnC2 : SquareSymmetry := ⟨false, true, true⟩

private theorem transpose_perm_free {i : Fin 10} (hi : 6 ≤ i.val) : transposePerm i = i := by
  fin_cases i <;> first | contradiction | rfl

private theorem half_turn_perm_free {i : Fin 10} (hi : 6 ≤ i.val) : halfTurnPerm i = i := by
  fin_cases i <;> first | contradiction | rfl

private theorem transpose_config (h b d f : ℝ) (W X Y Z : Point) :
    c2Config b h f d (transposeC2.apply W) (transposeC2.apply X)
      (transposeC2.apply Y) (transposeC2.apply Z) =
      transposeC2.apply ∘ (c2Config h b d f W X Y Z ∘ transposePerm) := by
  funext i
  fin_cases i <;> rfl

private theorem half_turn_config (h b d f : ℝ) (W X Y Z : Point) :
    c2Config (1 - d) (1 - f) (1 - h) (1 - b) (halfTurnC2.apply W)
      (halfTurnC2.apply X) (halfTurnC2.apply Y) (halfTurnC2.apply Z) =
      halfTurnC2.apply ∘ (c2Config h b d f W X Y Z ∘ halfTurnPerm) := by
  funext i
  fin_cases i <;> norm_num [c2Config, halfTurnPerm, halfTurnC2, SquareSymmetry.apply, Equiv.ofBijective]

/-- The transpose leaves the free indices in place. -/
theorem transpose_free {h b d f : ℝ} {W X Y Z : Point} {i : Fin 10} (hi : 6 ≤ i.val) :
    c2Config b h f d (transposeC2.apply W) (transposeC2.apply X)
      (transposeC2.apply Y) (transposeC2.apply Z) i =
      transposeC2.apply (c2Config h b d f W X Y Z i) := by
  rw [transpose_config, Function.comp_apply, Function.comp_apply, transpose_perm_free hi]

/-- The half-turn leaves the free indices in place. -/
theorem half_turn_free {h b d f : ℝ} {W X Y Z : Point} {i : Fin 10} (hi : 6 ≤ i.val) :
    c2Config (1 - d) (1 - f) (1 - h) (1 - b) (halfTurnC2.apply W)
      (halfTurnC2.apply X) (halfTurnC2.apply Y) (halfTurnC2.apply Z) i =
      halfTurnC2.apply (c2Config h b d f W X Y Z i) := by
  rw [half_turn_config, Function.comp_apply, Function.comp_apply, half_turn_perm_free hi]

private theorem empty_other_corners {P : Fin 10 → Point} (hP : IsC2 P) :
    ¬ Occupied P (1, 0) ∧ ¬ Occupied P (0, 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h₁, h₂, _⟩ := hP
  exact ⟨h₁, h₂⟩

/-- Transposition preserves the opposite-corner setting, its least
triangle area, and central membership. -/
theorem transpose_setting {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC : IsC2 (c2Config h b d f W X Y Z)) :
    let P := c2Config h b d f W X Y Z
    let P' := c2Config b h f d (transposeC2.apply W) (transposeC2.apply X)
      (transposeC2.apply Y) (transposeC2.apply Z)
    C1Anchors b h f d ∧ IsC2 P' ∧ minTriangleArea P' = minTriangleArea P ∧
      ∀ i : Fin 10, 6 ≤ i.val → CentralInC2 h b d f (P i) → CentralInC2 b h f d (P' i) := by
  dsimp only
  let P := c2Config h b d f W X Y Z
  have hP := square_of_isC2 hC
  obtain ⟨h₁, h₂⟩ := empty_other_corners hC
  obtain ⟨hd, hdh, hh, hf, hfb, hb⟩ := hA
  have hA' : C1Anchors b h f d := ⟨hf, hfb, hb, hd, hdh, hh⟩
  refine ⟨hA', ?_, ?_, ?_⟩
  · refine ⟨b, h, f, d, _, _, _, _, hA', transposeC2.apply_mem (hP 6),
      transposeC2.apply_mem (hP 7), transposeC2.apply_mem (hP 8),
      transposeC2.apply_mem (hP 9), ?_, ?_, rfl⟩
    · rw [transpose_config]
      exact not_occupied_symm transposeC2 rfl (fun hc => h₂ ((occupied_comp_perm_iff transposePerm _).1 hc))
    · rw [transpose_config]
      exact not_occupied_symm transposeC2 rfl (fun hc => h₁ ((occupied_comp_perm_iff transposePerm _).1 hc))
  · rw [transpose_config, SquareSymmetry.minTriangleArea_comp, minTriangleArea_comp_perm]
  · intro i hi hc
    rw [transpose_free hi]
    rcases hc with hc | hc
    · exact Or.inr hc
    · exact Or.inl hc

/-- The half-turn preserves the setting and maps each central point to
the central cell in the other diagonal half. -/
theorem half_turn_setting {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC : IsC2 (c2Config h b d f W X Y Z)) :
    let P := c2Config h b d f W X Y Z
    let P' := c2Config (1 - d) (1 - f) (1 - h) (1 - b) (halfTurnC2.apply W)
      (halfTurnC2.apply X) (halfTurnC2.apply Y) (halfTurnC2.apply Z)
    C1Anchors (1 - d) (1 - f) (1 - h) (1 - b) ∧ IsC2 P' ∧
      minTriangleArea P' = minTriangleArea P ∧
      ∀ i : Fin 10, 6 ≤ i.val → CentralInC2 h b d f (P i) →
        CentralInC2 (1 - d) (1 - f) (1 - h) (1 - b) (P' i) := by
  dsimp only
  let P := c2Config h b d f W X Y Z
  have hP := square_of_isC2 hC
  obtain ⟨h₁, h₂⟩ := empty_other_corners hC
  obtain ⟨hd, hdh, hh, hf, hfb, hb⟩ := hA
  have hA' : C1Anchors (1 - d) (1 - f) (1 - h) (1 - b) := by
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨hA', ?_, ?_, ?_⟩
  · refine ⟨1 - d, 1 - f, 1 - h, 1 - b, _, _, _, _, hA', halfTurnC2.apply_mem (hP 6),
      halfTurnC2.apply_mem (hP 7), halfTurnC2.apply_mem (hP 8),
      halfTurnC2.apply_mem (hP 9), ?_, ?_, rfl⟩
    · rw [half_turn_config]
      exact not_occupied_symm halfTurnC2 (c := (0, 1)) (by norm_num [halfTurnC2, SquareSymmetry.apply])
        (fun hc => h₂ ((occupied_comp_perm_iff halfTurnPerm _).1 hc))
    · rw [half_turn_config]
      exact not_occupied_symm halfTurnC2 (c := (1, 0)) (by norm_num [halfTurnC2, SquareSymmetry.apply])
        (fun hc => h₁ ((occupied_comp_perm_iff halfTurnPerm _).1 hc))
  · rw [half_turn_config, SquareSymmetry.minTriangleArea_comp, minTriangleArea_comp_perm]
  · intro i hi hc
    rw [half_turn_free hi]
    rcases hc with ⟨ho, hc⟩ | ⟨ho, hc⟩
    · exact Or.inr ⟨by change 1 - (P i).2 < 1 - (P i).1; linarith only [ho],
        (rho_symmetry h f (P i) (P i) (P i)).2.2.2.2.2.2.1.1 hc⟩
    · exact Or.inl ⟨by change 1 - (P i).1 < 1 - (P i).2; linarith only [ho],
        (rho_symmetry b d (swapPt (P i)) (P i) (P i)).2.2.2.2.2.2.1.1 hc⟩

/-- Transposition preserves membership in the first corner triangle. -/
theorem transpose_corner {b h : ℝ} {P : Point}
    (hP : InTriangle P (0, 0) (b, 0) (0, h)) :
    InTriangle (transposeC2.apply P) (0, 0) (h, 0) (0, b) := by
  refine ⟨?_, ?_, ?_⟩
  · convert hP.2.2 using 1; simp [transposeC2, SquareSymmetry.apply, sarea]
  · convert hP.2.1 using 1; simp [transposeC2, SquareSymmetry.apply, sarea]; ring
  · convert hP.1 using 1; simp [transposeC2, SquareSymmetry.apply, sarea]

/-- A half-turn maps the upper-right corner triangle to the lower-left
corner triangle of the transformed setting. -/
theorem half_turn_corner {f d : ℝ} {P : Point}
    (hP : InTriangle P (1, 1) (f, 1) (1, d)) :
    InTriangle (halfTurnC2.apply P) (0, 0) (1 - f, 0) (0, 1 - d) := by
  refine ⟨?_, ?_, ?_⟩
  · convert hP.1 using 1; simp [halfTurnC2, SquareSymmetry.apply, sarea]; ring
  · convert hP.2.1 using 1; simp [halfTurnC2, SquareSymmetry.apply, sarea]; ring
  · convert hP.2.2 using 1; simp [halfTurnC2, SquareSymmetry.apply, sarea]; ring

end Heilbronn.Ten.OppositeCorners
