module

public import Heilbronn.Ten.Normalization.BoundaryReduction

/-!
# Adjacent corners with a short left container

The top-fixed shear and reflection of `n10/hand/TYPE_II.md`, §2, either
produce another occupied corner or move the specified bottom contact to `b ≤ 1/2`.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners

open Normalization BoundaryReduction

/-- A Type-II configuration whose bottom anchor lies in the left half of the square. -/
def IsTypeIIHalf (P : Fin 10 → Point) : Prop := IsTypeII P ∧ (P 3).1 ≤ 1 / 2

/-- Type II reduces to Type III or to a Type-II configuration with `b ≤ 1/2`. -/
theorem shearNormalization {P : Fin 10 → Point} (hII : IsTypeII P) :
    ∃ Q, Normalizes P Q ∧ (IsTypeIII Q ∨ IsTypeIIHalf Q) := by
  have hdata := hII
  obtain ⟨l, b, U, V, W, X, Y, Z, hb, hb1, hl, hl1, hU, hV, hW, hX, hY, hZ,
    -, -, hP⟩ := hdata
  have h3 : P 3 = (b, 0) := by rw [hP]; rfl
  rcases le_or_gt b (1 / 2) with hb2 | hb2
  · exact ⟨P, .refl, Or.inr ⟨hII, by rw [h3]; exact hb2⟩⟩
  have hmem (i : Fin 10) : P i ∈ unitSquare := by
    rw [hP]
    fin_cases i
    · exact ⟨le_rfl, zero_le_one, zero_le_one, le_rfl⟩
    · exact ⟨zero_le_one, le_rfl, zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one, hl.le, hl1.le⟩
    · exact ⟨hb.le, hb1.le, le_rfl, zero_le_one⟩
    all_goals assumption
  let g : SquareSymmetry := ⟨false, true, false⟩
  let R := g.apply ∘ P
  have hR (i : Fin 10) : R i ∈ unitSquare := g.apply_mem (hmem i)
  have hR0 : R 0 = (1, 1) := by norm_num [R, hP, g, typeIIConfig, SquareSymmetry.apply]
  have hR1 : R 1 = (0, 1) := by norm_num [R, hP, g, typeIIConfig, SquareSymmetry.apply]
  have hR3 : R 3 = (1 - b, 0) := by simp [R, h3, g, SquareSymmetry.apply]
  obtain ⟨s, hs0, -, hs, hL⟩ := exists_top_fixed_left_shear hR 3 (by rw [hR3])
  let S := shearX s 1 ∘ R
  have hPS : Normalizes P S := Relation.ReflTransGen.single (.symmetry P g) |>.tail (.xShear s 1 hR hs)
  have hSD : Occupied S (0, 1) := ⟨1, by simp [S, hR1, shearX_apply]⟩
  have hSC : Occupied S (1, 1) := ⟨0, by simp [S, hR0, shearX_apply]⟩
  have hS3 : S 3 = (1 - b - s, 0) := by simp [S, hR3, shearX_apply]; ring
  by_cases hS00 : Occupied S (0, 0)
  · obtain ⟨Q, hSQ, hIII⟩ := exists_typeIII_of_occupied hs hS00 hSD hSC
    exact ⟨Q, hPS.trans hSQ, Or.inl hIII⟩
  by_cases hS10 : Occupied S (1, 0)
  · obtain ⟨Q, hSQ, hIII⟩ := exists_typeIII_of_right_corner hs hS10 hSD hSC
    exact ⟨Q, hPS.trans hSQ, Or.inl hIII⟩
  obtain ⟨Q, hSQ, hQ, hQ3⟩ := exists_typeII_of_left (P := S) hs 3 (by rw [hS3]) hSD hSC hL hS00 hS10
  refine ⟨Q, hPS.trans hSQ, Or.inr ⟨hQ, ?_⟩⟩
  rw [hQ3, hS3]
  change 1 - b - s ≤ 1 / 2
  linarith

end Heilbronn.Ten.AdjacentCorners
