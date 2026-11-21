module

public import Heilbronn.Ten.OneCorner.Pentagon.Setting

/-! Transpose the lower mesh when needed to order the coordinates of Y. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Nine.CornerFamilies (MeshLabelled meshLabelled_reverse)
open Nine.QuadrilateralHull (InQuad)
open Nine.SixBoundary (transpose)

theorem inside_triangle_transpose {A B C U : Point} (hm : InsideTriangle U A B C) :
    InsideTriangle (transpose U) (transpose A) (transpose B) (transpose C) := by
  rcases hm with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
  · apply Or.inr
    simp only [InTriangle, transpose, sarea] at *
    exact ⟨by linarith only [h₃], by linarith only [h₂], by linarith only [h₁]⟩
  · apply Or.inl
    simp only [InTriangle, transpose, sarea] at *
    exact ⟨by linarith only [h₃], by linarith only [h₂], by linarith only [h₁]⟩

theorem reverse_mesh_transpose {h c : ℝ} {X Y Z : Point}
    (hm : MeshLabelled (0,h) (0,0) (c,0) X Y Z) :
    MeshLabelled (0,c) (0,0) (h,0) (transpose Z) (transpose Y) (transpose X) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := meshLabelled_reverse hm
  exact ⟨inside_triangle_transpose h₁,inside_triangle_transpose h₂,inside_triangle_transpose h₃,
    inside_triangle_transpose h₄,inside_triangle_transpose h₅,inside_triangle_transpose h₆,
    inside_triangle_transpose h₇⟩

/-- Reorder the upper pair after reflecting the square. -/
theorem Core.transpose_ordered {h c d f : ℝ} {X Y Z P Q : Point} (S : Core h c d f X Y Z P Q) :
    Core c h f d (transpose Z) (transpose Y) (transpose X) (transpose P) (transpose Q) ∨
      Core c h f d (transpose Z) (transpose Y) (transpose X) (transpose Q) (transpose P) := by
  let W : Fin 5 → Point := transpose ∘ ![X,Y,Z,P,Q]
  have hW : 93 / 2000 ≤ minTriangleArea (config c h f d W) := by
    dsimp only [W]
    rw [minTriangleArea_transpose]
    exact S.clearance
  have hM : 93 / 2000 ≤ minTriangleArea
      (config c h f d ![transpose Z, transpose Y, transpose X, transpose P, transpose Q]) :=
    min_sub hW _ ![0,1,2,3,4,7,6,5,8,9] (by decide) (by decide) (by intro j; fin_cases j <;> rfl)
  have hM' : 93 / 2000 ≤ minTriangleArea
      (config c h f d ![transpose Z, transpose Y, transpose X, transpose Q, transpose P]) :=
    min_sub hW _ ![0,1,2,3,4,7,6,5,9,8] (by decide) (by decide) (by intro j; fin_cases j <;> rfl)
  have hmesh := reverse_mesh_transpose S.lower_mesh
  have hp : InQuad (transpose P) (0,c) (h,0) (1,f) (d,1) :=
    inCell_transpose (k := .central) (S.upper_left : InCell h c d f P .central)
  have hq : InQuad (transpose Q) (0,c) (h,0) (1,f) (d,1) :=
    inCell_transpose (k := .central) (S.upper_right : InCell h c d f Q .central)
  have hpos := (by norm_num : (0 : ℝ) < 93/2000).trans_le hM
  have hno : sarea (0,c) (transpose P) (transpose Q) ≠ 0 :=
    sarea_ne_zero_of_min_pos hpos 4 8 9 (by decide) (by decide) (by decide)
  rcases lt_or_gt_of_ne hno with hn | hn
  · exact Or.inl ⟨anchors_transpose S.anchors,hM,hmesh,hp,hq,hn⟩
  · exact Or.inr ⟨anchors_transpose S.anchors,hM',hmesh,hq,hp,
      by rw [sarea_swap₂₃,neg_lt_zero]; exact hn⟩

/-- Every exact pentagon has the label and coordinate orders used by the tables. -/
theorem exists_normalized_core {h c d f : ℝ} {X : Fin 5 → Point}
    (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    (hR : cellCount h c d f X .right = 0) (hT : cellCount h c d f X .top = 0)
    (hL : cellCount h c d f X .left = 0) :
    ∃ h c d f : ℝ, ∃ U Y Z P Q : Point, Core h c d f U Y Z P Q ∧ Y.2 ≤ Y.1 := by
  obtain ⟨U,Y,Z,P,Q,S⟩ := exists_core hA hX hmin hR hT hL
  rcases le_total Y.2 Y.1 with ho | ho
  · exact ⟨h,c,d,f,U,Y,Z,P,Q,S,ho⟩
  · rcases S.transpose_ordered with hS | hS
    · exact ⟨c,h,f,d,transpose Z,transpose Y,transpose U,transpose P,transpose Q,hS,ho⟩
    · exact ⟨c,h,f,d,transpose Z,transpose Y,transpose U,transpose Q,transpose P,hS,ho⟩

end Heilbronn.Ten.OneCorner.Pentagon
