module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine.Placement
public import Heilbronn.Ten.Hulls.QuadrilateralSpread

/-! The sharper diagonal spread in the actual quadrilateral ABEF. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine

open SameUpperCap (capHull)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

local notation "s" => (93/1000 : ℝ)

theorem strong_spreads {a h b c d e f : ℝ} {G O P : Point}
    (S : Setting a h b c d e f G O P) (F : Placement a h b e f G O P) :
    6*s+(P.1-O.1-(f-b)*(P.2-O.2)) ≤ 1-(e-a)*(f-b) ∧
    6*s+(P.2-O.2-(e-a)*(P.1-O.1)) ≤ 1-(e-a)*(f-b) := by
  let V := capHull a h b c d e f G
  let W := 2*quadArea (V 0) (V 1) (V 4) (V 5)
  have hv := S.hull_convex
  have hQuad : ConvexQuad (V 0) (V 1) (V 4) (V 5) := by
    refine ⟨hv 0 1 4 (by decide) (by decide),hv 1 4 5 (by decide) (by decide),?_,?_⟩
    · simpa only [sarea_cycle (V 0) (V 4) (V 5)] using hv 0 4 5 (by decide) (by decide)
    · rw [sarea_cycle (V 1) (V 5) (V 0),sarea_cycle (V 0) (V 1) (V 5)]
      exact hv 0 1 5 (by decide) (by decide)
  have hO := S.in_octagon 8 (by decide) S.O_in
  have hP := S.in_octagon 9 (by decide) S.P_in
  have inO : InQuad O (V 0) (V 1) (V 4) (V 5) :=
    ⟨F.O_abe.1,F.O_abe.2.1,hO 4,F.O_abf.2.2⟩
  have inP : InQuad P (V 0) (V 1) (V 4) (V 5) :=
    ⟨hP 0,F.P_bef.1,F.P_bef.2.1,F.P_aef.2.2⟩
  have hW : W = 1-(e-a)*(f-b) := by
    change 2*quadArea (0,a) (b,0) (1,e) (f,1) = _
    unfold quadArea sarea
    ring
  have hWle : W ≤ 1 := by
    rw [hW]
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr S.anchors.2.1)
      (sub_nonneg.mpr S.anchors.1.2.2.2.2.2.2.2.2.2.1))
  have hrat : 1/11 ≤ s/W := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hQuad.quadArea_pos)).mpr
    linarith only [hWle]
  have hm := threshold_lt_Astar.le.trans S.clearance
  have hmin : s/2 ≤ minTriangleArea ![V 0,V 1,V 4,V 5,O,P] := min_sub
    (show s/2 ≤ minTriangleArea (sevenConfig a h b c d e f G O P) by linarith only [hm]) _
    ![0,2,5,6,8,9] (by decide) (by decide) (fun i => by fin_cases i <;> simp [V,capHull,sevenConfig])
  have hmin' : s/2 ≤ minTriangleArea ![V 1,V 4,V 5,V 0,O,P] :=
    min_sub hmin _ ![1,2,3,0,4,5] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have hBFo : 0 < sarea (V 1) (V 5) O := F.O_abf.2.1
  have hBFp : sarea (V 1) (V 5) P < 0 := by
    rw [sarea_swap₁₂ (V 5) (V 1) P]
    exact neg_neg_of_pos F.P_bef.2.2
  have hAEo : sarea (V 0) (V 4) O < 0 := by
    rw [sarea_swap₁₂ (V 4) (V 0) O]
    exact neg_neg_of_pos F.O_abe.2.2
  have hAEp : 0 < sarea (V 0) (V 4) P := F.P_aef.1
  have hBF := mul_neg_of_pos_of_neg hBFo hBFp
  have hAE := mul_neg_of_neg_of_pos hAEo hAEp
  have hAE' : sarea (V 4) (V 0) O*sarea (V 4) (V 0) P < 0 := by
    rw [sarea_swap₁₂ (V 0),sarea_swap₁₂ (V 0),neg_mul_neg]
    exact hAE
  have hBW := (QuadrilateralSpread.abs_diagonal_spread (by norm_num : 0 < s) hQuad inO inP hBF hAE hmin).2 hrat
  have hAW := (QuadrilateralSpread.abs_diagonal_spread (by norm_num : 0 < s) hQuad.rotate
    ⟨inO.2.1,inO.2.2.1,inO.2.2.2,inO.1⟩ ⟨inP.2.1,inP.2.2.1,inP.2.2.2,inP.1⟩
    hAE' hBF hmin').2 (by rwa [Nine.QuadrilateralHull.quadArea_rotate])
  have eB : sarea (V 5) O P-sarea (V 1) O P = P.1-O.1-(f-b)*(P.2-O.2) := by
    simp [V,capHull,sarea]
    ring
  have eA : sarea (V 0) O P-sarea (V 4) O P = P.2-O.2-(e-a)*(P.1-O.1) := by
    simp [V,capHull,sarea]
    ring
  change 6*s+|sarea (V 5) O P-sarea (V 1) O P| ≤ W at hBW
  change 6*s+|sarea (V 0) O P-sarea (V 4) O P| ≤ 2*quadArea (V 1) (V 4) (V 5) (V 0) at hAW
  rw [eB,hW] at hBW
  rw [eA,Nine.QuadrilateralHull.quadArea_rotate] at hAW
  change _ ≤ W at hAW
  rw [hW] at hAW
  exact ⟨by linarith only [hBW,le_abs_self (P.1-O.1-(f-b)*(P.2-O.2))],
    by linarith only [hAW,le_abs_self (P.2-O.2-(e-a)*(P.1-O.1))]⟩

end Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine
