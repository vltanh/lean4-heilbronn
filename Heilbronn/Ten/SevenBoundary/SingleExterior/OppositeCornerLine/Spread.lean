module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine.Placement
public import Heilbronn.Ten.Hulls.QuadrilateralSpread

/-! The two strong spread bounds in the actual quadrilateral CDGH. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine

open SameUpperCap (capHull)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

local notation "s" => (93/1000 : ℝ)

theorem strong_spreads {a h b c d e f : ℝ} {G O P : Point} (S : Setting a h b c d e f G O P)
    (F : Placement h c d G O P) :
    6*s+(sarea (c,0) G O-sarea (c,0) G P) ≤ G.2-(c-G.1)*(h-d) ∧
    6*s+(sarea (1,d) (0,h) P-sarea (1,d) (0,h) O) ≤ G.2-(c-G.1)*(h-d) := by
  let V := capHull a h b c d e f G
  let W := 2*quadArea (V 2) (V 3) (V 6) (V 7)
  have hW : W = G.2-(c-G.1)*(h-d) := quad_area
  have hquad := convex_quad S
  obtain ⟨_,hgf,_,_,_⟩ := upper_support_height S
  have hfc : f ≤ c := S.anchors.1.2.2.2.2.2.2.2.2.2.2
  have hWle : W ≤ 1 := by
    rw [hW]
    exact (sub_le_self _ (mul_nonneg (sub_nonneg.mpr (hgf.le.trans hfc))
      (sub_nonneg.mpr S.anchors.2.2))).trans S.G_open.2.2.2.le
  have hrat : 1/11 ≤ s/W := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hquad.quadArea_pos)).mpr
    linarith only [hWle]
  have hm : s/2 ≤ minTriangleArea ![V 2,V 3,V 6,V 7,O,P] := min_sub
    (show s/2 ≤ minTriangleArea (sevenConfig a h b c d e f G O P) by
      linarith only [threshold_lt_Astar.le.trans S.clearance]) _
    ![3,4,7,1,8,9] (by decide) (by decide) (fun i => by fin_cases i <;> simp [V,capHull,sevenConfig])
  have hm' : s/2 ≤ minTriangleArea ![V 3,V 6,V 7,V 2,O,P] :=
    min_sub hm _ ![1,2,3,0,4,5] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have hCG : sarea (V 2) (V 6) O*sarea (V 2) (V 6) P < 0 :=
    mul_neg_of_pos_of_neg F.cgO F.cgP
  have hDH : sarea (V 3) (V 7) O*sarea (V 3) (V 7) P < 0 :=
    mul_neg_of_neg_of_pos F.dhO F.dhP
  have hGC : sarea (V 6) (V 2) O*sarea (V 6) (V 2) P < 0 := by
    rw [sarea_swap₁₂ (V 2),sarea_swap₁₂ (V 2),neg_mul_neg]
    exact hCG
  have h₁ := (QuadrilateralSpread.abs_diagonal_spread (by norm_num : 0 < s)
    hquad F.O_inside F.P_inside hDH hCG hm).2 hrat
  have h₂ := (QuadrilateralSpread.abs_diagonal_spread (by norm_num : 0 < s)
    hquad.rotate
    ⟨F.O_inside.2.1,F.O_inside.2.2.1,F.O_inside.2.2.2,F.O_inside.1⟩
    ⟨F.P_inside.2.1,F.P_inside.2.2.1,F.P_inside.2.2.2,F.P_inside.1⟩ hGC hDH hm').2
    (by rwa [Nine.QuadrilateralHull.quadArea_rotate])
  have id {I J : Point} : sarea I O P-sarea J O P = sarea I J P-sarea I J O := by
    unfold sarea
    ring
  change 6*s+|sarea (V 7) O P-sarea (V 3) O P| ≤ W at h₁
  change 6*s+|sarea (V 2) O P-sarea (V 6) O P| ≤ 2*quadArea (V 3) (V 6) (V 7) (V 2) at h₂
  rw [abs_sub_comm (sarea (V 7) O P) (sarea (V 3) O P),id,hW] at h₁
  rw [id,Nine.QuadrilateralHull.quadArea_rotate] at h₂
  change _ ≤ W at h₂
  rw [hW] at h₂
  change 6*s+|sarea (c,0) G P-sarea (c,0) G O| ≤ _ at h₂
  change 6*s+|sarea (1,d) (0,h) P-sarea (1,d) (0,h) O| ≤ _ at h₁
  exact ⟨by linarith only [h₂,neg_le_abs (sarea (c,0) G P-sarea (c,0) G O)],
    by linarith only [h₁,le_abs_self (sarea (1,d) (0,h) P-sarea (1,d) (0,h) O)]⟩

end Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine
