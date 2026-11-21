module

public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.Box
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Relations

/-! A convex pentagon formed by the two endpoints and three points of the top cap. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerThreeTop

open Cover SignTrace Nine.TypeII
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (polygon5OK)
open Pentagon (atLabels hasSign_sound)

local notation "s" => (93/1000 : ℝ)

theorem support_pentagon_false {U V W H F X : Point} (hS : IsSupportTriangle U V W H F X)
    (hcap : sarea U V W ≤ (1-s)^2) (hm : 93/2000 ≤ minTriangleArea ![U,V,H,F,X])
    (hL : 0 < sarea U F X) (hK : sarea V H X < 0) (hN : 0 < sarea H F X) : False := by
  obtain ⟨a,b,c,d,e,g,h₀,f₀,hdet,hU,hV,hW,hH,hF,hX⟩ := exists_affineMap_hsNormal hS
  let M := affineMap a b c d e g
  let A := sarea U V W
  have hA : 0 < A := hS.1
  have hinv : 0 < 1/A := one_div_pos.mpr hA
  have hcfg : M ∘ ![U,V,H,F,X] = hsConfig h₀ f₀ (M X) := by
    funext i
    fin_cases i <;> simp [M,hsConfig,hU,hV,hH,hF]
  have heq := minTriangleArea_affineMap a b c d e g ![U,V,H,F,X]
  change minTriangleArea (M ∘ ![U,V,H,F,X]) = |a*d-b*c| * minTriangleArea ![U,V,H,F,X] at heq
  rw [hcfg,hdet,abs_of_pos hinv] at heq
  have hnorm : (s/A)/2 ≤ minTriangleArea (hsConfig h₀ f₀ (M X)) := by
    rw [heq,show (s/A)/2 = (1/A)*(93/2000) by ring]
    exact mul_le_mul_of_nonneg_left hm hinv.le
  have hmS (U V W : Point) : sarea (M U) (M V) (M W) = (1/A)*sarea U V W := by
    simp only [M,sarea_affineMap,hdet]
    rfl
  have cell : InCellV hsA hsE (hsH h₀) (hsF f₀) (M X) := by
    unfold InCellV
    rw [← hU,← hV,← hH,← hF]
    exact ⟨by rw [hmS]; exact mul_pos hinv hL,by rw [hmS]; exact mul_neg_of_pos_of_neg hinv hK,
      by rw [hmS]; exact mul_pos hinv hN⟩
  have hs : 0 < s/A := div_pos (by norm_num) hA
  have hu := (inCellV_bound hX hs hnorm cell).2.1.trans (inCellV_bound hX hs hnorm cell).2.2.le
  have hd := (div_le_iff₀ hA).1 hu
  nlinarith only [hcap,hd]

def convexTopOK (tb : List SFact) : Bool := polygon5OK tb (4,3,7,8,9) true

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)
local notation "W" => ((1,1) : Point)

theorem Core.convex_top_false (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) (hc : convexTopOK tb = true) : False := by
  have hd := S.anchors.2.1.trans_lt S.anchors.2.2.1
  have hf := S.anchors.2.2.2.2.1.trans_lt S.anchors.2.2.2.2.2
  have hP : P ∈ unitSquare := S.square 2
  have hR : R ∈ unitSquare := S.square 4
  have hA : sarea F D W = (1-d)*(1-f) := by unfold sarea; ring
  have hΔ : 0 < sarea F D W := by rw [hA]; exact mul_pos (sub_pos.mpr hd) (sub_pos.mpr hf)
  have hmax : sarea F D W ≤ (1-s)^2 := by
    rw [hA]
    have hm := mul_le_mul (sub_le_sub_left S.anchor_floor.1 1) (sub_le_sub_left S.anchor_floor.2 1)
      (sub_nonneg.mpr hf.le) (by norm_num : 0 ≤ 1-s)
    simpa only [pow_two] using hm
  have hrw : 0 ≤ sarea W F R := by
    dsimp [sarea]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hf.le) (sub_nonneg.mpr hR.2.2.2)]
  have hpw : 0 ≤ sarea D W P := by
    dsimp [sarea]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd.le) (sub_nonneg.mpr hP.2.1)]
  simp only [convexTopOK,polygon5OK,List.all_eq_true] at hc
  have h (b : Bracket) (hb : b ∈ [(4,3,7),(4,3,8),(4,3,9),(4,7,8),(4,7,9),(4,8,9),
      (3,7,8),(3,7,9),(3,8,9),(7,8,9)]) : 0 < b.eval V :=
    hasSign_sound ht (hc b hb)
  have h₁ : 0 < sarea F D R := h (4,3,9) (by simp)
  have h₂ : 0 < sarea F D P := h (4,3,7) (by simp)
  have h₃ : 0 ≤ sarea F D Q := (h (4,3,8) (by simp)).le
  have h₄ : sarea F R P < 0 := by
    rw [sarea_swap₂₃,neg_lt_zero]
    exact h (4,7,9) (by simp)
  have h₅ : sarea F R Q ≤ 0 := by
    rw [sarea_swap₂₃,neg_nonpos]
    exact (h (4,8,9) (by simp)).le
  have h₆ : 0 < sarea D P R := h (3,7,9) (by simp)
  have h₇ : 0 ≤ sarea D P Q := (h (3,7,8) (by simp)).le
  obtain ⟨W',hs,hcap⟩ := support_of_extremes hΔ h₁ hrw h₂ hpw h₃ h₄ h₅ h₆ h₇
  have hm := S.domain.selection [4,3,9,7,8] (by decide) (by decide) (by decide)
  have hcfg : atLabels V [4,3,9,7,8] = ![F,D,R,P,Q] := by funext i; fin_cases i <;> rfl
  rw [hcfg] at hm
  apply support_pentagon_false hs (hcap.trans hmax) hm (h (4,7,8) (by simp))
  · rw [sarea_swap₂₃,neg_lt_zero]
    exact h (3,8,9) (by simp)
  · rw [← sarea_cycle R P Q]
    exact h (7,8,9) (by simp)

end

end Heilbronn.Ten.OneCorner.TwoLowerThreeTop
